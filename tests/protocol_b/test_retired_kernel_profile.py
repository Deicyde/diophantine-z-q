"""The hosted kernel profile is retired, and the gate names the workflows that are there.

Offline. The Lean project moved to the repository root, and the workflow that
built it on a hosted runner was deleted. No pull request waits for that
workflow any more, and a change to the Lean project goes to the owner lane.
"""
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import Mock, patch

from test_gate import gate, FakeGH, ROOT, changed, run_pipeline, workflow
from test_owner_lean_evidence import OwnerGH

WORKFLOWS = ROOT / '.github/workflows'
RETIRED_JOBS = {'Complete kernel build and exact-target audit', 'Accepted Lean helpers and axiom audit'}
FILE_SETS = {
    'the retired kernel sources': [changed('ZInQKernel/Example.lean')],
    'the retired project folder': [changed('lean/ZInQ/Basic.lean'), changed('lean/lakefile.toml')],
    'the root build files only': [changed('lakefile.toml'), changed('lake-manifest.json'), changed('lean-toolchain')],
    'the root project sources': [changed('src/ZInQ/A.lean'), changed('comparator/challenge.lean')],
    'a document': [changed('README.md')],
    'nothing': [],
}


def named(path):
    """The name a workflow file gives itself."""
    return re.search(r'^name: *(.+?) *$', path.read_text(encoding='utf-8'), re.M)[1].strip('\'"')


class RetiredProfile(unittest.TestCase):
    def test_no_pull_request_is_eligible(self):
        for name, files in FILE_SETS.items():
            with self.subTest(name):
                self.assertFalse(gate.lean_profile_eligible(files))
                for author_has_write in (True, False):
                    self.assertNotEqual(gate.review_profile(files, author_has_write)['name'], 'lean')

    def test_the_preparation_job_waits_for_nothing(self):
        refuse = {name: patch.object(gate, name, side_effect=AssertionError('The retired path ran: ' + name))
                  for name in ('lean_evidence', 'ensure_kernel_dispatch', 'confirm_kernel_dispatch')}
        for name, files in FILE_SETS.items():
            gh = FakeGH()
            gh.pr['changed_files'] = len(files)
            original = gh.pages
            gh.pages = lambda path, files=files, original=original: files if path.endswith('/files') else original(path)
            with tempfile.TemporaryDirectory() as tmp, self.subTest(name):
                event = Path(tmp) / 'event.json'
                event.write_text(json.dumps({'pull_request': {'number': 1}}))
                env = {'MODE': 'live', 'GITHUB_REF': 'refs/heads/main', 'GITHUB_REPOSITORY': 'x/y',
                       'GH_TOKEN': 'fixture', 'GITHUB_EVENT_PATH': str(event)}
                with patch.dict(os.environ, env), patch.object(gate, 'OUT', Path(tmp)), \
                        patch.object(gate, 'GitHub', return_value=gh), \
                        patch.object(gate.time, 'sleep', side_effect=AssertionError('The preparation waited')), \
                        refuse['lean_evidence'], refuse['ensure_kernel_dispatch'], refuse['confirm_kernel_dispatch']:
                    gate.wait_lean()
                    state = json.loads((Path(tmp) / 'lean-preflight.json').read_text())
                self.assertEqual(state, {'eligible': False, 'ready': False})
                self.assertEqual(gh.dispatches, [])

    def test_a_change_to_the_root_build_files_goes_to_the_owner_lane(self):
        files = FILE_SETS['the root build files only']
        self.assertTrue(gate.owner_lean_touched(files))
        gh = OwnerGH(files=files)
        provider = Mock(side_effect=AssertionError('No review before evidence'))
        with patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
            _, app, _, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertEqual(state['review_profile']['name'], 'full')
        self.assertIn('awaits owner-attested build evidence', state['summary'])
        self.assertNotIn('exact-head kernel evidence', state['summary'])
        self.assertEqual(gh.dispatches, [])

    def test_the_scheduled_cleanup_no_longer_asks_about_the_deleted_workflow(self):
        gh = FakeGH()
        asked = []
        original = gh.call
        gh.call = lambda path, method='GET', data=None: asked.append((path, method)) or original(path, method, data)
        env = {'GITHUB_REF': 'refs/heads/main', 'GITHUB_REPOSITORY': 'x/y', 'GH_TOKEN': 'fixture'}
        with patch.dict(os.environ, env), patch.object(gate, 'GitHub', return_value=gh), \
                patch.object(gate, 'cleanup_kernel_refs', side_effect=AssertionError('The retired cleanup ran')), \
                patch.object(gate, 'cleanup_check_refs') as checks:
            gate.cleanup_lean()
        checks.assert_called_once_with(gh)
        self.assertEqual(asked, [('', 'GET')])
        with patch.dict(os.environ, dict(env, GITHUB_REF='refs/heads/other')), \
                patch.object(gate, 'GitHub', return_value=gh), patch.object(gate, 'cleanup_check_refs') as checks:
            with self.assertRaisesRegex(ValueError, 'default-branch workflow'):
                gate.cleanup_lean()
        checks.assert_not_called()

    def test_the_preparation_job_holds_no_secret_and_checks_nothing_out(self):
        preparation = workflow.split('  kernel_preflight:', 1)[1].split('  run_reviewers:', 1)[0]
        self.assertNotIn('secrets.', preparation)
        self.assertIn('"$RUNNER_TEMP/protocol-b.py" wait-lean', preparation)
        self.assertNotIn('environment: protocol-b', preparation)
        self.assertNotIn('actions/checkout', workflow)
        self.assertNotIn('zipfile.extract', workflow)

    def test_the_cleanup_job_holds_no_secret_and_the_reviewers_wait_for_the_preparation(self):
        preparation = workflow.split('  kernel_preflight:', 1)[1].split('  run_reviewers:', 1)[0]
        cleanup = workflow.split('  cleanup_kernel_refs:', 1)[1]
        self.assertNotIn('environment: protocol-b', cleanup)
        self.assertNotIn('secrets.', cleanup)
        self.assertIn('needs: [route_request, kernel_preflight]', workflow)
        self.assertIn("needs.route_request.outputs.eligible == 'true'", preparation)
        self.assertIn("needs.outside_admission.outputs.proceed == 'true'", preparation)
        self.assertIn("cron: '17 * * * *'", workflow)


class NamedWorkflows(unittest.TestCase):
    def test_no_retired_job_is_required_and_the_source_check_is(self):
        self.assertFalse(gate.REQUIRED_COMPUTATIONS & RETIRED_JOBS)
        self.assertIn('Lean proof sources and statements', gate.REQUIRED_COMPUTATIONS)
        self.assertEqual(len(gate.REQUIRED_COMPUTATIONS), 13)

    def test_every_required_job_is_named_by_a_workflow_that_runs_on_pull_requests(self):
        texts = [path.read_text(encoding='utf-8') for path in sorted(WORKFLOWS.glob('*.yml'))
                 if path.name != 'protocol-b.yml']
        texts = [text for text in texts if re.search(r'^  pull_request:', text, re.M)]
        for job in sorted(gate.REQUIRED_COMPUTATIONS):
            # A matrix job is named once, with the runner in brackets.
            base = re.sub(r' \((?:ubuntu|windows)-[0-9.]+\)$', '', job)
            pattern = r'^ +name: *' + re.escape(base) + (r' \(\$\{\{ matrix\.os \}\}\)' if base != job else '') + r' *$'
            # A job with no name of its own is known by its key.
            key = r'^  ' + re.escape(job) + r':$'
            found = [text for text in texts if re.search(pattern, text, re.M) or re.search(key, text, re.M)]
            if base != job:
                runner = job[len(base) + 2:-1]
                found = [text for text in found if runner in text]
            self.assertTrue(found, job)

    def test_the_completed_run_trigger_names_workflows_that_are_there(self):
        trigger = re.search(r'^  workflow_run:\n    workflows: \[(.+)\]\n', workflow, re.M)[1].split(', ')
        self.assertEqual(trigger, ['Research checks', 'Headline'])
        there = {named(path): path.name for path in WORKFLOWS.glob('*.yml')}
        self.assertEqual([there.get(name) for name in trigger], ['research-checks.yml', 'headline.yml'])
        program = workflow.split("<<'PROTOCOL_B_PYTHON'", 1)[1]
        self.assertIn("'.github/workflows/research-checks.yml', '.github/workflows/headline.yml'}", program)
        self.assertNotIn('Kernel Lean build and audit', workflow.split("<<'PROTOCOL_B_PYTHON'", 1)[0])

    def test_the_workflows_started_after_a_merge_can_be_started(self):
        self.assertIn("for workflow in ('research-checks.yml', 'headline.yml'):", workflow)
        for name in ('research-checks.yml', 'headline.yml'):
            text = (WORKFLOWS / name).read_text(encoding='utf-8')
            self.assertRegex(text, r'(?m)^  workflow_dispatch:')
        self.assertFalse((WORKFLOWS / 'kernel-lean.yml').exists())


if __name__ == '__main__':
    unittest.main()
