"""Owner-attested Lean evidence: the admin command, the input binding and the lane.

Offline. Every identity here is a fixture. The record factory follows the shape of
the record made from the build of pull request 185 on 21 December 2026.
"""
import base64
from contextlib import ExitStack
import copy
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile
import unittest
from unittest.mock import Mock, patch

from test_gate import gate, FakeGH, FakeApp, APP_ID, HEAD, BASE, changed, comment, envelope, report, report_comment, run_pipeline, workflow
import test_outside_runtime as outside_runtime
from test_outside_admission import candidate, response
from test_outside_screen import NOW, file as outside_file, pr as outside_pr

ROOT = Path(__file__).resolve().parents[2]
TREE_HEAD, TREE_BUILT, BUILT = '1' * 40, '2' * 40, 'e' * 40
# The tree of the base commit, for the pull requests that change the import root.
TREE_BASE = '5' * 40
NAME = 'ZInQ.DegreeBound.headline_bounded'
# Two sources that the package's input list names under the import root.
SRC_A, SRC_B = 'src/ZInQBridge/TauCetiMW/B.lean', 'src/ZInQKernel/Contrib/TauCeti/A.lean'
SRC_BYTES = {SRC_A: b'import A\ntheorem b : True := a\n', SRC_B: b'theorem a : True := trivial\n'}
INPUT_LIST = (b'0' * 64 + b'  proof/HeightBound.lean\n'
              + b''.join(hashlib.sha256(SRC_BYTES[path]).hexdigest().encode() + b'  ' + path.encode() + b'\n'
                         for path in (SRC_A, SRC_B)))
PIN_BLOBS = {'qualitative/openai-math.rev': b'c' * 40 + b'\n',
             'qualitative/lean-toolchain': b'leanprover/lean4:v4.34.1\n',
             'qualitative/audit/inputs.sha256': INPUT_LIST,
             'qualitative/prepare.py': b'FORK = "https://example.invalid/fork.git"\nREV = "' + b'f' * 40 + b'"\n'}
PINS = {'library_commit': 'c' * 40, 'toolchain': 'leanprover/lean4:v4.34.1', 'fork_commit': 'f' * 40,
        'input_list_sha256': hashlib.sha256(INPUT_LIST).hexdigest(), 'input_list_records': 3}
# The registered statement files as the default branch holds them.
TARGET_BLOBS = {gate.OWNER_LEAN_TARGET_DIR + target['directory'] + '/' + name:
                (ROOT / gate.OWNER_LEAN_TARGET_DIR / target['directory'] / name).read_bytes()
                for target in gate.OWNER_LEAN_TARGETS.values() for name in target['files']}
TOOLS = {'con-leche': '7' * 64, 'lean': '8' * 64, 'lean4export': 'a' * 64}
MATHLIB = 'd' * 40


def blob(path, sha='9' * 40, mode='100644'):
    return {'path': path, 'mode': mode, 'type': 'blob', 'sha': sha}


def tree():
    """One file in every input root, the excluded documents and unrelated paths."""
    return [blob('qualitative/README.md'), blob('qualitative/NOTICE'),
            blob('qualitative/THIRD_PARTY_NOTICES.md'), blob('qualitative/licences/Mathlib/LICENSE'),
            blob('qualitative/lakefile.toml'), blob('qualitative/lean-toolchain'),
            blob('qualitative/openai-math.rev'), blob('qualitative/prepare.py'),
            blob('qualitative/setup.sh', mode='100755'), blob('qualitative/audit/inputs.sha256'),
            blob('qualitative/comparator/challenge.lean'), blob('qualitative/proof/HeightBound.lean'),
            blob('lean/ZInQ/Basic.lean'), blob('ThirdParty/GreenTao/Submission.lean'),
            blob('ZInQKernel/Model/A.lean'),
            blob('ZInQKernel.lean'), blob('lean/Frozen/Target.lean'), blob('README.md'), blob('docs/x.md')]


def git_id(data):
    return hashlib.sha1(b'blob %d\0' % len(data) + data).hexdigest()


def src_blob(path, data=None, **changes):
    """A tree entry as the Git trees API lists a file, with its size."""
    data = SRC_BYTES[path] if data is None else data
    return {'path': path, 'mode': '100644', 'type': 'blob', 'sha': git_id(data), 'size': len(data), **changes}


def edited(path, **changes):
    entries = tree()
    next(e for e in entries if e['path'] == path).update(changes)
    return entries


def record(binding=None, **changes):
    binding = binding or gate.owner_lean_binding(tree())
    value = {
        'schema': 'lean-evidence/v1', 'status': 'passed', 'provenance': 'owner_attested_local',
        'pull_request': 1, 'built_commit': HEAD, 'built_tree': TREE_HEAD, 'base_at_run': BASE,
        'input_binding': binding,
        'pins': dict(PINS, library_inventory_sha256='2' * 64,
                     own_source_check_verified=PINS['input_list_records']),
        'build': {'lake_exit_code': 0, 'error_lines': 0, 'sorry_lines': 0, 'library_modules_rebuilt': 0,
                  'dependency_tree_differences': 0, 'dependency_tree_entries_same': 667208,
                  'patched_package_files': {'matched': 761, 'missing': 0, 'changed': 0},
                  'jobs': 26464, 'project_modules_built': 1375,
                  'staged_tree': {'files': binding['files'], 'sha256': binding['sha256']}},
        'theorems': [{
            'name': NAME, 'statement_files_sha256': dict(gate.OWNER_LEAN_TARGETS[NAME]['files']),
            'axioms_printed_by_build': ['propext', 'Classical.choice', 'Quot.sound'],
            'axiom_records_in_export': ['Classical.choice', 'Quot.sound', 'propext'],
            'export_sha256': '3' * 64, 'export_bytes': 9901609315, 'request_sha256': '4' * 64,
            'declarations': {'standalone': 487083, 'request': 2926, 'compared_solution': 487083},
            'standalone_verdict': 'con-leche: accepted 487083 declarations (--verified)',
            'comparison_verdicts': [
                'con-leche: accepted 2926 declarations, 1 axioms justified by the solution solution.ndjson '
                '(487083 declarations accepted) (--verified)',
                'con-leche: theorem ' + NAME + ' justified by the solution'],
            'control_rejected': 'con-leche: invalid: axiom ' + NAME + ' is not justified by the solution: the '
                                "solution's " + NAME + ' has another type [at axiom ' + NAME
                                + ', fold position 2926] (--verified)'}],
        'isolation': {'build_network': 'net=unreachable', 'build_uid': 1001,
                      'toolchain_unchanged_and_root_owned': 'yes',
                      'clean_guest_wall_check_before': {'pass': 12, 'fail': 0},
                      'clean_guest_wall_check_after': {'pass': 12, 'fail': 0},
                      'clean_mathlib_commit': MATHLIB},
        'tools_sha256': dict(TOOLS),
        'log_lists_sha256': {'build.sha256': '5' * 64, 'verify.sha256': '6' * 64}}
    value.update(changes)
    return value


def command(value, head=HEAD):
    return f'/protocol-b lean-evidence {head}\n```json\n{json.dumps(value, indent=1, sort_keys=True)}\n```'


def posted(value=None, user='owner', head=HEAD, ident=31):
    item = comment(command(value or record(), head), user)
    item.update(id=ident, html_url=f'https://github.com/x/y/pull/1#issuecomment-{ident}')
    return item


class OwnerGH(FakeGH):
    """A pull request by a write-access author that changes one proof module."""

    def __init__(self, files=None):
        super().__init__()
        self.pr['base']['repo'] = {'full_name': self.repo}
        self.files = files or [changed('qualitative/proof/HeightBound.lean')]
        self.pr['changed_files'] = len(self.files)
        self.trees = {HEAD: (TREE_HEAD, tree())}
        self.tree_reads, self.admins, self.truncated, self.missing = [], {'owner'}, set(), set()
        self.outside, self.permission_reads = set(), []
        self.blobs, self.blob_reads = {**PIN_BLOBS, **TARGET_BLOBS}, []
        # Git blobs by id, as /git/blobs serves them.
        self.git_blobs, self.git_blob_reads, self.blob_answers = {}, [], {}
        # Every required check but the review check itself has passed on this head.
        self.check_runs = [{'id': i, 'name': name, 'head_sha': HEAD, 'status': 'completed',
                            'conclusion': 'success', 'app': {'id': 15368}}
                           for i, name in enumerate(sorted(self.required - {gate.CHECK}), 1)]

    def review_check_passed(self):
        """What GitHub shows once the App check is green, for a merge in live mode."""
        self.check_runs.append({'id': 900, 'name': gate.CHECK, 'head_sha': HEAD, 'status': 'completed',
                                'conclusion': 'success', 'app': {'id': APP_ID}})
        return self

    @staticmethod
    def folder_id(tree_id, folder):
        return hashlib.sha1(f'{tree_id}:{folder}'.encode()).hexdigest() if folder else tree_id

    def listing(self, ident, recursive):
        """Serve one folder of a flat fixture tree the way the Git trees API does."""
        for tree_id, entries in self.trees.values():
            folders = {''} | {'/'.join(e['path'].split('/')[:n]) for e in entries for n in range(1, e['path'].count('/') + 1)}
            for folder in folders:
                if self.folder_id(tree_id, folder) != ident:
                    continue
                prefix = folder + '/' if folder else ''
                rows = [{**e, 'path': e['path'][len(prefix):]} for e in entries if e['path'].startswith(prefix)]
                below = {'/'.join(row['path'].split('/')[:n]) for row in rows for n in range(1, row['path'].count('/') + 1)}
                rows += [{'path': name, 'mode': '040000', 'type': 'tree', 'sha': self.folder_id(tree_id, prefix + name)}
                         for name in below]
                return rows if recursive else [row for row in rows if '/' not in row['path']]
        raise AssertionError(('unknown tree', ident))

    def pages(self, path):
        return self.files if path.endswith('/files') else super().pages(path)

    def blob(self, path, ref):
        self.blob_reads.append((path, ref))
        if path in self.missing:
            # The real client turns a 404 into this ValueError.
            raise ValueError(f'File {path!r} was not found at commit {ref} (HTTP 404).')
        return self.blobs[path]

    def text(self, path, ref):
        return self.blob(path, ref).decode() if path in self.blobs else super().text(path, ref)

    def call(self, path, method='GET', data=None):
        if path.startswith('/git/commits/'):
            commit = path.rsplit('/', 1)[1]
            if commit not in self.trees:
                raise gate.RequestError({'status': 404, 'path': path})
            return {'sha': commit, 'tree': {'sha': self.trees[commit][0]}}
        if path.startswith('/git/trees/'):
            ident, _, query = path.split('/')[3].partition('?')
            self.tree_reads.append(path)
            return {'sha': ident, 'truncated': ident in self.truncated, 'tree': self.listing(ident, query == 'recursive=1')}
        if path.startswith('/git/blobs/'):
            ident = path.rsplit('/', 1)[1]
            self.git_blob_reads.append(ident)
            data = self.git_blobs[ident]
            return {'sha': ident, 'encoding': 'base64', 'size': len(data),
                    'content': base64.encodebytes(data).decode(), **self.blob_answers.get(ident, {})}
        if path.endswith('/permission'):
            login = path.split('/')[2]
            self.permission_reads.append(login)
            return {'permission': 'admin' if login in self.admins else 'read' if login in self.outside else 'write'}
        return super().call(path, method, data)


class RegisteredTargets(unittest.TestCase):
    def test_pinned_hashes_equal_the_statement_files(self):
        for name, target in gate.OWNER_LEAN_TARGETS.items():
            folder = ROOT / gate.OWNER_LEAN_TARGET_DIR / target['directory']
            self.assertEqual({p.name for p in folder.glob('*.lean')}, set(target['files']), name)
            for file, digest in target['files'].items():
                self.assertEqual(hashlib.sha256((folder / file).read_bytes()).hexdigest(), digest, file)

    def test_statement_files_import_mathlib_or_each_other_only(self):
        for target in gate.OWNER_LEAN_TARGETS.values():
            folder = ROOT / gate.OWNER_LEAN_TARGET_DIR / target['directory']
            local = {Path(file).stem for file in target['files']}
            for file in target['files']:
                imports = [line.split()[1] for line in (folder / file).read_text(encoding='utf-8').splitlines()
                           if line.startswith('import ')]
                self.assertTrue(imports, file)
                for module in imports:
                    self.assertTrue(module.startswith('Mathlib.') or module in local, (file, module))

    def test_input_roots_cover_every_path_the_package_copies(self):
        # qualitative/prepare.py maps a listed module to one of these places.
        roots = gate.OWNER_LEAN_INPUT_ROOTS
        self.assertTrue(gate.OWNER_LEAN_ROOT in roots and all(root.endswith('/') for root in roots))
        listing = ROOT / 'qualitative/audit/inputs.sha256'
        if not listing.is_file():
            self.skipTest('The package moved; a gate change must name the new roots')
        proof = {p.relative_to(ROOT / 'qualitative/proof').as_posix() for p in (ROOT / 'qualitative/proof').rglob('*.lean')}
        fetched = ('ZInQKernel/Contrib/TauCeti/', 'ZInQBridge/TauCetiMW/')
        copied = 0
        for line in listing.read_text(encoding='utf-8').splitlines():
            name = line.split('  ', 1)[1]
            if not name.startswith('src/') or name[4:] in proof or name[4:].startswith(fetched):
                continue
            rel = name[4:]
            path = ('lean/' + rel if rel.startswith('ZInQ/') else
                    'ThirdParty/GreenTao/' + rel if rel.startswith(('Submission/', 'Submission.lean', 'ChallengeDeps.lean'))
                    else rel)
            self.assertTrue(path.startswith(roots), path)
            self.assertTrue((ROOT / path).is_file(), path)
            copied += 1
        self.assertGreater(copied, 0)


class Command(unittest.TestCase):
    def test_round_trip(self):
        value = record()
        self.assertEqual(gate.parse_owner_lean_command(command(value)), (HEAD, value))
        self.assertEqual(gate.parse_owner_lean_command('\n' + command(value).replace('\n', '\r\n') + '\n'), (HEAD, value))
        self.assertLess(len(command(value).encode()), gate.OWNER_LEAN_LIMIT // 4)

    def test_refusals(self):
        good = command(record())
        fence = f'/protocol-b lean-evidence {HEAD}\n```json\n%s\n```'
        for body in [good + '\nPlease accept.', 'A note first.\n' + good, good.replace(HEAD, HEAD.upper()),
                     good.replace(HEAD, HEAD[:39]), good.replace('```json', '```'), good + '\n```json\n{}\n```',
                     good.replace('/protocol-b lean-evidence', '/protocol-b  lean-evidence'),
                     fence % '[1]', fence % '{"a": 1, "a": 2}', fence % '{"a": NaN}', fence % '{"a": 1',
                     fence % ('[' * 100000 + ']' * 100000)[:gate.OWNER_LEAN_LIMIT // 2],
                     command({'pad': 'x' * gate.OWNER_LEAN_LIMIT}), fence % '{"a": "\ud800"}' + '\ud800',
                     None, '', '/protocol-b review']:
            self.assertIsNone(gate.parse_owner_lean_command(body), str(body)[:80])

    def test_the_command_starts_no_run_and_is_no_other_command(self):
        # The workflow condition names the three commands that start a run.
        self.assertNotIn('lean-evidence', workflow.split('PROTOCOL_B_PYTHON', 1)[0])
        self.assertIsNone(gate.parse_override_command(command(record())))
        gh = OwnerGH()
        item = posted()
        gh.comments = [item]
        provider = Mock(side_effect=AssertionError('An evidence comment starts no review'))
        _, app, errors, state = run_pipeline(gh, provider=provider, finalize=False,
                                             event={'issue': {'number': 1}, 'comment': item, 'sender': {'login': 'owner'}})
        provider.assert_not_called()
        self.assertEqual((errors, state, app.created), ([], None, []))


class Binding(unittest.TestCase):
    def test_counts_every_input_root_and_nothing_else(self):
        binding = gate.owner_lean_binding(tree())
        self.assertEqual(binding['files'], 11)
        self.assertEqual(binding['roots'], list(gate.OWNER_LEAN_INPUT_ROOTS))
        self.assertEqual(binding['excluded'], list(gate.OWNER_LEAN_NOT_INPUTS))
        for path in ['qualitative/proof/HeightBound.lean', 'qualitative/audit/inputs.sha256', 'qualitative/prepare.py',
                     'lean/ZInQ/Basic.lean', 'ThirdParty/GreenTao/Submission.lean', 'ZInQKernel/Model/A.lean']:
            self.assertNotEqual(gate.owner_lean_binding(edited(path, sha='0' * 40)), binding, path)
        for path in ['qualitative/README.md', 'qualitative/NOTICE', 'qualitative/THIRD_PARTY_NOTICES.md',
                     'qualitative/licences/Mathlib/LICENSE', 'ZInQKernel.lean', 'lean/Frozen/Target.lean',
                     'README.md', 'docs/x.md']:
            self.assertEqual(gate.owner_lean_binding(edited(path, sha='0' * 40)), binding, path)

    def test_added_removed_and_mode_changes_count(self):
        binding = gate.owner_lean_binding(tree())
        self.assertEqual(gate.owner_lean_binding(tree() + [blob('qualitative/proof/Extra.lean')])['files'], 12)
        self.assertNotEqual(gate.owner_lean_binding(edited('qualitative/setup.sh', mode='100644')), binding)
        self.assertEqual(gate.owner_lean_binding([e for e in tree() if e['path'] != 'ZInQKernel/Model/A.lean'])['files'], 10)
        self.assertEqual(gate.owner_lean_binding(list(reversed(tree()))), binding)

    def test_only_the_named_documents_are_left_out(self):
        binding = gate.owner_lean_binding(tree())
        for path, counted in [('qualitative/proof/README.md', True), ('qualitative/README.md.lean', True),
                              ('qualitative/licences/New/LICENSE', False), ('qualitative/licences.lean', True),
                              ('qualitative2/x.lean', False), ('lean/ZInQ.lean', False), ('ZInQKernelX/a.lean', False)]:
            self.assertEqual(gate.owner_lean_binding(tree() + [blob(path)]) != binding, counted, path)

    def test_links_submodules_and_control_characters_are_refused(self):
        for extra in [blob('qualitative/proof/Link.lean', mode='120000'), blob('ZInQKernel/Link.lean', mode='120000'),
                      {'path': 'qualitative/vendor', 'mode': '160000', 'type': 'commit', 'sha': '4' * 40},
                      blob('qualitative/proof/a\n100644 ' + '0' * 40 + '\tqualitative/proof/b.lean')]:
            with self.assertRaises(ValueError):
                gate.owner_lean_binding(tree() + [extra])

    def test_a_head_without_the_package_is_refused(self):
        with self.assertRaisesRegex(ValueError, 'no build inputs under qualitative/'):
            gate.owner_lean_binding([e for e in tree() if not e['path'].startswith('qualitative')])


class Record(unittest.TestCase):
    PINS = PINS

    def check(self, value, number=1, entries=None, pins=None):
        gate.validate_owner_lean_record(value, number, gate.owner_lean_binding(entries or tree()), pins or self.PINS)

    def refused(self, edit, reason, **kwargs):
        value = record()
        edit(value)
        with self.assertRaisesRegex(ValueError, 'Lean evidence refused: ' + reason):
            self.check(value, **kwargs)

    def test_a_passed_record_of_these_inputs_is_accepted(self):
        self.check(record())
        self.check(record(note='extra fields are allowed'))

    def test_identity(self):
        self.refused(lambda r: None, 'another pull request', number=2)
        self.refused(lambda r: r.update(schema='lean-evidence/v2'), 'schema')
        self.refused(lambda r: r.update(status='failed'), 'status')
        self.refused(lambda r: r.update(provenance='ci'), 'provenance')
        self.refused(lambda r: r.update(pull_request='1'), 'another pull request')
        self.refused(lambda r: r.update(pull_request=True), 'another pull request')
        self.refused(lambda r: r.update(built_commit='e9e454f5'), 'built_commit')
        self.refused(lambda r: r.pop('built_tree'), 'built_tree')
        self.refused(lambda r: r.update(base_at_run=None), 'base_at_run')

    def test_binding_and_pins(self):
        self.refused(lambda r: None, 'build inputs differ', entries=edited('ZInQKernel/Model/A.lean', sha='0' * 40))
        self.refused(lambda r: r['input_binding'].update(excluded=['qualitative/README.md']), 'build inputs differ')
        self.refused(lambda r: r['input_binding'].update(roots=['qualitative/']), 'build inputs differ')
        self.refused(lambda r: None, 'pin differs from this head: library_commit', pins=dict(self.PINS, library_commit='d' * 40))
        self.refused(lambda r: None, 'pin differs from this head: toolchain', pins=dict(self.PINS, toolchain='leanprover/lean4:v4.35.0'))
        self.refused(lambda r: None, 'pin differs', pins=dict(self.PINS, library_commit=''))
        self.refused(lambda r: r['pins'].update(own_source_check_verified=1379), 'input list counts')
        self.refused(lambda r: r['pins'].update(fork_commit='main'), 'pin differs from this head: fork_commit')
        self.refused(lambda r: r['pins'].update(input_list_sha256='1' * 64), 'pin differs from this head: input_list_sha256')
        self.refused(lambda r: r['pins'].pop('library_inventory_sha256'), 'library inventory')

    def test_build(self):
        for field in ('lake_exit_code', 'error_lines', 'sorry_lines', 'library_modules_rebuilt', 'dependency_tree_differences'):
            self.refused(lambda r, f=field: r['build'].update({f: 1}), 'build: ' + field)
            self.refused(lambda r, f=field: r['build'].update({f: False}), 'build: ' + field)
            self.refused(lambda r, f=field: r['build'].pop(f), 'build: ' + field)
        self.refused(lambda r: r['build']['patched_package_files'].update(changed=1), 'build: patched package files')
        self.refused(lambda r: r['build']['patched_package_files'].update(missing=False), 'build: patched package files')
        self.refused(lambda r: r['build'].update(project_modules_built=0), 'build: project_modules_built')

    def test_the_staged_tree_must_be_exactly_the_bound_files(self):
        self.refused(lambda r: r['build'].pop('staged_tree'), 'build: the staged tree is not exactly the bound inputs')
        self.refused(lambda r: r['build']['staged_tree'].update(sha256='0' * 64), 'build: the staged tree')
        self.refused(lambda r: r['build'].update(staged_tree=r['input_binding']), 'build: the staged tree')

    def test_a_build_that_could_read_a_left_out_document_is_refused(self):
        # A module may read qualitative/README.md while it elaborates. The
        # binding leaves that file out, so the folder that was built must not
        # have held it. Here the build ran on all four roots as checked out.
        with patch.object(gate, 'OWNER_LEAN_NOT_INPUTS', ()):
            whole = gate.owner_lean_binding(tree())
        self.assertEqual(whole['files'], gate.owner_lean_binding(tree())['files'] + 4)
        self.refused(lambda r: r['build'].update(staged_tree={'files': whole['files'], 'sha256': whole['sha256']}),
                     'build: the staged tree is not exactly the bound inputs')
        # The same count with one left-out document in place of a bound file.
        swapped = gate.owner_lean_binding([e for e in tree() if e['path'] != 'ZInQKernel/Model/A.lean']
                                          + [blob('qualitative/proof/README.lean')])
        self.assertEqual(swapped['files'], gate.owner_lean_binding(tree())['files'])
        self.refused(lambda r: r['build'].update(staged_tree={'files': swapped['files'], 'sha256': swapped['sha256']}),
                     'build: the staged tree is not exactly the bound inputs')

    def test_tools_and_the_clean_verifier_are_named(self):
        self.refused(lambda r: r.pop('tools_sha256'), 'tool hashes')
        self.refused(lambda r: r['tools_sha256'].pop('con-leche'), 'tool hashes')
        self.refused(lambda r: r['tools_sha256'].update(lean='abc'), 'tool hashes')
        self.refused(lambda r: r['isolation'].pop('clean_mathlib_commit'), 'isolation: clean verifier Mathlib commit')
        self.refused(lambda r: r['isolation'].update(clean_mathlib_commit='main'), 'isolation: clean verifier Mathlib commit')
        value = record()
        value['tools_sha256']['lake'] = 'b' * 64
        self.check(value)

    def test_theorems(self):
        first = lambda r: r['theorems'][0]
        self.refused(lambda r: r.update(theorems=[]), 'theorem list')
        self.refused(lambda r: first(r).update(name='ZInQ.Bridge.headline'), 'theorem list')
        self.refused(lambda r: r['theorems'].append(copy.deepcopy(first(r))), 'theorem list')
        self.refused(lambda r: first(r)['statement_files_sha256'].update({'ReferenceBounds.lean': '0' * 64}), NAME + ': statement files')
        self.refused(lambda r: first(r)['statement_files_sha256'].pop('WrongBound.lean'), NAME + ': statement files')
        self.refused(lambda r: first(r)['axioms_printed_by_build'].append('sorryAx'), NAME + ': axioms outside')
        self.refused(lambda r: first(r).update(axiom_records_in_export=['propext']), NAME + ': axioms outside')
        self.refused(lambda r: first(r).update(axioms_printed_by_build=['propext', 'Lean.ofReduceBool'],
                                               axiom_records_in_export=['propext', 'Lean.ofReduceBool']), NAME + ': axioms outside')
        self.refused(lambda r: first(r).update(standalone_verdict='con-leche: accepted 487083 declarations'), NAME + ': standalone verdict')
        self.refused(lambda r: first(r)['declarations'].update(standalone=487084), NAME + ': solution counts differ')
        self.refused(lambda r: first(r)['declarations'].update(request=2927), NAME + ': comparison verdict')
        self.refused(lambda r: first(r).update(comparison_verdicts=first(r)['comparison_verdicts'][:1]), NAME + ': comparison verdicts')
        self.refused(lambda r: first(r)['comparison_verdicts'].__setitem__(
            1, 'con-leche: theorem ZInQ.Bridge.headline justified by the solution'), NAME + ': theorem verdict')
        self.refused(lambda r: first(r).update(control_rejected=None), NAME + ': the wrong-type control')
        self.refused(lambda r: first(r).update(
            control_rejected='con-leche: accepted 2926 declarations, 1 axioms justified by the solution'), NAME + ': the wrong-type control')
        self.refused(lambda r: first(r).update(export_sha256='a2515e4a'), NAME + ': export or request')

    def test_isolation_and_logs(self):
        self.refused(lambda r: r['isolation'].update(build_network='net=up'), 'isolation: the build had a network')
        self.refused(lambda r: r['isolation'].update(build_uid=0), 'isolation: the build ran as root')
        self.refused(lambda r: r['isolation'].update(build_uid=True), 'isolation: the build ran as root')
        self.refused(lambda r: r['isolation'].update(toolchain_unchanged_and_root_owned='no'), 'isolation: toolchain')
        self.refused(lambda r: r['isolation']['clean_guest_wall_check_after'].update(fail=1), 'isolation: clean_guest_wall_check_after')
        self.refused(lambda r: r['isolation'].update(clean_guest_wall_check_before={'pass': 0, 'fail': 0}), 'isolation: clean_guest_wall_check_before')
        self.refused(lambda r: r.pop('isolation'), 'isolation')
        self.refused(lambda r: r.update(log_lists_sha256={}), 'log lists')
        self.refused(lambda r: r['log_lists_sha256'].update({'build.sha256': 'abc'}), 'log lists')


class Evidence(unittest.TestCase):
    def read(self, gh):
        return gate.owner_lean_evidence(gh, gh.pr, gh.comments)

    def test_an_unedited_admin_record_is_accepted(self):
        gh = OwnerGH()
        gh.comments = [comment('Looks good.', 'author'), posted()]
        got = self.read(gh)
        self.assertEqual((got['comment'], got['admin'], got['provenance']), (31, 'owner', 'owner_attested_local'))
        self.assertEqual((got['head'], got['base'], got['attested_head'], got['built_tree']), (HEAD, BASE, HEAD, TREE_HEAD))
        self.assertEqual((got['built_commit'], got['base_at_run'], got['pins']), (HEAD, BASE, PINS))
        self.assertEqual(got['input_binding'], gate.owner_lean_binding(tree()))
        self.assertEqual(got['theorems'], [NAME])
        self.assertEqual((got['tools_sha256'], got['clean_mathlib_commit']), (TOOLS, MATHLIB))
        self.assertEqual(got['record_sha256'], hashlib.sha256(json.dumps(record(), sort_keys=True).encode()).hexdigest())
        # One listing of the commit's top folder per root, one per folder on the way down, one subtree each.
        self.assertEqual(len(gh.tree_reads), 10)
        self.assertEqual(sum(read.endswith('?recursive=1') for read in gh.tree_reads), 4)
        self.assertNotIn(TREE_HEAD + '?recursive=1', ' '.join(gh.tree_reads))

    def test_roots_are_read_as_subtrees_and_must_be_complete(self):
        gh = OwnerGH()
        self.assertEqual(gate.owner_lean_binding(gate.owner_lean_entries(gh, TREE_HEAD)), gate.owner_lean_binding(tree()))
        gh.truncated = {gh.folder_id(TREE_HEAD, 'ZInQKernel')}
        with self.assertRaisesRegex(ValueError, 'Incomplete source tree'):
            gate.owner_lean_entries(gh, TREE_HEAD)
        gh = OwnerGH()
        gh.trees[HEAD] = (TREE_HEAD, [e for e in tree() if not e['path'].startswith('ThirdParty/')])
        self.assertEqual(gate.owner_lean_binding(gate.owner_lean_entries(gh, TREE_HEAD))['files'], 10)
        gh.trees[HEAD] = (TREE_HEAD, [e for e in tree() if not e['path'].startswith('lean/')] + [blob('lean/ZInQ')])
        with self.assertRaisesRegex(ValueError, 'not an ordinary folder: lean/ZInQ/'):
            gate.owner_lean_entries(gh, TREE_HEAD)

    def test_no_record_and_records_without_authority(self):
        for comments in ([], [comment('/protocol-b review', 'owner')], [posted(user='author')],
                         [dict(posted(user='author'), updated_at='later')],
                         [dict(posted(), user={'login': 'owner', 'type': 'Bot'})], [dict(posted(), user=None)],
                         [dict(posted(), body=None)]):
            gh = OwnerGH()
            gh.comments = comments
            with self.assertRaisesRegex(ValueError, 'No repository admin has posted'):
                self.read(gh)

    def test_an_edited_admin_record_is_refused_and_no_older_one_stands_in(self):
        for change in ({'updated_at': 'later'}, {'_lastEditedAt': 'now'}, {'_editor': {'login': 'owner'}}):
            with self.subTest(change=change):
                gh = OwnerGH()
                gh.comments = [dict(posted(), **change)]
                with self.assertRaisesRegex(ValueError, 'the newest admin record was edited'):
                    self.read(gh)
                # What the edited record said at first is unknown. An older pass does not apply.
                gh.comments = [posted(), dict(posted(record(status='failed'), ident=32), **change)]
                with self.assertRaisesRegex(ValueError, 'the newest admin record was edited'):
                    self.read(gh)
                gh.comments.append(posted(record(note='rebuilt'), ident=33))
                self.assertEqual(self.read(gh)['comment'], 33)

    def test_the_registered_statement_files_are_hashed_on_the_default_branch(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        self.read(gh)
        self.assertEqual({(path, BASE) for path in TARGET_BLOBS}, {r for r in gh.blob_reads if r[0] in TARGET_BLOBS})
        self.assertTrue(all(ref == HEAD for path, ref in gh.blob_reads if path not in TARGET_BLOBS))
        for path in TARGET_BLOBS:
            gh = OwnerGH()
            gh.comments = [posted()]
            gh.blobs[path] = gh.blobs[path] + b'-- a later edit\n'
            with self.subTest(path=path), self.assertRaisesRegex(
                    ValueError, path + ' on the default branch is not the registered statement file'):
                self.read(gh)
            gh = OwnerGH()
            gh.comments, gh.missing = [posted()], {path}
            with self.subTest(missing=path), self.assertRaisesRegex(ValueError, 'is not the registered statement file'):
                self.read(gh)
            self.assertEqual(gh.tree_reads, [])

    def test_another_writer_can_neither_mask_nor_block_the_admin_record(self):
        gh = OwnerGH()
        gh.comments = [posted(), posted(record(status='failed'), user='author', ident=32),
                       comment(f'/protocol-b lean-evidence {HEAD}\n```json\n' + '[' * 20000 + '\n```', 'author')]
        self.assertEqual(self.read(gh)['comment'], 31)

    def test_an_admin_comment_that_may_have_been_a_record_lets_no_older_one_decide(self):
        def appended(item):
            item.update(body=item['body'] + '\nThis run was withdrawn.', _lastEditedAt='now')

        def never_parsed(item):
            item.update(body=item['body'][:-3])

        def too_long(item):
            item.update(body=item['body'] + ' ' * gate.OWNER_LEAN_LIMIT)

        def put_after_other_text(item):
            item.update(body='Withdrawn.\n' + item['body'], _lastEditedAt='now')

        cases = {'a sentence appended to a record': (appended, 'is not a well-formed record'),
                 'a record that never parsed': (never_parsed, 'is not a well-formed record'),
                 'a record over the size limit': (too_long, 'is not a well-formed record'),
                 'a record edited to follow other text': (put_after_other_text, 'names the command was edited')}
        for name, (change, message) in cases.items():
            gh = OwnerGH()
            newer = posted(record(status='failed'), ident=32)
            change(newer)
            self.assertIsNone(gate.parse_owner_lean_command(newer['body']))
            gh.comments = [posted(), newer]
            with self.subTest(name), self.assertRaisesRegex(ValueError, message):
                self.read(gh)
            # A newer well-formed record decides again.
            gh.comments.append(posted(record(note='rebuilt'), ident=33))
            self.assertEqual(self.read(gh)['comment'], 33)
        # An unedited mention inside other text never was a record. Another writer's comment is
        # skipped whatever it holds, edited or not.
        gh = OwnerGH()
        gh.comments = [posted(), comment('The /protocol-b lean-evidence record above stands.', 'owner'),
                       dict(comment('/protocol-b lean-evidence oops', 'author'), _lastEditedAt='now'),
                       dict(comment('Not /protocol-b lean-evidence at all.', 'author'), _lastEditedAt='now')]
        self.assertEqual(self.read(gh)['comment'], 31)

    def test_one_permission_lookup_per_account_within_a_reading(self):
        gh = OwnerGH()
        gh.comments = [posted()] + [posted(record(note=str(i)), user='author', ident=40 + i) for i in range(5)]
        self.assertEqual(self.read(gh)['comment'], 31)
        self.assertEqual(sorted(gh.permission_reads), ['author', 'owner'])
        # Nothing is kept between readings, so the next one sees a lost role.
        gh.admins.clear()
        with self.assertRaisesRegex(ValueError, 'No repository admin has posted'):
            self.read(gh)
        self.assertEqual(sorted(gh.permission_reads), ['author', 'author', 'owner', 'owner'])

    def test_the_newest_admin_record_decides(self):
        gh = OwnerGH()
        gh.comments = [posted(), posted(record(status='failed'), ident=32)]
        with self.assertRaisesRegex(ValueError, 'status is not passed'):
            self.read(gh)
        gh.comments.append(posted(record(note='rebuilt'), ident=33))
        self.assertEqual(self.read(gh)['comment'], 33)

    def test_the_branch_must_hold_the_current_default_tip(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.main_sha = 'c' * 40
        with self.assertRaisesRegex(ValueError, 'current default-branch tip'):
            self.read(gh)
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.comparison = {'behind_by': 1, 'merge_base_commit': {'sha': BASE}}
        with self.assertRaisesRegex(ValueError, 'Update the PR branch'):
            self.read(gh)
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.pr['base']['ref'] = 'release'
        with self.assertRaisesRegex(ValueError, 'current default-branch tip'):
            self.read(gh)
        self.assertEqual(gh.tree_reads, [])

    def test_a_record_survives_a_push_that_changes_no_build_input(self):
        # The record was built at BUILT. The head later gained a README change and a merge of main.
        gh = OwnerGH()
        gh.trees = {HEAD: (TREE_HEAD, edited('qualitative/README.md', sha='0' * 40)), BUILT: (TREE_BUILT, tree())}
        gh.comments = [posted(record(built_commit=BUILT, built_tree=TREE_BUILT), head=BUILT)]
        got = self.read(gh)
        self.assertEqual((got['attested_head'], got['built_commit'], got['built_tree'], got['head']),
                         (BUILT, BUILT, TREE_BUILT, HEAD))

    def test_a_push_that_changes_a_build_input_voids_the_record(self):
        for path in ('qualitative/proof/HeightBound.lean', 'ZInQKernel/Model/A.lean', 'qualitative/openai-math.rev'):
            gh = OwnerGH()
            gh.trees = {HEAD: (TREE_HEAD, edited(path, sha='0' * 40)), BUILT: (TREE_BUILT, tree())}
            gh.comments = [posted(record(built_commit=BUILT, built_tree=TREE_BUILT), head=BUILT)]
            with self.assertRaisesRegex(ValueError, 'build inputs differ from this head'):
                self.read(gh)

    def test_the_built_commit_is_checked_against_the_repository(self):
        gh = OwnerGH()
        gh.comments = [posted(record(built_commit=BUILT, built_tree=TREE_BUILT))]
        with self.assertRaisesRegex(ValueError, 'cannot be read through this repository'):
            self.read(gh)
        gh.trees[BUILT] = (TREE_BUILT, edited('lean/ZInQ/Basic.lean', sha='0' * 40))
        with self.assertRaisesRegex(ValueError, 'other build inputs than this head'):
            self.read(gh)
        gh.trees[BUILT] = (TREE_BUILT, tree())
        gh.comments = [posted(record(built_commit=BUILT, built_tree='3' * 40))]
        with self.assertRaisesRegex(ValueError, 'another tree than the record states'):
            self.read(gh)
        gh.comments = [posted(record(built_tree='3' * 40))]
        with self.assertRaisesRegex(ValueError, 'another tree than the record states'):
            self.read(gh)

    def test_a_pin_file_at_the_head_must_match(self):
        gh = OwnerGH()
        gh.comments = [posted(record(pins=dict(record()['pins'], library_commit='d' * 40)))]
        with self.assertRaisesRegex(ValueError, 'pin differs from this head: library_commit'):
            self.read(gh)
        gh = OwnerGH()
        gh.comments, gh.missing = [posted()], {'qualitative/lean-toolchain'}
        with self.assertRaisesRegex(ValueError, 'this head has no readable qualitative/lean-toolchain'):
            self.read(gh)

    def test_the_input_list_and_the_fork_pin_are_read_from_the_head(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.blobs['qualitative/audit/inputs.sha256'] += b'1' * 64 + b'  proof/Added.lean\n'
        with self.assertRaisesRegex(ValueError, 'pin differs from this head: input_list_sha256'):
            self.read(gh)
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.blobs['qualitative/prepare.py'] = PIN_BLOBS['qualitative/prepare.py'].replace(b'f' * 40, b'a' * 40)
        with self.assertRaisesRegex(ValueError, 'pin differs from this head: fork_commit'):
            self.read(gh)
        for script in (b'REV = "main"\n', b'# REV = "' + b'f' * 40 + b'"\n',
                       PIN_BLOBS['qualitative/prepare.py'] * 2, b'    REV = "' + b'f' * 40 + b'"\n'):
            gh = OwnerGH()
            gh.comments = [posted()]
            gh.blobs['qualitative/prepare.py'] = script
            with self.assertRaisesRegex(ValueError, 'prepare.py at this head names no single fork commit'):
                self.read(gh)
        gh = OwnerGH()
        gh.comments = [posted()]
        gh.blobs['qualitative/prepare.py'] = PIN_BLOBS['qualitative/prepare.py'].replace(b'\n', b'\r\n')
        self.assertEqual(self.read(gh)['pins']['fork_commit'], 'f' * 40)

    def test_the_package_script_on_the_default_branch_names_one_fork_commit(self):
        path, pattern = gate.OWNER_LEAN_FORK_PIN
        self.assertEqual(len(gate.re.findall(pattern, (ROOT / path).read_text(encoding='utf-8'), gate.re.M)), 1)
        self.assertTrue((ROOT / gate.OWNER_LEAN_INPUT_LIST).is_file())
        for path in gate.OWNER_LEAN_PIN_FILES.values():
            self.assertTrue((ROOT / path).is_file())


class OutsideAdmission(unittest.TestCase):
    """An unattended request has no evidence to offer, so it stops before a reservation or a triage call."""

    @staticmethod
    def touching():
        moved = outside_file('docs/notes/Old.lean')
        moved.update(status='renamed', previous_filename='qualitative/proof/Old.lean')
        return {'a document that the binding leaves out': outside_file('qualitative/README.md'),
                'a proof module': outside_file('qualitative/proof/HeightBound.lean', 'theorem t : True := trivial',
                                               'theorem t : True := by trivial'),
                'a rename out of the root': moved}

    def test_the_mechanical_screen_stops_the_lane(self):
        for name, item in self.touching().items():
            with self.subTest(name):
                result = gate.outside_screen(outside_pr(), [item], True, [], NOW)
                self.assertEqual((result['allowed'], result['reason']), (False, 'lean_owner_evidence'))
                self.assertIn('/protocol-b lean-evidence', result['detail'])
                self.assertIn("a collaborator's /protocol-b review", result['detail'])
        self.assertTrue(gate.outside_screen(outside_pr(), [outside_file()], True, [], NOW)['allowed'])
        # A protected file under the root keeps the reason it already had.
        result = gate.outside_screen(outside_pr(), [outside_file('qualitative/lean-toolchain')], True, [], NOW)
        self.assertEqual(result['reason'], 'protected_path')

    def test_no_slot_is_reserved_and_no_triage_model_is_called(self):
        for name, item in self.touching().items():
            with self.subTest(name):
                reserve, update, provider, refresh = Mock(), Mock(), Mock(), Mock()
                result = gate.outside_admit(candidate(), [item], True, [], NOW, [], reserve=reserve, update=update,
                                            provider=provider, refresh=refresh)
                self.assertEqual((result['stage'], result['full_review'], result['screen']['reason']),
                                 ('mechanical', False, 'lean_owner_evidence'))
                for callback in (reserve, update, provider, refresh):
                    callback.assert_not_called()
        # Control: an unrelated small documentation change still reserves one slot and makes one triage call.
        pr = candidate()
        reserve, update = Mock(return_value={'check': 201}), Mock()
        provider, refresh = Mock(return_value=response()), Mock(return_value=(copy.deepcopy(pr), True, True))
        result = gate.outside_admit(pr, [outside_file()], True, [], NOW, [], reserve=reserve, update=update,
                                    provider=provider, refresh=refresh)
        self.assertTrue(result['full_review'])
        self.assertEqual((reserve.call_count, provider.call_count), (1, 1))

    def test_the_real_entry_point_spends_nothing_and_says_why(self):
        harness = outside_runtime.Runtime('test_actual_admission_entry_point_spends_only_after_all_screens')
        for name, item in self.touching().items():
            with self.subTest(name), patch.object(gate, 'outside_reservations') as history:
                result, provider_calls, _ = harness.admission(files=[item])
                self.assertEqual((provider_calls, result['full_review'], result['screen']['reason']),
                                 (0, False, 'lean_owner_evidence'))
                final = harness.write_calls[-1].args[3]['output']
                self.assertIn('Unattended review not admitted', final['summary'])
                self.assertIn('/protocol-b lean-evidence', json.loads(final['text'])['screen']['detail'])
        result, provider_calls, _ = harness.admission()
        self.assertEqual((provider_calls, result['full_review']), (1, True))


class Lane(unittest.TestCase):
    def test_touching_the_root_is_what_selects_the_lane(self):
        self.assertTrue(gate.owner_lean_touched([changed('README.md'), changed('qualitative/proof/A.lean')]))
        self.assertTrue(gate.owner_lean_touched([changed('src/A.lean', previous_filename='qualitative/proof/A.lean')]))
        self.assertTrue(gate.owner_lean_touched([changed('qualitative/README.md', status='removed')]))
        for path in ('qualitative.md', 'ZInQKernel/A.lean', 'lean/ZInQ/A.lean', 'docs/qualitative/x.md'):
            self.assertFalse(gate.owner_lean_touched([changed(path)]), path)
        self.assertFalse(gate.owner_lean_touched([]))

    def test_other_pull_requests_are_untouched(self):
        gh = OwnerGH(files=[changed('p.tex')])
        seen = []
        _, app, errors, state = run_pipeline(gh, provider=lambda reviewer: seen.append(reviewer.input) or report())
        self.assertEqual((errors, len(seen), gh.tree_reads), ([], 2, []))
        self.assertTrue(all('lean_owner_evidence' not in item for item in seen))
        self.assertNotIn('owner_lean_evidence', state)
        self.assertNotIn('owner-attested', app.final['output']['summary'])
        self.assertIsNone(json.loads(gate.decision_text(state, state['reports'], []))['owner_lean_provenance'])

    def test_no_model_is_called_without_a_valid_record(self):
        cases = [([], 'No repository admin has posted'),
                 ([posted(user='author')], 'No repository admin has posted'),
                 ([posted(record(status='failed'))], 'status is not passed'),
                 ([posted(record(gate.owner_lean_binding(edited('qualitative/prepare.py', sha='0' * 40))))], 'build inputs differ')]
        for comments, reason in cases:
            gh = OwnerGH()
            gh.comments = comments
            provider = Mock(side_effect=AssertionError('No review before evidence'))
            with self.subTest(reason=reason), patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
                _, app, _, state = run_pipeline(gh, provider=provider)
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'action_required')
                self.assertIn('awaits owner-attested build evidence', state['summary'])
                self.assertIn('No model was called', state['summary'])
                self.assertIn(reason, state['summary'])
                self.assertEqual(gh.merge_requests, [])

    def test_a_valid_record_reaches_both_reviewers_and_the_summary(self):
        gh = OwnerGH(files=[changed('qualitative/proof/HeightBound.lean'), changed('qualitative/README.md')])
        gh.comments = [posted()]
        seen = []

        def provider(reviewer):
            seen.append(reviewer.input['lean_owner_evidence'])
            self.assertIn('owner-attested evidence', reviewer.instructions)
            self.assertIn('registered statement file', reviewer.instructions)
            self.assertIn('Do not set scope_complete to false', reviewer.instructions)
            self.assertEqual(reviewer.input['lean_owner_evidence']['reduced_scope'],
                             ['qualitative/proof/HeightBound.lean'])
            self.assertNotIn('EVERY changed Lean hunk', reviewer.instructions)
            self.assertNotIn('lean_kernel_evidence', reviewer.input)
            # The record is an ordinary comment, so a reviewer covers it by reading the discussion.
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual(errors, [])
        self.assertEqual(len(seen), 2)
        self.assertEqual(seen[0], seen[1])
        self.assertEqual(seen[0]['record'], record())
        self.assertEqual(state['review_profile']['name'], 'full')
        self.assertEqual(app.final['conclusion'], 'success')
        summary = app.final['output']['summary']
        self.assertNotIn('Proof modules were kernel-checked', summary)
        for limit in gate.OWNER_LEAN_LIMITS:
            self.assertIn(limit, summary)
        self.assertIn('con-leche, SHA-256 ' + TOOLS['con-leche'], summary)
        self.assertIn("the clean verifier's Mathlib commit " + MATHLIB, summary)
        for text in ('an owner-attested local build, not a hosted CI run', 'Admin owner posted the record',
                     'issuecomment-31', 'The gate cannot check that the run happened or was isolated',
                     'accepted as pinned and unreviewed', NAME, 'library ' + 'c' * 40, 'fork ' + 'f' * 40,
                     'The command names head ' + HEAD, 'built commit ' + HEAD,
                     'when the default branch was at ' + BASE, "the admin's acceptance of the pins it names"):
            self.assertIn(text, summary)
        stored = json.loads(gate.decision_text(state, state['reports'], []))['owner_lean_provenance']
        self.assertEqual((stored['admin'], stored['comment'], stored['built_commit']), ('owner', 31, HEAD))
        self.assertEqual((stored['attested_head'], stored['base_at_run'], stored['pins']), (HEAD, BASE, PINS))
        self.assertEqual(stored['input_binding'], gate.owner_lean_binding(tree()))
        self.assertNotIn('record', stored)
        self.assertEqual(stored['limits'], list(gate.OWNER_LEAN_LIMITS))
        self.assertEqual((stored['tools_sha256'], stored['clean_mathlib_commit']), (TOOLS, MATHLIB))

    def test_the_record_is_discussion_that_a_review_must_cover(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        self.assertEqual(len(gate.history_coverage(gate.history(gh, gh.pr)[0])), 1)
        _, app, errors, state = run_pipeline(gh, provider=lambda reviewer: report())
        self.assertEqual(app.final['conclusion'], 'failure')
        self.assertEqual(gh.merge_requests, [])

    def test_an_admin_override_still_needs_the_record(self):
        for ready in (False, True):
            gh = OwnerGH()
            gh.admins.add('collaborator')
            app = FakeApp()
            pair = {'astra': envelope(), 'fable': envelope('fable', complete=False, review=report(
                scope_complete=False, not_reviewed=['Interrupted before inspection']))}
            app.prior(pair)
            item = gate.review_scope_item(pair['fable'])['id']
            order = comment('/protocol-b override ' + HEAD + ' ' + item + ' accept incomplete scope', 'collaborator')
            gh.comments = [report_comment(v) for v in pair.values()] + ([posted()] if ready else []) + [order]
            provider = Mock(side_effect=AssertionError('No model during override'))
            with self.subTest(ready=ready):
                _, app, errors, state = run_pipeline(gh, app, provider=provider, event={
                    'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}})
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'success' if ready else 'action_required')
                if ready:
                    self.assertEqual(errors, [])
                    self.assertIn('an owner-attested local build', app.final['output']['summary'])
                    said = [p['body'] for p in gh.posts if p['body'].startswith('Accepted by collaborator override')]
                    self.assertEqual(len(said), 1)
                    self.assertIn(gate.owner_lean_disclosure(state['owner_lean_evidence']), said[0])
                else:
                    self.assertIn('awaits owner-attested build evidence', state['summary'])

    def test_the_instruction_names_what_stays_in_scope(self):
        text = gate.OWNER_LEAN_REVIEW_INSTRUCTION
        for phrase in ('never as a hosted CI', 'docs/research-review/lean-targets/', 'Check the axioms',
                       'every changed file that is not listed in lean_owner_evidence.reduced_scope',
                       'every changed file under lean/ZInQ/, ThirdParty/GreenTao/ and ZInQKernel/, Lean modules included',
                       'proof bodies too, and inspect it for execution and environment effects',
                       'is no evidence for the root project', 'more than that build compiles',
                       'Other declarations in the built modules were only compiled',
                       'changed Lean modules under qualitative/ that reduced_scope lists',
                       'it applies to every other changed Lean file',
                       'accepts them as pinned and unreviewed', 'blocks as usual'):
            self.assertIn(phrase, text)
        for phrase in ('modules that the record covers', 'modules built under this evidence',
                       'which no GitHub-hosted job builds'):
            self.assertNotIn(phrase, text)

    def test_only_changed_lean_modules_under_the_package_root_get_reduced_scope(self):
        files = [changed('qualitative/proof/HeightBound.lean'), changed('qualitative/comparator/challenge.lean'),
                 changed('qualitative/proof/Old.lean', status='removed'), changed('qualitative/prepare.py'),
                 changed('qualitative/README.md'), changed('qualitative/lakefile.toml'),
                 changed('lean/ZInQ/Basic.lean'), changed('ThirdParty/GreenTao/Submission.lean'),
                 changed('ZInQKernel/Model/A.lean'), changed('docs/research-review/lean-targets/x/A.lean'),
                 changed('qualitative/proof/Moved.lean', previous_filename='lean/ZInQ/Moved.lean', status='renamed')]
        self.assertEqual(gate.owner_lean_reduced_scope(files),
                         ['qualitative/comparator/challenge.lean', 'qualitative/proof/HeightBound.lean',
                          'qualitative/proof/Moved.lean'])
        gh = OwnerGH(files=[changed('qualitative/proof/HeightBound.lean'), changed('lean/ZInQ/Basic.lean')])
        gh.comments = [posted()]
        seen = []

        def provider(reviewer):
            seen.append(reviewer.input['lean_owner_evidence']['reduced_scope'])
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual((errors, seen), ([], [['qualitative/proof/HeightBound.lean']] * 2))
        # A mixed pull request is not the Lean profile, so nothing shortens its ordinary review.
        self.assertEqual(state['review_profile']['name'], 'full')

    def test_no_model_is_called_until_the_other_required_checks_have_passed(self):
        for status, conclusion in (('in_progress', None), ('queued', None)):
            gh = OwnerGH()
            gh.comments = [posted()]
            gh.check_runs[0].update(status=status, conclusion=conclusion)
            provider = Mock(side_effect=AssertionError('No review before the checks'))
            with self.subTest(status=status), patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
                _, app, _, state = run_pipeline(gh, provider=provider)
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'action_required')
                self.assertIn('waits until every other required check has passed', state['summary'])
                self.assertIn('No model was called', state['summary'])
                self.assertEqual((state.get('paid_rounds'), gh.merge_requests), (0, []))


README = b'# Sources\n'
# What a sorting says of the rule it was made under.
RULE = {'rule': 'new-exact-copy/v1', 'root': 'src/',
        'folders': ['src/ZInQBridge/TauCetiMW/', 'src/ZInQKernel/Contrib/TauCeti/']}
# The reviewer's own loop, which run_pipeline replaces.
REAL_RUN = gate.Review.run


def importing(extra_files=(), entries=None, comments=None, base_entries=()):
    """A pull request that adds both listed sources and a document under the import root.

    The base has no src/ folder unless base_entries names files there.
    """
    gh = OwnerGH(files=[changed(SRC_A, status='added'), changed(SRC_B, status='added'),
                        changed('src/README.md', status='added'), *extra_files])
    listed = [src_blob(SRC_A), src_blob(SRC_B), src_blob('src/README.md', README)] if entries is None else entries
    gh.trees = {HEAD: (TREE_HEAD, tree() + listed), BASE: (TREE_BASE, tree() + list(base_entries))}
    gh.git_blobs = {git_id(data): data for data in (*SRC_BYTES.values(), README)}
    gh.comments = [posted()] if comments is None else comments
    return gh


def copies_line(paths):
    lines = ''.join(f'{hashlib.sha256(SRC_BYTES[path]).hexdigest()}  {path}\n' for path in paths)
    return hashlib.sha256(lines.encode()).hexdigest()


class InputList(unittest.TestCase):
    """The list the package checks its sources against, read at the head."""

    def test_only_the_plain_format_is_read(self):
        self.assertEqual(gate.owner_lean_list_records(INPUT_LIST),
                         {'proof/HeightBound.lean': '0' * 64,
                          SRC_A: hashlib.sha256(SRC_BYTES[SRC_A]).hexdigest(),
                          SRC_B: hashlib.sha256(SRC_BYTES[SRC_B]).hexdigest()})
        line = b'0' * 64 + b'  a/b.lean\n'
        self.assertEqual(gate.owner_lean_list_records(line + b'1' * 64 + b'  a/b c.lean\n'),
                         {'a/b.lean': '0' * 64, 'a/b c.lean': '1' * 64})
        bad = {'empty': b'', 'a blank line': b'\n', 'no final newline': line[:-1], 'the same path twice': line * 2,
               'binary mode': b'0' * 64 + b' *a/b.lean\n', 'one space': b'0' * 64 + b' a/b.lean\n',
               'a short hash': b'0' * 63 + b'  a/b.lean\n', 'an upper-case hash': b'A' * 64 + b'  a/b.lean\n',
               'a carriage return': b'0' * 64 + b'  a/b.lean\r\n', 'a tab in a path': b'0' * 64 + b'  a\tb.lean\n',
               'an escaped name': b'\\' + b'0' * 64 + b'  a/b.lean\n', 'a backslash in a path': b'0' * 64 + b'  a\\b.lean\n',
               'a path that starts with a space': b'0' * 64 + b'   a/b.lean\n', 'no path': b'0' * 64 + b'  \n',
               'bytes that are not UTF-8': b'0' * 64 + b'  a/\xff.lean\n', 'a trailing blank line': line + b'\n'}
        for name, data in bad.items():
            with self.subTest(name), self.assertRaisesRegex(ValueError, 'is not a well-formed list'):
                gate.owner_lean_list_records(data)

    def test_the_list_on_the_default_branch_is_well_formed(self):
        records = gate.owner_lean_list_records((ROOT / gate.OWNER_LEAN_INPUT_LIST).read_bytes())
        self.assertTrue(any(path.startswith(gate.OWNER_LEAN_IMPORT_ROOT) and path.endswith('.lean') for path in records))

    def test_a_record_repeats_the_number_of_records_in_the_list(self):
        gh = gh_with_record()
        self.assertEqual(gate.owner_lean_evidence(gh, gh.pr, gh.comments)['pins'], PINS)
        for count in (2, 4, 3.0, '3', True, None):
            gh = OwnerGH()
            gh.comments = [posted(record(pins=dict(record()['pins'], input_list_records=count,
                                                    own_source_check_verified=count)))]
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, 'pin differs from this head: input_list_records'):
                gate.owner_lean_evidence(gh, gh.pr, gh.comments)

    def test_a_malformed_list_at_the_head_refuses_every_record(self):
        gh = gh_with_record()
        gh.blobs[gate.OWNER_LEAN_INPUT_LIST] = INPUT_LIST + b'not a record\n'
        with self.assertRaisesRegex(ValueError, 'Lean evidence refused: .* is not a well-formed list'):
            gate.owner_lean_evidence(gh, gh.pr, gh.comments)


class ExactSources(unittest.TestCase):
    """Which changed files under the import root have the bytes of a listed source."""

    @staticmethod
    def sort(gh, files=None, pin=PINS['input_list_sha256']):
        return gate.owner_lean_exact_sources(gh, HEAD, BASE, gh.files if files is None else files, pin)

    def test_identical_copies_are_found_by_hashing_the_blobs_at_the_head(self):
        gh = importing()
        self.assertEqual(self.sort(gh), {
            **RULE, 'list': 'qualitative/audit/inputs.sha256', 'list_sha256': PINS['input_list_sha256'],
            'files': 2, 'sha256': copies_line([SRC_A, SRC_B]), 'other_files': 1,
            'paths': [SRC_A, SRC_B], 'other': ['src/README.md']})
        # Only a listed path is fetched, and the list is read at the head.
        self.assertEqual(sorted(gh.git_blob_reads), sorted(git_id(data) for data in SRC_BYTES.values()))
        self.assertEqual(gh.blob_reads, [(gate.OWNER_LEAN_INPUT_LIST, HEAD)])
        # The root is read as its own subtree, never as one listing of the repository.
        # The base has no such folder here, so its top listing is all that is read.
        self.assertEqual(gh.tree_reads, ['/git/trees/' + TREE_HEAD,
                                         '/git/trees/' + gh.folder_id(TREE_HEAD, 'src') + '?recursive=1',
                                         '/git/trees/' + TREE_BASE])

    def test_anything_else_under_the_root_keeps_ordinary_review(self):
        other = b'theorem b : False := sorry\n'
        cases = {'other bytes': (src_blob(SRC_A, other), True),
                 'one byte changed': (src_blob(SRC_A, SRC_BYTES[SRC_A][:-1] + b' '), True),
                 'one byte added': (src_blob(SRC_A, SRC_BYTES[SRC_A] + b'\n'), True),
                 'an executable file': (src_blob(SRC_A, mode='100755'), False),
                 'a link': (src_blob(SRC_A, mode='120000'), False),
                 'a submodule': ({'path': SRC_A, 'mode': '160000', 'type': 'commit', 'sha': 'a' * 40}, False),
                 'a file over the limit': (src_blob(SRC_A, size=gate.OWNER_LEAN_COPY_LIMIT + 1), False),
                 'a listing without a size': ({k: v for k, v in src_blob(SRC_A).items() if k != 'size'}, False)}
        for name, (entry, fetched) in cases.items():
            gh = importing(entries=[entry, src_blob(SRC_B), src_blob('src/README.md', README)])
            gh.git_blobs.update({git_id(data): data for data in (
                other, SRC_BYTES[SRC_A][:-1] + b' ', SRC_BYTES[SRC_A] + b'\n')})
            with self.subTest(name):
                result = self.sort(gh)
                self.assertEqual((result['paths'], result['other'], result['files'], result['other_files']),
                                 ([SRC_B], ['src/README.md', SRC_A], 1, 2))
                self.assertEqual(result['sha256'], copies_line([SRC_B]))
                self.assertEqual(entry['sha'] in gh.git_blob_reads, fetched)

    def test_a_path_the_list_does_not_name_or_that_is_not_lean_is_never_a_copy(self):
        new, data = 'src/New.lean', b'theorem n : True := trivial\n'
        gh = importing(extra_files=[changed(new, status='added')],
                       entries=[src_blob(SRC_A), src_blob(SRC_B), src_blob('src/README.md', README), src_blob(new, data)])
        result = self.sort(gh)
        self.assertEqual((result['paths'], result['other']), ([SRC_A, SRC_B], ['src/New.lean', 'src/README.md']))
        self.assertNotIn(git_id(data), gh.git_blob_reads)
        # A listed path under the root that is not a Lean file is not fetched either.
        listed = INPUT_LIST + hashlib.sha256(README).hexdigest().encode() + b'  src/README.md\n'
        gh = importing()
        gh.blobs[gate.OWNER_LEAN_INPUT_LIST] = listed
        result = self.sort(gh, pin=hashlib.sha256(listed).hexdigest())
        self.assertEqual((result['paths'], result['other']), ([SRC_A, SRC_B], ['src/README.md']))
        self.assertNotIn(git_id(README), gh.git_blob_reads)

    def test_removed_files_and_other_folders_are_not_sorted(self):
        # The base has both files and the head has neither: one is removed, one moves out.
        gh = importing(entries=[], base_entries=[src_blob(SRC_A), src_blob(SRC_B)])
        files = [changed(SRC_A, status='removed'), changed('docs/src/x.lean'), changed('lean/src/x.lean'),
                 changed('qualitative/proof/HeightBound.lean'),
                 changed('docs/Moved.lean', status='renamed', previous_filename=SRC_B)]
        self.assertIsNone(self.sort(gh, files))
        # Both commits were listed to compare the removals. Nothing was hashed and the list was not read.
        self.assertEqual((gh.git_blob_reads, gh.blob_reads), ([], []))
        self.assertEqual(gh.tree_reads, ['/git/trees/' + TREE_HEAD, '/git/trees/' + TREE_BASE,
                                         '/git/trees/' + gh.folder_id(TREE_BASE, 'src') + '?recursive=1'])
        # A list that names no path under the root is not compared at all.
        gh = importing()
        self.assertIsNone(self.sort(gh, [changed('docs/src/x.lean'), changed('qualitative/proof/HeightBound.lean')]))
        self.assertEqual((gh.git_blob_reads, gh.tree_reads, gh.blob_reads), ([], [], []))

    def test_the_removed_files_must_be_the_ones_the_base_has_and_the_head_lacks(self):
        refusal = 'the files listed under src/ are not the difference between the base and this head'
        prior = 'src/prior.lean'
        moved = importing(base_entries=[src_blob(prior, SRC_BYTES[SRC_A])])
        rest = [changed(SRC_B, status='added'), changed('src/README.md', status='added')]
        # The list Git gives: one renamed row. The file is not new, so a reviewer sees the move.
        result = self.sort(moved, [changed(SRC_A, status='renamed', previous_filename=prior), *rest])
        self.assertEqual((result['paths'], result['other']), ([SRC_B], ['src/README.md', SRC_A]))
        # The same destinations with the old path left out. The removal would go unseen.
        moved = importing(base_entries=[src_blob(prior, SRC_BYTES[SRC_A])])
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(moved)
        self.assertEqual(moved.git_blob_reads, [])
        # A removed row says the same as the renamed one about what left the folder.
        result = self.sort(moved, [*moved.files, changed(prior, status='removed')])
        self.assertEqual((result['paths'], result['other']), ([SRC_A, SRC_B], ['src/README.md']))
        # A removal the trees do not show: the path was never there, or the head still has it.
        gh = importing()
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(gh, [*gh.files, changed('src/Never.lean', status='removed')])
        gh = importing()
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(gh, [changed(SRC_A, status='removed'), changed(SRC_B, status='added'),
                           changed('src/README.md', status='added')])
        # Only a removed row, while the head in fact adds files.
        gh = importing()
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(gh, [changed('src/Never.lean', status='removed')])
        # A removal listed twice.
        gh = importing(entries=[], base_entries=[src_blob(SRC_A)])
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(gh, [changed(SRC_A, status='removed'), changed(SRC_A, status='removed')])
        self.assertIsNone(self.sort(gh, [changed(SRC_A, status='removed')]))
        # A copy keeps its source, so its earlier name is no removal. A copy out of the folder changes nothing there.
        gh = importing(entries=[src_blob(SRC_A), src_blob(SRC_B), src_blob('src/README.md', README)],
                       base_entries=[src_blob(SRC_B)])
        result = self.sort(gh, [changed(SRC_A, status='copied', previous_filename=SRC_B),
                                changed('src/README.md', status='added')])
        self.assertEqual((result['paths'], result['other']), ([], ['src/README.md', SRC_A]))
        gh = importing(entries=[src_blob(SRC_B)], base_entries=[src_blob(SRC_B)])
        self.assertIsNone(self.sort(gh, [changed('docs/Copy.lean', status='copied', previous_filename=SRC_B)]))
        self.assertEqual(gh.blob_reads, [])

    def test_only_a_newly_added_file_is_a_copy(self):
        # The bytes are those of the listed source every time. An old path, or an
        # earlier version, is something a reviewer has to see.
        old = SRC_A[:-6] + 'Old.lean'
        cases = {'renamed into the folder': changed(SRC_A, status='renamed', previous_filename='qualitative/proof/B.lean'),
                 'renamed inside the folder': changed(SRC_A, status='renamed', previous_filename=old),
                 'copied': changed(SRC_A, status='copied', previous_filename=SRC_B),
                 'modified': changed(SRC_A, status='modified'), 'changed': changed(SRC_A, status='changed'),
                 'no status': {k: v for k, v in changed(SRC_A).items() if k != 'status'},
                 'added with an earlier path': changed(SRC_A, status='added', previous_filename=SRC_B)}
        for name, item in cases.items():
            # A rename inside the folder leaves the base's old path behind.
            gh = importing(base_entries=[src_blob(old, SRC_BYTES[SRC_A])] if name == 'renamed inside the folder' else ())
            with self.subTest(name):
                result = self.sort(gh, [item, changed(SRC_B, status='added'), changed('src/README.md', status='added')])
                self.assertEqual((result['paths'], result['other'], result['files'], result['other_files']),
                                 ([SRC_B], ['src/README.md', SRC_A], 1, 2))
                self.assertEqual(gh.git_blob_reads, [git_id(SRC_BYTES[SRC_B])])

    def test_a_file_the_base_already_has_is_not_new_whatever_github_calls_it(self):
        # The base holds another version of the path. The head has the listed bytes, and the
        # list of changed files calls the file added.
        earlier = b'theorem b : False := sorry\n'
        gh = importing(base_entries=[src_blob(SRC_A, earlier)])
        result = self.sort(gh)
        self.assertEqual((result['paths'], result['other']), ([SRC_B], ['src/README.md', SRC_A]))
        self.assertNotIn(git_id(SRC_BYTES[SRC_A]), gh.git_blob_reads)
        # Both trees were listed, each folder as its own subtree.
        self.assertEqual(gh.tree_reads, ['/git/trees/' + TREE_HEAD,
                                         '/git/trees/' + gh.folder_id(TREE_HEAD, 'src') + '?recursive=1',
                                         '/git/trees/' + TREE_BASE,
                                         '/git/trees/' + gh.folder_id(TREE_BASE, 'src') + '?recursive=1'])

    def test_the_listed_files_must_be_the_difference_between_base_and_head(self):
        refusal = 'the files listed under src/ are not the difference between the base and this head'
        # A file the base has unchanged is not part of the pull request.
        gh = importing(base_entries=[src_blob(SRC_A)])
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(gh)
        self.assertEqual(gh.git_blob_reads, [])
        result = self.sort(gh, [changed(SRC_B, status='added'), changed('src/README.md', status='added')])
        self.assertEqual((result['paths'], result['other']), ([SRC_B], ['src/README.md']))
        # A list read for another head: it lacks a file this head changes, or names one it does not have.
        gh = importing()
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(gh, [changed(SRC_A, status='added'), changed(SRC_B, status='added')])
        gh = importing(extra_files=[changed('src/Ghost.lean', status='added')])
        with self.assertRaisesRegex(ValueError, refusal):
            self.sort(gh)
        self.assertEqual(gh.git_blob_reads, [])
        # A change of mode alone is a difference, and the file is not new.
        gh = importing(entries=[src_blob(SRC_A, mode='100755'), src_blob(SRC_B), src_blob('src/README.md', README)],
                       base_entries=[src_blob(SRC_A)])
        result = self.sort(gh, [changed(SRC_A, status='modified'), changed(SRC_B, status='added'),
                                changed('src/README.md', status='added')])
        self.assertEqual((result['paths'], result['other']), ([SRC_B], ['src/README.md', SRC_A]))

    def test_a_path_listed_twice_is_refused(self):
        gh = importing(extra_files=[changed(SRC_A, status='modified')])
        with self.assertRaisesRegex(ValueError, 'a path under src/ is listed twice'):
            self.sort(gh)
        self.assertEqual((gh.git_blob_reads, gh.tree_reads), ([], []))

    def test_only_the_two_staging_folders_hold_copies(self):
        # Listed sources with the listed bytes, added as new files, outside the two folders.
        self.assertEqual(gate.OWNER_LEAN_COPY_DIRS, ('src/ZInQBridge/TauCetiMW/', 'src/ZInQKernel/Contrib/TauCeti/'))
        data = b'theorem s : True := trivial\n'
        outside = ['src/ZInQKernel/Submission/S.lean', 'src/ZInQKernel/Contrib/TauCetiX/S.lean',
                   'src/ZInQBridge/TauCetiMW.lean', 'src/ZInQKernel/Contrib/TauCeti.lean', 'src/S.lean']
        listed = INPUT_LIST + b''.join(hashlib.sha256(data).hexdigest().encode() + b'  ' + path.encode() + b'\n'
                                       for path in outside)
        gh = importing(extra_files=[changed(path, status='added') for path in outside],
                       entries=[src_blob(SRC_A), src_blob(SRC_B), src_blob('src/README.md', README),
                                *(src_blob(path, data) for path in outside)])
        gh.blobs[gate.OWNER_LEAN_INPUT_LIST] = listed
        gh.git_blobs[git_id(data)] = data
        result = self.sort(gh, pin=hashlib.sha256(listed).hexdigest())
        self.assertEqual((result['paths'], result['other']), ([SRC_A, SRC_B], sorted([*outside, 'src/README.md'])))
        self.assertNotIn(git_id(data), gh.git_blob_reads)
        # They are the folders the package's own recipe fetches from the pinned fork commit.
        recipe = (ROOT / 'qualitative' / 'prepare.py').read_text(encoding='utf-8')
        self.assertIn('TAU = ("ZInQKernel/Contrib/TauCeti/", "ZInQBridge/TauCetiMW/")\n', recipe)
        self.assertEqual(sorted(gate.OWNER_LEAN_COPY_DIRS),
                         sorted('src/' + folder for folder in ('ZInQKernel/Contrib/TauCeti/', 'ZInQBridge/TauCetiMW/')))
        # On the default branch the list names sources in both folders, all of them Lean files,
        # and other sources under src/ that the rule leaves alone.
        records = gate.owner_lean_list_records((ROOT / gate.OWNER_LEAN_INPUT_LIST).read_bytes())
        for folder in gate.OWNER_LEAN_COPY_DIRS:
            inside = [path for path in records if path.startswith(folder)]
            self.assertTrue(inside and all(path.endswith('.lean') for path in inside), folder)
        self.assertTrue(any(path.startswith('src/') and not path.startswith(gate.OWNER_LEAN_COPY_DIRS)
                            for path in records))
        # A change to the recipe or to the list runs these tests.
        triggers = (ROOT / '.github' / 'workflows' / 'protocol-b-pdf-test.yml').read_text(encoding='utf-8')
        for path in ('qualitative/prepare.py', gate.OWNER_LEAN_INPUT_LIST):
            self.assertIn("      - '" + path + "'", triggers.replace('\r\n', '\n'))

    def test_the_documents_of_an_import_keep_ordinary_review(self):
        documents = {'src/README.md': README, 'src/licences/TauCeti/LICENSE': b'Apache\n',
                     'src/licences/TauCeti/NOTICE': b'Notice\n'}
        gh = importing(extra_files=[changed(path, status='added') for path in documents if path != 'src/README.md'],
                       entries=[src_blob(SRC_A), src_blob(SRC_B), *(src_blob(p, d) for p, d in documents.items())])
        result = self.sort(gh)
        self.assertEqual((result['paths'], result['other'], result['other_files']), ([SRC_A, SRC_B], sorted(documents), 3))
        self.assertEqual(sorted(gh.git_blob_reads), sorted(git_id(data) for data in SRC_BYTES.values()))

    def test_the_bytes_received_must_be_the_blob_asked_for(self):
        ident = git_id(SRC_BYTES[SRC_A])
        answers = {'other bytes': {'content': base64.encodebytes(b'other\n').decode()},
                   'another id': {'sha': 'a' * 40}, 'another encoding': {'encoding': 'utf-8'},
                   'no content': {'content': None}, 'content that is not base64': {'content': 'a'}}
        for name, answer in answers.items():
            gh = importing()
            gh.blob_answers[ident] = answer
            with self.subTest(name), self.assertRaisesRegex(ValueError, 'Incomplete blob for Lean evidence: ' + ident):
                self.sort(gh)

    def test_the_list_must_be_the_one_the_record_pins(self):
        gh = importing()
        with self.assertRaisesRegex(ValueError, 'the input list at this head is not the one the record pins'):
            self.sort(gh, pin='e' * 64)
        self.assertEqual(gh.git_blob_reads, [])
        gh = importing()
        gh.missing = {gate.OWNER_LEAN_INPUT_LIST}
        with self.assertRaisesRegex(ValueError, 'this head has no readable qualitative/audit/inputs.sha256'):
            self.sort(gh)

    def test_a_changed_file_must_be_in_a_complete_listing_of_the_head(self):
        gh = importing()
        gh.truncated = {gh.folder_id(TREE_HEAD, 'src')}
        with self.assertRaisesRegex(ValueError, 'Incomplete source tree for Lean evidence'):
            self.sort(gh)
        gh = importing(base_entries=[src_blob('src/Old.lean', README)])
        gh.truncated = {gh.folder_id(TREE_BASE, 'src')}
        with self.assertRaisesRegex(ValueError, 'Incomplete source tree for Lean evidence'):
            self.sort(gh)
        gh = importing()
        del gh.trees[BASE]
        with self.assertRaises(gate.RequestError):
            self.sort(gh)
        gh = importing(entries=[])
        gh.trees = {HEAD: (TREE_HEAD, tree() + [blob('src')]), BASE: (TREE_BASE, tree())}
        with self.assertRaisesRegex(ValueError, 'A Lean input root is not an ordinary folder: src/'):
            self.sort(gh)


class ImportLane(unittest.TestCase):
    """A pull request that changes files under the import root."""

    def test_a_change_under_the_import_root_selects_the_lane(self):
        self.assertEqual(gate.OWNER_LEAN_LANE_ROOTS, ('qualitative/', 'src/'))
        self.assertFalse(set(gate.OWNER_LEAN_LANE_ROOTS[1:]) & set(gate.OWNER_LEAN_INPUT_ROOTS))
        for item in (changed(SRC_A, status='added'), changed('src/README.md'), changed(SRC_A, status='removed'),
                     changed('docs/A.lean', status='renamed', previous_filename=SRC_A)):
            self.assertTrue(gate.owner_lean_touched([changed('README.md'), item]), item)
        for path in ('src', 'srcs/A.lean', 'docs/src/A.lean', 'lean/src/A.lean', 'Src/A.lean'):
            self.assertFalse(gate.owner_lean_touched([changed(path)]), path)

    def test_no_other_workflow_names_a_lane_root(self):
        # The reviewer instruction says that no hosted job builds from either folder.
        for path in sorted((ROOT / '.github' / 'workflows').iterdir()):
            if path.name == Path(gate.WORKFLOW).name:
                continue
            text = path.read_text(encoding='utf-8')
            if path.name == 'protocol-b-pdf-test.yml':
                # Two trigger paths of the gate's own tests. They start no build.
                for trigger in ('qualitative/prepare.py', gate.OWNER_LEAN_INPUT_LIST):
                    self.assertEqual(text.count("      - '" + trigger + "'"), 1)
                    text = text.replace("      - '" + trigger + "'", '')
            for root in gate.OWNER_LEAN_LANE_ROOTS:
                self.assertIsNone(re.search(r'(?<![A-Za-z0-9_.-])' + re.escape(root), text), (path.name, root))

    def test_no_model_is_called_and_nothing_is_hashed_without_a_record(self):
        for comments, reason in (([], 'No repository admin has posted'),
                                 ([posted(record(status='failed'))], 'status is not passed')):
            gh = importing(comments=comments)
            provider = Mock(side_effect=AssertionError('No review before evidence'))
            with self.subTest(reason=reason), patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
                _, app, _, state = run_pipeline(gh, provider=provider)
                provider.assert_not_called()
                self.assertEqual(app.final['conclusion'], 'action_required')
                self.assertIn('awaits owner-attested build evidence', state['summary'])
                self.assertIn(reason, state['summary'])
                self.assertEqual((gh.git_blob_reads, gh.merge_requests), ([], []))

    def test_the_required_checks_come_before_the_hashing(self):
        gh = importing()
        gh.check_runs[0].update(status='in_progress', conclusion=None)
        provider = Mock(side_effect=AssertionError('No review before the checks'))
        _, app, _, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertIn('waits until every other required check has passed', state['summary'])
        self.assertEqual(gh.git_blob_reads, [])

    def test_identical_copies_leave_the_required_scope_and_the_rest_stays(self):
        gh = importing()
        seen = []

        def provider(reviewer):
            seen.append(reviewer.input['lean_owner_evidence'])
            for phrase in ('Files under src/:', 'exact_sources.other lists every other file this PR adds or changes under src/',
                           'is a file this PR adds under src/ZInQBridge/TauCetiMW/ or src/ZInQKernel/Contrib/TauCeti/',
                           'A file this PR removes from src/ is in neither list',
                           'Items (1) and (3) still apply: read the registered statement files and check the axioms',
                           'No evidence covers those, Lean or not', 'say in your report that no build covers them',
                           'the attested build read nothing from that folder',
                           'the content of the files under src/ that reduced_scope lists'):
                self.assertIn(phrase, reviewer.instructions)
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual((errors, len(seen), app.final['conclusion']), ([], 2, 'success'))
        self.assertEqual(seen[0], seen[1])
        summary = {**RULE, 'list': 'qualitative/audit/inputs.sha256',
                   'list_sha256': PINS['input_list_sha256'], 'files': 2, 'sha256': copies_line([SRC_A, SRC_B]),
                   'other_files': 1}
        self.assertEqual(seen[0]['reduced_scope'], [SRC_A, SRC_B])
        self.assertEqual(seen[0]['exact_sources'], {**summary, 'other': ['src/README.md']})
        said = app.final['output']['summary']
        for text in ('New files under src/ZInQBridge/TauCetiMW/ and src/ZInQKernel/Contrib/TauCeti/ that the gate found '
                     'byte-identical to entries of that input list: 2 '
                     '(SHA-256 over their hash and path lines ' + summary['sha256'] + ')',
                     'Other files that this pull request adds or changes under src/, which no evidence covers and '
                     'which this rule leaves to ordinary review: 1.',
                     'The bound build inputs are not under src/, so the attested build read nothing from that folder.'):
            self.assertIn(text, said)
        self.assertEqual(state['owner_lean_evidence']['exact_sources']['paths'], [SRC_A, SRC_B])
        # A saved decision keeps the counts and hashes. The paths stay out of the check.
        stored = json.loads(app.final['output']['text'])['owner_lean_provenance']
        self.assertEqual(stored['exact_sources'], summary)
        self.assertEqual(gate.owner_lean_disclosure(stored), gate.owner_lean_disclosure(state['owner_lean_evidence']))
        shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
        self.assertIn('byte-identical to entries of that input list: 2', shown[0])

    def test_the_text_of_an_identical_copy_is_not_sent(self):
        gh = importing()
        sent, packets = [], []

        def provider(reviewer):
            # What run() does before the first request.
            with patch.object(gate, 'record'):
                reviewer.prepare_initial_input()
            sent.append({item['filename']: item for item in reviewer.input['files']})
            packets.append(reviewer.initial_packet)
            self.assertIn('The inline patch of each identical copy is not sent', reviewer.instructions)
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual((errors, len(sent)), ([], 2))
        for files in sent:
            self.assertEqual(sorted(files), sorted([SRC_A, SRC_B, 'src/README.md']))
            for path in (SRC_A, SRC_B):
                self.assertNotIn('patch', files[path])
                self.assertEqual(files[path]['patch_omitted'], 'Not sent. Identical copy of a listed source, '
                                 'outside the required scope. Not read evidence.')
                self.assertEqual(files[path]['patch_hunks'], ['@@ -1 +1 @@'])
                self.assertEqual({k: v for k, v in files[path].items() if k not in {'patch_omitted', 'patch_hunks'}},
                                 {k: v for k, v in changed(path, status='added').items() if k != 'patch'})
            # A file that is not a copy keeps its patch.
            self.assertEqual(files['src/README.md'], changed('src/README.md', status='added'))
        for packet in packets:
            self.assertEqual((packet['patches_deferred'], packet['deferred_patch_count'], packet['changed_files']),
                             (True, 2, 3))
        # The pull request's own file list is untouched, so the diff identity is.
        self.assertTrue(all('patch' in item for item in gh.files))

    def prepared(self, files, withheld):
        gh = FakeGH()
        review = gate.Review(gh, gh.pr, files, [], {}, {}, 'trusted', 'astra', 'new result or route')
        review.withheld = set(withheld)
        with patch.object(gate, 'record'):
            review.prepare_initial_input()
        return gh, review

    def test_an_oversized_packet_keeps_the_short_note_on_a_copy(self):
        large = '@@ -1 +1 @@\n-old\n+' + 'x' * 120_000
        files = [changed(SRC_A, status='added'), *(changed(f'p{i}.tex', large) for i in range(4))]
        _, review = self.prepared(files, {SRC_A})
        sent = {item['filename']: item for item in review.input['files']}
        self.assertTrue(sent[SRC_A]['patch_omitted'].startswith('Not sent. Identical copy'))
        for i in range(4):
            self.assertTrue(sent[f'p{i}.tex']['patch_omitted'].startswith('Deferred from the initial packet.'))
        self.assertTrue(all('patch' not in item for item in review.input['files']))
        # Each path is counted once.
        self.assertEqual((review.initial_packet['patches_deferred'], review.initial_packet['deferred_patch_count'],
                          review.initial_packet['changed_files']), (True, 5, 5))
        self.assertTrue(all('patch' in item for item in files))

    def test_a_copy_that_github_sent_no_patch_for_is_left_as_it_is(self):
        bare = {k: v for k, v in changed(SRC_A, status='added').items() if k != 'patch'}
        files = [bare, changed('src/README.md', status='added')]
        _, review = self.prepared(files, {SRC_A})
        self.assertEqual(review.input['files'], files)
        self.assertEqual((review.initial_packet['patches_deferred'], review.initial_packet['deferred_patch_count']),
                         (False, 0))

    def test_a_report_with_copies_outside_its_scope_is_not_reused_at_another_head(self):
        # The sorting depends on the head's list and on file modes, which the diff identity does not hold.
        files = [changed(SRC_A, status='added'), changed('src/README.md', status='added')]
        gh, review = self.prepared(files, {SRC_A})
        with self.assertRaisesRegex(ValueError, 'cross-head reuse disabled'):
            gate.make_reuse_binding(gh, gh.pr, files, review)
        with patch.object(gate, 'record'):
            self.assertIsNone(gate.optional_reuse_binding(gh, gh.pr, files, review))
        # The refusal comes from the copies alone: with none outside its scope, the same review is bound.
        gh = FakeGH()
        gh.text = lambda path, ref: 'one\ntwo\nthree' if ref == BASE else 'one\nTWO\nthree'
        plain = [changed('p.tex', '@@ -2 +2 @@\n-two\n+TWO')]
        review = gate.Review(gh, gh.pr, plain, [], {}, {}, 'instructions', 'astra', 'local mathematical')
        self.assertEqual(gate.make_reuse_binding(gh, gh.pr, plain, review)['version'], 3)
        review.withheld = {SRC_A}
        with self.assertRaisesRegex(ValueError, 'cross-head reuse disabled'):
            gate.make_reuse_binding(gh, gh.pr, plain, review)
        # In a run, both saved reports of an import carry no binding, so another head calls both reviewers again.
        gh = importing()
        _, app, errors, state = run_pipeline(gh, provider=reading)
        saved = json.loads(app.final['output']['text'])
        self.assertEqual((errors, sorted(saved['reports'])), ([], sorted(gate.MODELS)))
        moved = json.loads(json.dumps(gh.pr))
        moved['head']['sha'] = 'c' * 40
        for envelope in saved['reports'].values():
            self.assertIsNone(envelope.get('reuse_binding'))
            self.assertFalse(gate.reusable_on_rebase(gh, moved, gh.files, envelope))

    def test_no_patch_is_withheld_outside_the_import_root(self):
        gh = gh_with_record()
        seen = []

        def provider(reviewer):
            with patch.object(gate, 'record'):
                reviewer.prepare_initial_input()
            seen.append((reviewer.withheld, reviewer.input['files'], reviewer.initial_packet['patches_deferred']))
            reviewer.history_read = True
            return report()

        run_pipeline(gh, provider=provider)
        self.assertEqual(seen[0], (set(), gh.files, False))
        # A reviewer outside the lane has nothing withheld either.
        review = gate.Review(gh, gh.pr, [changed('p.tex')], [], {}, {}, 'trusted', 'astra', 'new result or route')
        self.assertEqual(review.withheld, set())

    def test_a_copy_that_differs_is_named_for_ordinary_review(self):
        other = b'theorem b : False := sorry\n'
        gh = importing(entries=[src_blob(SRC_A, other), src_blob(SRC_B), src_blob('src/README.md', README)])
        gh.git_blobs[git_id(other)] = other
        seen = []

        def provider(reviewer):
            seen.append(reviewer.input['lean_owner_evidence'])
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual(errors, [])
        self.assertEqual(seen[0]['reduced_scope'], [SRC_B])
        self.assertEqual((seen[0]['exact_sources']['other'], seen[0]['exact_sources']['other_files']),
                         (['src/README.md', SRC_A], 2))
        self.assertIn('this rule leaves to ordinary review: 2.', app.final['output']['summary'])

    def test_each_blob_is_hashed_once_however_often_the_record_is_read_again(self):
        gh = importing()
        _, app, errors, state = run_pipeline(gh, provider=reading)
        self.assertEqual((errors, app.final['conclusion']), ([], 'success'))
        self.assertEqual(sorted(gh.git_blob_reads), sorted(git_id(data) for data in SRC_BYTES.values()))
        # A later reading compares the record's identity, which holds head and base,
        # and requires the summary of the sorting that the decision was made on.
        stored = json.loads(app.final['output']['text'])['owner_lean_provenance']
        self.assertEqual(stored, accepted(gh)['owner_lean_provenance'])
        before = list(gh.git_blob_reads)
        for recorded in (stored, state['owner_lean_evidence']):
            self.assertEqual(gate.owner_lean_recheck(gh, gh.pr, recorded)['record_sha256'], stored['record_sha256'])
        self.assertEqual(gh.git_blob_reads, before)
        for key in ('head', 'base'):
            self.assertIn(key, gate.OWNER_LEAN_IDENTITY)

    def test_a_decision_is_reused_only_with_the_summary_of_its_sorting(self):
        gh = importing()
        stored = accepted(gh)['owner_lean_provenance']
        self.assertEqual(stored['exact_sources']['rule'], 'new-exact-copy/v1')
        gh.git_blob_reads.clear()
        cases = {'no summary': None, 'a summary that is not an object': 'new-exact-copy/v1',
                 'another rule': dict(stored['exact_sources'], rule='new-exact-copy/v0'),
                 'other folders': dict(stored['exact_sources'], folders=['src/']),
                 'another list': dict(stored['exact_sources'], list_sha256='e' * 64),
                 'another root': dict(stored['exact_sources'], root='qualitative/'),
                 'another list file': dict(stored['exact_sources'], list='qualitative/audit/other.sha256'),
                 'a digest in upper case': dict(stored['exact_sources'], sha256=stored['exact_sources']['sha256'].upper()),
                 'a short digest': dict(stored['exact_sources'], sha256=stored['exact_sources']['sha256'][:63]),
                 'a digest that is not text': dict(stored['exact_sources'], sha256=None),
                 'the digest of no copies with two copies': dict(stored['exact_sources'],
                                                                 sha256=hashlib.sha256(b'').hexdigest()),
                 'a digest of copies with none counted': dict(stored['exact_sources'], files=0, other_files=3),
                 **{'no ' + key: {k: v for k, v in stored['exact_sources'].items() if k != key}
                    for key in stored['exact_sources']},
                 'a file too few': dict(stored['exact_sources'], files=1),
                 'a file too many': dict(stored['exact_sources'], other_files=2),
                 'a negative count': dict(stored['exact_sources'], files=4, other_files=-1),
                 'a count that is not a whole number': dict(stored['exact_sources'], files=2.0),
                 'a count that is a truth value': dict(stored['exact_sources'], files=True, other_files=2)}
        for name, summary in cases.items():
            with self.subTest(name), self.assertRaisesRegex(
                    gate.OwnerLeanChanged, 'does not record a comparison of the changed files under src/ with '
                                           'the input list under the current rule'):
                gate.owner_lean_recheck(gh, gh.pr, dict(stored, exact_sources=summary))
        # Nothing is hashed again to make up for a missing summary.
        self.assertEqual(gh.git_blob_reads, [])
        self.assertEqual(sorted(stored['exact_sources']), ['files', 'folders', 'list', 'list_sha256', 'other_files',
                                                           'root', 'rule', 'sha256'])
        # A pull request whose files under src/ are all "other" keeps the digest of no lines.
        gh = importing(entries=[src_blob(SRC_A, mode='100755'), src_blob(SRC_B, mode='100755'),
                                src_blob('src/README.md', README)])
        none = accepted(gh)['owner_lean_provenance']
        self.assertEqual((none['exact_sources']['files'], none['exact_sources']['other_files'],
                          none['exact_sources']['sha256']), (0, 3, hashlib.sha256(b'').hexdigest()))
        gate.owner_lean_recheck(gh, gh.pr, none)
        # A summary on a pull request that changes nothing there is not this pull request's.
        gh = gh_with_record()
        saved = accepted(gh)['owner_lean_provenance']
        self.assertIsNone(saved['exact_sources'])
        gate.owner_lean_recheck(gh, gh.pr, saved)
        with self.assertRaisesRegex(gate.OwnerLeanChanged, 'records a comparison of files under src/ that this '
                                                           'pull request does not change'):
            gate.owner_lean_recheck(gh, gh.pr, dict(saved, exact_sources=stored['exact_sources']))

    def test_a_saved_decision_without_the_summary_is_not_reused_on_an_automatic_event(self):
        gh = importing()
        saved = accepted(gh)

        def saved_review(value):
            app = FakeApp()
            app.checks[5] = {'id': 5, 'name': 'Protocol B / test review', 'head_sha': HEAD, 'status': 'completed',
                             'conclusion': 'success', 'app': {'id': APP_ID}, 'output': {'text': json.dumps(value)}}
            return app

        provider = Mock(side_effect=AssertionError('A saved decision calls no model'))
        # With the summary the decision stays in force, and nothing is hashed again.
        gh.git_blob_reads.clear()
        _, app, errors, state = run_pipeline(gh, saved_review(saved), provider=provider)
        self.assertEqual((errors, state, app.created, gh.git_blob_reads), ([], None, [], []))
        for name, summary in (('none', None), ('another rule', dict(saved['owner_lean_provenance']['exact_sources'],
                                                                    rule='new-exact-copy/v0'))):
            stale = json.loads(json.dumps(saved))
            stale['owner_lean_provenance']['exact_sources'] = summary
            with self.subTest(name):
                _, app, errors, state = run_pipeline(gh, saved_review(stale), provider=provider)
                provider.assert_not_called()
                self.assertEqual((len(app.created), app.final['conclusion']), (1, 'failure'))
                self.assertIn('does not record a comparison of the changed files under src/', state['summary'])
                self.assertEqual((gh.git_blob_reads, gh.merge_requests), ([], []))

    def test_a_pull_request_of_copies_alone_still_needs_a_source_read(self):
        # The five later import batches change nothing but copies, and no patch is sent.
        gh = OwnerGH(files=[changed(SRC_A, status='added'), changed(SRC_B, status='added')])
        gh.trees = {HEAD: (TREE_HEAD, tree() + [src_blob(SRC_A), src_blob(SRC_B)]), BASE: (TREE_BASE, tree())}
        gh.git_blobs = {git_id(data): data for data in SRC_BYTES.values()}
        gh.comments = [posted()]
        statement = next(iter(TARGET_BLOBS))
        turns = {}

        def model(family, instructions, conversation, **kwargs):
            def call(name, args, ident):
                return ({'type': 'function_call', 'name': name, 'arguments': json.dumps(args), 'call_id': ident}
                        if family == 'astra' else {'type': 'tool_use', 'name': name, 'input': args, 'id': ident})

            seen = turns.setdefault(family, [])
            seen.append(copy.deepcopy(conversation))
            if len(seen) == 2:
                output = [call('read_history', {}, 'h'),
                          call('read_file', {'path': statement, 'revision': 'head', 'start': 1, 'count': 50}, 'r')]
            else:
                output = [call('finish_review', report(), 'f%d' % len(seen))]
            return output, gate.MODELS[family], {}, 'm', 'completed' if family == 'astra' else 'tool_use'

        reviews = []

        def provider(reviewer):
            self.assertIn('Items (1) and (3) still apply: read the registered statement files',
                          reviewer.instructions)
            result = REAL_RUN(reviewer)
            reviews.append(reviewer)
            return result

        with patch.object(gate, 'model_turn', model):
            _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual((errors, len(reviews), app.final['conclusion']), ([], 2, 'success'))
        for reviewer in reviews:
            # No patch was displayed, so the first final report had nothing behind it.
            self.assertEqual([('patch' in item, item['patch_omitted'][:9]) for item in reviewer.input['files']],
                             [(False, 'Not sent.')] * 2)
            seen = turns[reviewer.family]
            self.assertEqual(len(seen), 3)
            self.assertIn('Final review requires prior source/history reads', json.dumps(seen[1]))
            self.assertEqual([read['path'] for read in reviewer.reads], [statement])
            self.assertTrue(reviewer.history_read)
        self.assertEqual(state['owner_lean_evidence']['exact_sources']['other_files'], 0)

    def test_files_that_cannot_be_sorted_stop_the_review_before_any_model(self):
        gh = importing(extra_files=[changed('src/Ghost.lean', status='added')])
        provider = Mock(side_effect=AssertionError('No review'))
        with patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
            _, app, _, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertEqual(app.final['conclusion'], 'action_required')
        self.assertIn('could not compare the changed files under src/ with the input list', state['summary'])
        self.assertIn('No model was called', state['summary'])
        self.assertIn('are not the difference between the base and this head', state['summary'])
        self.assertEqual((gh.git_blob_reads, gh.merge_requests), ([], []))

    def test_a_read_that_github_refuses_during_the_sorting_ends_the_run_before_any_model(self):
        gh = importing()
        original = gh.call

        def call(path, method='GET', data=None):
            if path.startswith('/git/blobs/'):
                raise gate.RequestError({'status': 502, 'path': path})
            return original(path, method, data)

        gh.call = call
        provider = Mock(side_effect=AssertionError('No review'))
        with patch.object(gate, 'model_turn', side_effect=AssertionError('No provider')):
            _, app, errors, state = run_pipeline(gh, provider=provider)
        provider.assert_not_called()
        self.assertTrue(errors)
        self.assertNotEqual((app.final or {}).get('conclusion'), 'success')
        self.assertEqual(gh.merge_requests, [])

    def test_removals_and_moves_out_need_a_record_and_sort_nothing(self):
        for name, files in (('removed', [changed(SRC_A, status='removed')]),
                            ('moved out', [changed('docs/Moved.lean', status='renamed', previous_filename=SRC_A)])):
            # Without a record no model runs.
            gh = OwnerGH(files=files)
            gh.trees[BASE] = (TREE_BASE, tree() + [src_blob(SRC_A)])
            provider = Mock(side_effect=AssertionError('No review before evidence'))
            with self.subTest(name, record=False):
                _, app, _, state = run_pipeline(gh, provider=provider)
                provider.assert_not_called()
                self.assertIn('awaits owner-attested build evidence', state['summary'])
            # With one, nothing is sorted and the saved decision says so.
            gh = OwnerGH(files=files)
            gh.trees[BASE] = (TREE_BASE, tree() + [src_blob(SRC_A)])
            gh.comments = [posted()]
            with self.subTest(name, record=True):
                _, app, errors, state = run_pipeline(gh, provider=reading)
                self.assertEqual((errors, app.final['conclusion']), ([], 'success'))
                stored = json.loads(app.final['output']['text'])['owner_lean_provenance']
                self.assertIsNone(stored['exact_sources'])
                self.assertEqual((gh.git_blob_reads, state['owner_lean_evidence']['exact_sources']), ([], None))
                self.assertNotIn('byte-identical to entries', app.final['output']['summary'])
                gate.owner_lean_recheck(gh, gh.pr, stored)

    def test_an_unattended_outside_request_is_refused(self):
        for item in (outside_file(SRC_A), outside_file('src/README.md')):
            result = gate.outside_screen(outside_pr(), [item], True, [], NOW)
            self.assertEqual((result['allowed'], result['reason']), (False, 'lean_owner_evidence'))
            self.assertIn('A change under qualitative/ or src/ needs', result['detail'])

    def test_an_override_sorts_the_files_and_says_so(self):
        gh = importing()
        gh.admins.add('collaborator')
        app = FakeApp()
        pair = {'astra': envelope(), 'fable': envelope('fable', complete=False, review=report(
            scope_complete=False, not_reviewed=['Interrupted before inspection']))}
        app.prior(pair)
        item = gate.review_scope_item(pair['fable'])['id']
        order = comment('/protocol-b override ' + HEAD + ' ' + item + ' accept incomplete scope', 'collaborator')
        gh.comments = [report_comment(v) for v in pair.values()] + [posted(), order]
        provider = Mock(side_effect=AssertionError('No model during override'))
        _, app, errors, state = run_pipeline(gh, app, provider=provider, event={
            'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}})
        provider.assert_not_called()
        self.assertEqual((errors, app.final['conclusion']), ([], 'success'))
        said = [p['body'] for p in gh.posts if p['body'].startswith('Accepted by collaborator override')]
        self.assertIn('byte-identical to entries of that input list: 2', said[0])

    def test_a_pull_request_under_the_package_root_alone_says_nothing_of_it(self):
        gh = gh_with_record()
        seen = []

        def provider(reviewer):
            seen.append(reviewer.input['lean_owner_evidence'])
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual(errors, [])
        self.assertIsNone(seen[0]['exact_sources'])
        self.assertIsNone(state['owner_lean_evidence']['exact_sources'])
        self.assertEqual(gh.git_blob_reads, [])
        self.assertNotIn('byte-identical to entries', app.final['output']['summary'])
        self.assertIsNone(json.loads(app.final['output']['text'])['owner_lean_provenance']['exact_sources'])

    def test_a_pull_request_under_both_roots_gets_both_reductions(self):
        # The list, the recipe and the pins are never in the reduced scope.
        gh = importing(extra_files=[changed('qualitative/proof/HeightBound.lean'), changed('qualitative/README.md'),
                                    changed('qualitative/audit/inputs.sha256'), changed('qualitative/prepare.py'),
                                    changed('qualitative/openai-math.rev'), changed('qualitative/lean-toolchain')])
        seen = []

        def provider(reviewer):
            seen.append(reviewer.input['lean_owner_evidence']['reduced_scope'])
            reviewer.history_read = True
            return report()

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual((errors, seen[0]), ([], ['qualitative/proof/HeightBound.lean', SRC_A, SRC_B]))


def accepted(gh, lane=True, **extra):
    """The saved decision of a review that accepted this head, on the record now posted if it is in the lane."""
    reports = {family: envelope(family) for family in gate.MODELS}
    digest = gate.passage_digest(sorted(gate.history_coverage(gate.history(gh, gh.pr)[0])))
    for item in reports.values():
        item['history_digest'] = digest
    saved = {'schema': 'protocol-b-decisions/v1', 'number': 1, 'head': HEAD, 'policy_ref': BASE, 'reports': reports,
             'review_round': {'number': 1, 'started': True, 'run': '1', 'attempt': '1', 'trigger': 'command'}}
    if lane:
        evidence = gate.owner_lean_evidence(gh, gh.pr, gh.comments)
        # As main does once the other required checks have passed.
        evidence['exact_sources'] = gate.owner_lean_exact_sources(
            gh, HEAD, BASE, gh.files, evidence['pins']['input_list_sha256'])
        saved['owner_lean_provenance'] = gate.owner_lean_provenance({'owner_lean_evidence': evidence})
    return {**saved, **extra}


def gh_with_record():
    gh = OwnerGH()
    gh.comments = [posted()]
    return gh


def reading(reviewer):
    reviewer.history_read = True
    return report()


# Each of these leaves the discussion text as it was, so only a fresh reading of the record sees it.
def edit_in_place(gh):
    gh.comments[0]['_lastEditedAt'] = 'now'


def lose_the_role(gh):
    gh.admins.clear()


def move_the_default_branch(gh):
    gh.main_sha = 'c' * 40


def change_a_registered_statement(gh):
    path = next(iter(TARGET_BLOBS))
    gh.blobs[path] = gh.blobs[path] + b'-- edited\n'


LATER = {'the newest admin record was edited': edit_in_place,
         'No repository admin has posted': lose_the_role,
         'current default-branch tip': move_the_default_branch,
         'is not the registered statement file': change_a_registered_statement}


class Withdrawals:
    """What the App writes when a reading fails where a merge was asked for."""

    def __init__(self):
        self.writes = []

    def call(self, path, method='GET', data=None):
        if method != 'PATCH' or not path.startswith('/check-runs/'):
            raise AssertionError(('App-token unexpected operation', path, method))
        self.writes.append((int(path.rsplit('/', 1)[1]), copy.deepcopy(data)))
        return {}


class Freshness(unittest.TestCase):
    """An acceptance is decided, published, reused and merged on only while its record still holds."""

    def test_a_saved_identity_equals_a_fresh_reading_of_the_same_record(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        saved = json.loads(json.dumps(accepted(gh)))['owner_lean_provenance']
        self.assertEqual(gate.owner_lean_recheck(gh, gh.pr, saved)['comment'], 31)
        self.assertEqual(set(saved), set(gate.OWNER_LEAN_IDENTITY) | {'comment_url', 'exact_sources', 'limits'})
        # A newer valid record is another record, even when it reports the same build.
        gh.comments.append(posted(record(note='posted again'), ident=32))
        with self.assertRaisesRegex(ValueError, 'no longer holds. The newest admin record is another one'):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        gh.comments[-1] = posted(record(status='failed'), ident=32)
        with self.assertRaisesRegex(ValueError, 'no longer holds. Lean evidence refused: status is not passed'):
            gate.owner_lean_recheck(gh, gh.pr, saved)

    def test_a_decision_and_its_pull_request_must_agree_on_the_lane(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        saved = accepted(gh)['owner_lean_provenance']
        with self.assertRaisesRegex(ValueError, 'records no Lean evidence for a change under qualitative/'):
            gate.owner_lean_recheck(gh, gh.pr, None)
        gh.pr['changed_files'] = 2
        with self.assertRaisesRegex(gate.OwnerLeanChanged, 'GitHub omitted changed files'):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        gh.pr['changed_files'] = 1
        with patch.object(gh, 'pages', side_effect=ValueError('Pagination limit reached; no partial review is allowed')), \
                self.assertRaisesRegex(gate.OwnerLeanChanged, 'could not be listed in full.*Pagination limit reached'):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        # A request that GitHub refuses still decides nothing.
        with patch.object(gh, 'pages', side_effect=gate.RequestError({'status': 502, 'path': '/pulls/1/files'})), \
                self.assertRaises(gate.RequestError):
            gate.owner_lean_recheck(gh, gh.pr, saved)
        other = OwnerGH(files=[changed('p.tex')])
        self.assertIsNone(gate.owner_lean_recheck(other, other.pr, None))
        with self.assertRaisesRegex(ValueError, 'changes nothing under qualitative/ or src/'):
            gate.owner_lean_recheck(other, other.pr, saved)
        self.assertEqual(other.tree_reads, [])

    def test_a_change_while_the_reviewers_run_ends_the_acceptance(self):
        for reason, change in LATER.items():
            gh = OwnerGH()
            gh.comments = [posted()]
            calls = []

            def provider(reviewer):
                calls.append(reviewer)
                if len(calls) == 2:
                    change(gh)
                return reading(reviewer)

            with self.subTest(reason=reason):
                _, app, errors, state = run_pipeline(gh, provider=provider, mode='live')
                self.assertEqual(len(calls), 2)
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertIn('The Lean evidence this acceptance used no longer holds', app.final['output']['summary'])
                self.assertIn(reason, app.final['output']['summary'])
                self.assertEqual((gh.merge_requests, gh.graphql), ([], None))

    def test_a_change_between_the_decision_and_publication_ends_the_acceptance(self):
        publish = gate.publish
        for reason, change in LATER.items():
            for override in (False, True):
                gh = OwnerGH().review_check_passed()
                app, event = FakeApp(), None
                gh.comments = [posted()]
                if override:
                    gh.admins.add('collaborator')
                    pair = {'astra': envelope(), 'fable': envelope('fable', complete=False, review=report(
                        scope_complete=False, not_reviewed=['Interrupted before inspection']))}
                    app.prior(pair)
                    order = comment('/protocol-b override ' + HEAD + ' ' + gate.review_scope_item(pair['fable'])['id']
                                    + ' accept incomplete scope', 'collaborator')
                    gh.comments = [report_comment(v) for v in pair.values()] + [posted(), order]
                    event = {'issue': {'number': 1}, 'comment': order, 'sender': {'login': 'collaborator'}}
                    if change is edit_in_place:
                        change = lambda g: g.comments[2].update(_lastEditedAt='now')
                    if change is lose_the_role:
                        # The override's own author keeps the role. Only the record's author loses it.
                        change = lambda g: g.admins.discard('owner')

                def later():
                    change(gh)
                    return publish()

                with self.subTest(reason=reason, override=override), patch.object(gate, 'publish', side_effect=later):
                    # The saved reports of the override fixture carry the test check's name.
                    _, app, errors, state = run_pipeline(gh, app, provider=reading, event=event,
                                                         mode='test' if override else 'live')
                    self.assertEqual(state['conclusion'], 'failure')
                    self.assertEqual(app.final['conclusion'], 'failure')
                    summary = app.final['output']['summary']
                    self.assertTrue(summary.startswith('The Lean evidence this acceptance used no longer holds. '), summary[:200])
                    self.assertIn(reason, summary)
                    self.assertIn('; no acceptance.', summary)
                    self.assertIn(reason, state['owner_lean_stale'])
                    self.assertEqual(gh.merge_requests, [])
                    self.assertEqual(gh.dispatches, [])
                    shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
                    self.assertEqual(len(shown), 1)
                    self.assertIn('## Review requirement not met', shown[0])
                    self.assertIn(state['owner_lean_stale'], shown[0])

    def test_a_saved_decision_is_left_in_force_only_while_its_record_holds(self):
        def saved_review(gh):
            app = FakeApp()
            app.checks[5] = {'id': 5, 'name': 'Protocol B / test review', 'head_sha': HEAD, 'status': 'completed',
                             'conclusion': 'success', 'app': {'id': APP_ID},
                             'output': {'text': json.dumps(accepted(gh))}}
            return app

        gh = OwnerGH()
        gh.comments = [posted()]
        provider = Mock(side_effect=AssertionError('A saved decision calls no model'))
        _, app, errors, state = run_pipeline(gh, saved_review(gh), provider=provider)
        self.assertEqual((errors, state, app.created), ([], None, []))
        for reason, change in LATER.items():
            gh = OwnerGH()
            gh.comments = [posted()]
            app = saved_review(gh)
            change(gh)
            with self.subTest(reason=reason):
                _, app, errors, state = run_pipeline(gh, app, provider=provider)
                provider.assert_not_called()
                self.assertEqual(len(app.created), 1)
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertIn('The Lean evidence this acceptance used no longer holds', state['summary'])
                self.assertIn(reason, state['summary'])

    def test_a_later_override_of_an_incomplete_review_is_read_again_too(self):
        """The saved decision is the completed review. The check in force can be a later override."""
        name = 'Protocol B / test review'

        def fixture(conclusion='success', **newer):
            gh = OwnerGH()
            gh.comments = [posted()]
            app = FakeApp()
            later = accepted(gh)
            for item in later['reports'].values():
                item['complete'] = False
            later.update(newer)
            for ident, value, result in ((5, accepted(gh), 'success'), (6, later, conclusion)):
                app.checks[ident] = {'id': ident, 'name': name, 'head_sha': HEAD, 'status': 'completed',
                                     'conclusion': result, 'app': {'id': APP_ID},
                                     'output': {'text': json.dumps(value)}}
            with patch.dict(os.environ, {'APP_ID': str(APP_ID), 'GITHUB_SHA': BASE}):
                spend = gate.review_spend_history(gh, app, gh.pr, name, BASE)
            self.assertEqual((spend['completed_check']['id'], spend['newest_check']['id']), (5, 6))
            return gh, app

        provider = Mock(side_effect=AssertionError('A saved decision calls no model'))
        other = {**accepted(gh_with_record())['owner_lean_provenance'], 'comment': 99, 'record_sha256': 'f' * 64}
        # The override used the record that is still the newest one. Both checks stay.
        gh, app = fixture()
        _, app, errors, state = run_pipeline(gh, app, provider=provider)
        self.assertEqual((errors, state, app.created), ([], None, []))
        # A later check that is not a success is not in force, whatever it records.
        gh, app = fixture(conclusion='failure', owner_lean_provenance=other)
        _, app, errors, state = run_pipeline(gh, app, provider=provider)
        self.assertEqual((errors, state, app.created), ([], None, []))
        # The override used another record, or records none. Its success does not stay.
        for reason, provenance in (('The newest admin record is another one', other),
                                   ('records no Lean evidence', None)):
            gh, app = fixture(owner_lean_provenance=provenance)
            with self.subTest(reason=reason):
                _, app, errors, state = run_pipeline(gh, app, provider=provider)
                provider.assert_not_called()
                self.assertEqual(len(app.created), 1)
                self.assertGreater(app.created[0]['id'], 6)
                self.assertEqual(app.final['conclusion'], 'failure')
                self.assertIn(reason, state['summary'])

    def merge(self, gh):
        import os
        import tempfile
        with tempfile.TemporaryDirectory() as directory, \
                patch.dict(os.environ, {'GITHUB_SHA': BASE, 'APP_ID': str(APP_ID)}), \
                patch.object(gate, 'OUT', Path(directory)), \
                patch.object(gate, 'request') as provider:
            self.app = Withdrawals()
            try:
                gate.outside_merge_command(gh, gh.pr, 'main', 'live', self.app)
            finally:
                provider.assert_not_called()

    def withdrawn(self, gh, reason):
        """The one write: check 900 fails with the reason first and keeps its decisions."""
        self.assertEqual(len(self.app.writes), 1, self.app.writes)
        ident, data = self.app.writes[0]
        self.assertEqual((ident, data['status'], data['conclusion']), (900, 'completed', 'failure'))
        summary = data['output']['summary']
        self.assertTrue(summary.startswith('Withdrawn at a merge. '), summary[:200])
        self.assertRegex(summary, reason)
        self.assertIn('This check no longer accepts the head', summary)
        self.assertEqual(data['output']['text'], gh.check_runs[-1]['output']['text'])
        self.assertEqual((gh.merge_requests, gh.dispatches), ([], []))

    def merge_fixture(self, **extra):
        gh = OwnerGH()
        gh.comments = [posted(), comment('/protocol-b merge ' + HEAD, 'maintainer')]
        gh.check_runs.append({'id': 900, 'name': gate.CHECK, 'head_sha': HEAD, 'status': 'completed',
                              'conclusion': 'success', 'app': {'id': APP_ID},
                              'output': {'text': json.dumps(accepted(gh, **extra))}})
        return gh

    def test_a_merge_command_reads_the_record_again(self):
        gh = self.merge_fixture()
        self.merge(gh)
        self.assertEqual(gh.merge_requests, [{'sha': HEAD, 'merge_method': 'merge'}])
        self.assertEqual(self.app.writes, [])
        for reason, change in LATER.items():
            gh = self.merge_fixture()
            change(gh)
            with self.subTest(reason=reason):
                with self.assertRaisesRegex(ValueError, 'no longer holds. .*' + reason):
                    self.merge(gh)
                # The successful check does not stay in force for a merge by hand.
                self.withdrawn(gh, 'no longer holds. .*' + reason)
        gh = self.merge_fixture(owner_lean_provenance=None)
        with self.assertRaisesRegex(ValueError, 'records no Lean evidence'):
            self.merge(gh)
        self.withdrawn(gh, 'records no Lean evidence')
        # An incomplete list of changed files is an incomplete reading, so the check does not stay either.
        gh = self.merge_fixture()
        gh.pr['changed_files'] = 2
        with self.assertRaisesRegex(ValueError, 'GitHub omitted changed files'):
            self.merge(gh)
        self.withdrawn(gh, 'GitHub omitted changed files')

    def test_only_a_reading_of_the_record_withdraws_a_check_at_a_merge(self):
        # GitHub could not be read. That decides nothing about the record.
        gh = self.merge_fixture()
        original = gh.pages

        def pages(path):
            if path.endswith('/files'):
                raise gate.RequestError({'status': 502, 'path': path})
            return original(path)

        gh.pages = pages
        with self.assertRaises(gate.RequestError):
            self.merge(gh)
        self.assertEqual((self.app.writes, gh.merge_requests), ([], []))
        # Another refusal of the merge command leaves the check as it was.
        gh = self.merge_fixture()
        with patch.object(gate, 'combined_decision', return_value=(False, 'open')), \
                self.assertRaisesRegex(ValueError, 'Review history has changed or is unresolved; no merge'):
            self.merge(gh)
        self.assertEqual((self.app.writes, gh.merge_requests), ([], []))

    def test_the_last_reading_is_at_merge_readiness(self):
        for reason, change in LATER.items():
            gh = self.merge_fixture()
            original, reads = gh.call, []

            def call(path, method='GET', data=None, gh=gh, change=change, original=original, reads=reads):
                if path == '/pulls/1':
                    reads.append(path)
                    if len(reads) == 1:
                        # The command passed its own reading. This is the read inside merge readiness.
                        change(gh)
                return original(path, method, data)

            gh.call = call
            with self.subTest(reason=reason):
                with self.assertRaisesRegex(RuntimeError, 'no longer holds. .*; no merge'):
                    self.merge(gh)
                self.withdrawn(gh, 'no longer holds. .*' + reason + '.*; no merge')

    def test_a_check_just_published_is_withdrawn_if_the_last_reading_fails(self):
        for reason, change in LATER.items():
            gh = OwnerGH().review_check_passed()
            gh.comments = [posted()]
            original, readings = gate.owner_lean_recheck, []

            def recheck(*args, gh=gh, change=change, original=original, readings=readings, **kwargs):
                readings.append(1)
                if len(readings) == 3:
                    # After the decision and the publication. This is the reading at merge readiness.
                    change(gh)
                return original(*args, **kwargs)

            with self.subTest(reason=reason), patch.object(gate, 'owner_lean_recheck', side_effect=recheck):
                _, app, errors, state = run_pipeline(gh, provider=reading, mode='live')
                self.assertEqual(len(readings), 3)
                self.assertEqual(state['conclusion'], 'success')
                self.assertEqual(len(errors), 1)
                self.assertRegex(errors[0], 'no longer holds. .*' + reason + '.*; no merge')
                self.assertEqual(app.final['conclusion'], 'failure')
                summary = app.final['output']['summary']
                self.assertTrue(summary.startswith('Withdrawn at a merge. '), summary[:200])
                self.assertRegex(summary, 'no longer holds. .*' + reason)
                self.assertIn(state['summary'], summary)
                self.assertEqual(json.loads(app.final['output']['text'])['owner_lean_provenance']['comment'], 31)
                self.assertEqual((gh.merge_requests, gh.dispatches), ([], []))

    def test_an_acceptance_is_never_left_to_a_deferred_merge(self):
        gh = OwnerGH().review_check_passed()
        gh.comments = [posted()]

        def provider(reviewer):
            # A required check is run again after the review began.
            gh.check_runs[0].update(status='in_progress', conclusion=None)
            return reading(reviewer)

        _, app, errors, state = run_pipeline(gh, provider=provider, mode='live')
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertEqual(len(errors), 1)
        self.assertIn('is not left to deferred auto-merge', errors[0])
        self.assertEqual(gh.merge_requests, [])
        self.assertIsNone(gh.graphql)
        gh = self.merge_fixture()
        gh.check_runs[0].update(status='in_progress', conclusion=None)
        with self.assertRaisesRegex(RuntimeError, 'is not left to deferred auto-merge'):
            self.merge(gh)
        # The record still holds, so the check stays for the same command posted again.
        self.assertEqual((gh.merge_requests, self.app.writes), ([], []))

    def test_an_accepted_head_merges_at_once(self):
        gh = OwnerGH().review_check_passed()
        gh.comments = [posted()]
        _, app, errors, state = run_pipeline(gh, provider=reading, mode='live')
        self.assertEqual(errors, [])
        self.assertEqual(app.final['conclusion'], 'success')
        self.assertEqual(gh.merge_requests, [{'sha': HEAD, 'merge_method': 'merge'}])
        self.assertIsNone(gh.graphql)
        # Ten tree reads make one reading of the record: at the start, at the
        # decision, at publication and at merge readiness.
        self.assertEqual(len(gh.tree_reads), 4 * 10)


class Wire:
    """Answers the fixture's data to whole requests, as the real client sends them."""

    def __init__(self, gh):
        self.gh, self.repo, self.headers, self.sent = gh, gh.repo, {}, []

    def call(self, path, method='GET', data=None):
        assert method == 'GET' and data is None, (path, method)
        self.sent.append(path)
        base, _, query = path.partition('?')
        if base.startswith('/contents/'):
            raw = self.gh.blob(base[len('/contents/'):], query[len('ref='):])
            return {'type': 'file', 'size': len(raw), 'encoding': 'base64', 'sha': 'b' * 40,
                    'content': base64.b64encode(raw).decode()}
        if query.startswith('per_page=100&page=') and '/check-runs' not in base:
            page = int(query.rsplit('=', 1)[1])
            return self.gh.pages(base)[(page - 1) * 100:page * 100]
        return self.gh.call(path)

    def api(self, path, method='GET', data=None):
        if path == '/graphql':
            self.sent.append(path)
            return self.gh.api(path, method, data)
        prefix = '/repos/' + self.repo
        assert path.startswith(prefix), path
        return self.call(path[len(prefix):], method, data)


class OutsideRetention(unittest.TestCase):
    """An automatic event on an outside contributor's pull request ends before main runs.

    The completed review it keeps is therefore read against its record in the
    admission step itself. The first tests enter at admit_outside, as the job does.
    """

    @staticmethod
    def reviewed(files=None):
        gh = OwnerGH(files)
        gh.outside = {'author'}
        lane = gate.owner_lean_touched(gh.files)
        gh.comments = [posted()] if lane else []
        gh.check_runs.append({'id': 900, 'name': gate.CHECK, 'head_sha': HEAD, 'status': 'completed',
                              'conclusion': 'success', 'app': {'id': APP_ID},
                              'output': {'text': json.dumps(accepted(gh, lane=lane))}})
        return gh

    def event(self, gh):
        with tempfile.TemporaryDirectory() as directory, ExitStack() as stack:
            stack.enter_context(patch.dict(os.environ, {**outside_runtime.runtime_env(directory), 'ROUTED_PR': '1'}))
            stack.enter_context(patch.object(gate, 'OUT', Path(directory)))
            stack.enter_context(patch.object(gate, 'start_clients', return_value=(gh, Mock(repo=gh.repo))))
            # The fixture client answers no paged request, so the real reader has its own tests below.
            stack.enter_context(patch.object(gate, 'OutsideReadBudget', side_effect=lambda client, budget: client))
            stack.enter_context(patch.object(gate, 'outside_context', return_value='main'))
            spending = [stack.enter_context(patch.object(gate, name, side_effect=AssertionError(name)))
                        for name in ('outside_reservations', 'outside_reserve', 'outside_model_once', 'request')]
            write = stack.enter_context(patch.object(gate, 'outside_api_once',
                                                     return_value={'id': 200, 'app': {'id': APP_ID}}))
            gate.admit_outside()
            for callback in spending:
                callback.assert_not_called()
            return json.loads((Path(directory) / 'outside-admission.json').read_text()), write.call_args_list

    def test_an_unchanged_record_keeps_the_completed_review(self):
        gh = self.reviewed()
        outcome, writes = self.event(gh)
        self.assertEqual((outcome['stage'], outcome['existing_check'], outcome['full_review']),
                         ('completed_review_retained', 900, False))
        self.assertEqual(writes, [])
        self.assertTrue(gh.tree_reads)

    def test_a_record_that_no_longer_holds_replaces_the_acceptance_with_a_block(self):
        for reason, change in LATER.items():
            gh = self.reviewed()
            change(gh)
            with self.subTest(reason=reason):
                outcome, writes = self.event(gh)
                self.assertEqual((outcome['stage'], outcome['full_review']), ('needs_maintainer', False))
                self.assertIn('The Lean evidence this acceptance used no longer holds', outcome['error'])
                self.assertIn(reason, outcome['error'])
                # A new check of the review's own name is written first, so the old acceptance is not the newest.
                _, path, method, created = writes[0].args
                self.assertEqual((path, method), ('/check-runs', 'POST'))
                self.assertEqual((created['name'], created['head_sha'], created['conclusion']),
                                 (gate.CHECK, HEAD, 'action_required'))
                _, path, method, final = writes[-1].args
                self.assertEqual((path, method), ('/check-runs/200', 'PATCH'))
                self.assertIn('Unattended review not admitted', final['output']['summary'])
                self.assertIn(reason, json.loads(final['output']['text'])['error'])

    def test_a_newer_admin_record_ends_the_acceptance_too(self):
        gh = self.reviewed()
        gh.comments.append(posted(record(note='posted again'), ident=32))
        outcome, writes = self.event(gh)
        self.assertEqual(outcome['stage'], 'needs_maintainer')
        self.assertIn('The newest admin record is another one', outcome['error'])
        self.assertEqual(writes[0].args[3]['conclusion'], 'action_required')

    def test_a_completed_review_must_agree_with_its_pull_request_on_the_lane(self):
        gh = self.reviewed()
        saved = json.loads(gh.check_runs[-1]['output']['text'])
        del saved['owner_lean_provenance']
        gh.check_runs[-1]['output']['text'] = json.dumps(saved)
        outcome, _ = self.event(gh)
        self.assertEqual(outcome['stage'], 'needs_maintainer')
        self.assertIn('records no Lean evidence for a change under qualitative/', outcome['error'])
        # Control: a change outside the root has no record, and none is looked for.
        other = self.reviewed([changed('p.tex')])
        outcome, writes = self.event(other)
        self.assertEqual((outcome['stage'], writes, other.tree_reads), ('completed_review_retained', [], []))

    def test_the_bounded_reader_sends_one_fixed_query_and_only_for_a_record(self):
        lookup = {'query': gate.COMMENT_EDIT_QUERY, 'variables': {'id': 'IC_1'}}
        client, budget = Mock(repo='x/y', headers={}), [3]
        plain = gate.OutsideReadBudget(client, budget)
        with self.assertRaisesRegex(ValueError, 'cannot write'):
            plain.api('/graphql', 'POST', lookup)
        reader = gate.outside_record_reader(plain)
        self.assertIsInstance(reader, gate.OutsideReadBudget)
        self.assertIs(reader.budget, budget)
        self.assertIs(reader.client, client)
        self.assertEqual(reader.api('/graphql', 'POST', lookup), client.api.return_value)
        client.api.assert_called_once_with('/graphql', 'POST', lookup)
        self.assertEqual(budget, [2])
        refused = {
            'a mutation': {**lookup, 'query': 'mutation($id:ID!){deleteIssueComment(input:{id:$id}){clientMutationId}}'},
            'a longer document': {**lookup, 'query': gate.COMMENT_EDIT_QUERY + ' mutation{x}'},
            'a named operation': {**lookup, 'operationName': 'x'},
            'another variable': {'query': gate.COMMENT_EDIT_QUERY, 'variables': {'id': 'IC_1', 'body': 'x'}},
            'an identifier that is not text': {'query': gate.COMMENT_EDIT_QUERY, 'variables': {'id': ['IC_1']}},
            'no variables': {'query': gate.COMMENT_EDIT_QUERY, 'variables': None},
            'no data': None}
        for name, data in refused.items():
            with self.subTest(name), self.assertRaisesRegex(ValueError, 'cannot write'):
                reader.api('/graphql', 'POST', data)
        for path, method in (('/graphql/x', 'POST'), ('/graphql', 'PATCH'), ('/graphql', 'GET'), ('/repos/x/y', 'POST')):
            with self.subTest(path=path, method=method), self.assertRaisesRegex(ValueError, 'cannot write'):
                reader.api(path, method, lookup)
        with self.assertRaisesRegex(ValueError, 'cannot write'):
            reader.call('/issues/1/comments', 'POST', {'body': 'x'})
        self.assertEqual((budget, client.api.call_count, client.call.call_count), ([2], 1, 0))
        budget[0] = 0
        with self.assertRaisesRegex(ValueError, 'budget exhausted'):
            reader.api('/graphql', 'POST', lookup)
        # A client that is not the bounded reader is used as it is.
        other = object()
        self.assertIs(gate.outside_record_reader(other), other)

    def test_the_edit_lookup_is_exactly_the_request_the_reader_lets_through(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        wire = Wire(gh)
        reader = gate.outside_record_reader(gate.OutsideReadBudget(wire, [5]))
        with patch.object(wire, 'api', wraps=wire.api) as sent:
            self.assertTrue(gate.unedited_override_comment(reader, gh.comments[0]))
        (path, method, data), _ = sent.call_args
        self.assertEqual((path, method, sent.call_count), ('/graphql', 'POST', 1))
        self.assertTrue(gate.comment_edit_lookup(data))

    def test_neither_bounded_reader_can_dispatch_a_workflow(self):
        client, budget = Mock(), [5]
        plain = gate.OutsideReadBudget(client, budget)
        for reader in (plain, gate.outside_record_reader(plain)):
            with self.assertRaisesRegex(ValueError, 'Outside bounded reader cannot write'):
                reader.dispatch_workflow('protocol-b.yml', 'main', {'pull_request': '1'})
        self.assertEqual((client.mock_calls, budget), ([], [5]))

    def test_the_real_bounded_reader_reads_a_record_again_within_its_budget(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        saved = accepted(gh)['owner_lean_provenance']
        budget, wire = [240], Wire(gh)
        plain = gate.OutsideReadBudget(wire, budget)
        fresh = gate.owner_lean_recheck(gate.outside_record_reader(plain), gh.pr, saved)
        self.assertEqual(fresh['comment'], 31)
        used = 240 - budget[0]
        self.assertEqual(used, len(wire.sent))
        self.assertIn('/graphql', wire.sent)
        # The whole reading fits several times into what an admission may read.
        self.assertLess(used, 60)
        # Without the one query the record cannot be confirmed, so nothing is kept.
        with self.assertRaisesRegex(ValueError, 'no longer holds. Outside bounded reader cannot write'):
            gate.owner_lean_recheck(plain, gh.pr, saved)
        # An edit is seen through the real reader as well.
        edit_in_place(gh)
        with self.assertRaisesRegex(ValueError, 'no longer holds. Lean evidence refused: the newest admin record was edited'):
            gate.owner_lean_recheck(gate.outside_record_reader(gate.OutsideReadBudget(Wire(gh), [240])), gh.pr, saved)


class Disclosure(unittest.TestCase):
    """Every place that shows a decision made on a record says what the record is."""

    def test_the_round_summary_the_check_and_the_saved_decision_all_say_it(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        _, app, errors, state = run_pipeline(gh, provider=reading)
        self.assertEqual((errors, app.final['conclusion']), ([], 'success'))
        said = gate.owner_lean_disclosure(state['owner_lean_evidence'])
        self.assertIn(said, app.final['output']['summary'])
        shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
        self.assertEqual(len(shown), 1)
        self.assertIn('## Review requirement met', shown[0])
        self.assertIn('### Lean evidence\n\n' + said, shown[0])
        stored = json.loads(app.final['output']['text'])['owner_lean_provenance']
        self.assertEqual(stored['limits'], list(gate.OWNER_LEAN_LIMITS))
        self.assertEqual(gate.owner_lean_disclosure(stored), said)

    def test_a_rejected_round_names_the_record_too(self):
        gh = OwnerGH()
        gh.comments = [posted()]

        def provider(reviewer):
            reviewer.history_read = True
            return report(decision='changes_requested', findings=[
                {'id': 'F1', 'location': 'qualitative/prepare.py:1', 'objection': 'The pin moved without a reason.'}])

        _, app, errors, state = run_pipeline(gh, provider=provider)
        self.assertEqual(app.final['conclusion'], 'failure')
        shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
        self.assertIn('### Lean evidence', shown[0])
        self.assertIn('an owner-attested local build, not a hosted CI run', app.final['output']['summary'])

    def test_what_is_said_claims_no_more_than_the_record(self):
        gh = OwnerGH()
        gh.comments = [posted()]
        said = gate.owner_lean_disclosure(gate.owner_lean_evidence(gh, gh.pr, gh.comments))
        for phrase in ('not a hosted CI run', 'According to the record', 'each registered theorem and the declarations it depends on',
                       'Other declarations in the built modules were only compiled',
                       "no evidence for the root project's own targets", 'more than the files its build compiles',
                       "What each reviewer read is in that reviewer's report", 'cannot check that the run happened or was isolated',
                       'accepted as pinned and unreviewed'):
            self.assertIn(phrase, said)
        for phrase in ('Proof modules were kernel-checked', 'not read by the reviewers', 'verified'):
            self.assertNotIn(phrase, said)

    def test_other_pull_requests_show_nothing_of_it(self):
        gh = OwnerGH(files=[changed('p.tex')])
        _, app, errors, state = run_pipeline(gh, provider=reading)
        self.assertEqual(errors, [])
        shown = [p['body'] for p in gh.posts if p['body'].startswith(gate.SUMMARY_MARKER)]
        self.assertNotIn('Lean evidence', shown[0])
        self.assertNotIn('Lean evidence', app.final['output']['summary'])


if __name__ == '__main__':
    unittest.main()
