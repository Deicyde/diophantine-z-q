#!/usr/bin/env python3
"""Validate the bounded headline's declaration graph and summarize module usage.

Run after Extract.lean. Read either the raw tables or the distributed gzip pair.
These checks cover graph structure and proof landmarks. To verify all edges against
the actual proof terms, regenerate the tables with Lean and compare the results.
"""
import collections
import gzip
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
D = Path(os.environ.get('CLOSURE_DIR', ROOT / '.lake/recheck/closure'))
DEFINITIONS = 'SolutionDefinitions.challenge'
COMPARATOR = {DEFINITIONS, 'SolutionDefinitions.Mazur', 'SolutionDefinitions.Hilbert10Q', 'solution'}
# The three challenge files, each with a theorem whose proof is left open, and the solutions the checker must
# reject. verify.sh compiles them apart from the project: none may be a module of the solution.
APART = {'challenge.lean', 'Mazur.lean', 'Hilbert10Q.lean', 'ExpectedFailures/WeakenedStatement.lean',
         'ExpectedFailures/AlteredSemantics.lean'}
THEOREM = 'ZInQ.DegreeBound.headline_bounded'
TARGET = 'ZInQ.Bounds.target'
KINDS = {'axiom', 'theorem', 'def', 'opaque', 'inductive', 'constructor', 'recursor', 'quotient'}
AXIOMS = {'propext', 'Classical.choice', 'Quot.sound'}
# These declarations connect the public statement to the independent estimates.
STEPS = {
    'solution': {'headline_bounded', 'headline_at'},
    'ConstantsBound': {'threshold_large', 'cutoff_eq', 'primes_le'},
    'HeightBound': {'uniform_of_abc'},
    'TemplateBound': {'base_large', 'degree_cap', 'test_maj', 'scale_maj', 'close_bound'},
    'SizeAssembly': {'bounded_of_uniformHeight'},
}
REQUIRED = {'ZInQ.DegreeBound.' + n: (m, 'theorem') for m, steps in STEPS.items() for n in steps}
LIMITS = {'ZInQ.BoundedHeadline', 'ZInQ.Bounds.maxVariables', 'ZInQ.Bounds.maxDegree',
          'ZInQ.Bounds.maxAbsCoefficient'}
REQUIRED.update({n: (DEFINITIONS, 'def') for n in LIMITS | {TARGET}})
EXPECTED = {
    'ZInQ.Bridge.rootNumberNegOneCurves', 'ZInQ.Bridge.vanishingAtOneCurves_of_rootNumber',
    'ZInQ.Bridge.RootNumber.rank_curve_959', 'ZInQ.Bridge.RootNumber.rank_curve_1139',
    'ZInQ.Bridge.RootNumber.exists_twist_completion', 'ZInQ.Bridge.RootNumber.sign_eq_of_eulerFactors_eq',
    'ZInQ.Bridge.poleCompleteness_of_vanishing', 'OAI.NumberTheory.ABC.Effective.explicit_abc_bound',
    'OAI.NumberTheory.BSD.RADCOM.main', 'OAI.NumberTheory.BSD.RADCOM.independent',
    'OAI.NumberTheory.RankCircuits.LT.modularity', 'OAI.NumberTheory.RankCircuits.XL.Modularity.completion',
    'OAI.NumberTheory.EllipticRank.upper', 'ZInQ.Manuscript.PoleS12.dimThreeCount', 'ZInQ.greenTaoDense',
}
FORBIDDEN = {
    'sorryAx', 'ZInQ.Bridge.headline', 'ZInQ.Bridge.headline_of_casselsIV',
    'ZInQ.Bridge.headline_of_casselsTateSquare', 'ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves',
    'ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic', 'ZInQ.Bridge.finite_sha',
    'ZInQ.Bridge.restrictedConverseGenuine', 'OAI.NumberTheory.ShaFiniteness.main',
}


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def rows(stem, header, compressed):
    path = D / (stem + ('.tsv.gz' if compressed else '.tsv'))
    opener = gzip.open if compressed else open
    with opener(path, 'rt', encoding='utf-8') as f:
        check(f.readline().rstrip('\n') == header, f'Unexpected header in {path}')
        width = len(header.split('\t'))
        for i, line in enumerate(f):
            fields = line.rstrip('\n').split('\t')
            check(len(fields) == width and fields[0] == str(i), f'Invalid {stem} row at ID {i}')
            yield i, fields[1:]


def project_modules():
    src = ROOT / 'src'
    cmp = ROOT / 'comparator'
    files = {'.'.join(p.relative_to(src).with_suffix('').parts) for p in src.rglob('*.lean')}
    check({p.relative_to(cmp).as_posix() for p in cmp.rglob('*.lean')} ==
          {m.replace('.', '/') + '.lean' for m in COMPARATOR} | APART,
          'Expected the three challenges, their definitions in SolutionDefinitions/, solution.lean and '
          'ExpectedFailures/ in comparator/')
    check(not files.intersection(COMPARATOR), 'Ambiguous comparator module in src/')
    local = files | COMPARATOR
    check(set(STEPS) | {'ZInQBridge.RootNumber.Sign', 'Corollaries.Hilbert10Z',
                        'ZInQKernel.Contrib.Hilbert10.Endpoints'} <= local, 'Missing project source modules')
    return local


def main():
    raw = [(D / (s + '.tsv')).is_file() for s in ('declarations', 'dependencies')]
    check(raw[0] == raw[1], 'Incomplete pair of raw graph tables')
    compressed = not raw[0]
    modules, kinds = collections.Counter(), collections.Counter()
    names, axioms, ids = set(), set(), {}
    for i, (name, module, kind) in rows('declarations', 'id\tdeclaration\tmodule\tkind', compressed):
        check(name and module and name not in names and kind in KINDS, f'Invalid declaration {i} {name}')
        if i == 0:
            check(name == THEOREM, f'Wrong graph root: {name}')
        if name in REQUIRED:
            check((module, kind) == REQUIRED[name], f'Unexpected module or kind for {name}')
            ids[name] = i
        if kind == 'axiom':
            axioms.add(name)
        names.add(name)
        modules[module] += 1
        kinds[kind] += 1
    count = len(names)
    check(axioms == AXIOMS, f'Unexpected axioms {axioms}')
    missing = (EXPECTED | set(REQUIRED)) - names
    check(not missing, f'Missing proof steps {sorted(missing)}')
    bad = FORBIDDEN & names
    check(not bad, f'Unexpected dependencies {sorted(bad)}')
    del names

    # Breadth-first numbering discovers each successive ID exactly once. This
    # checks reachability and ordering while permitting cycles and self-edges.
    required_edges = {0: {ids[TARGET]}, ids[TARGET]: {ids[n] for n in LIMITS}}
    next_id = 1
    edges = nrows = 0
    for i, (refs,) in rows('dependencies', 'id\tdirect_dependency_ids', compressed):
        check(i < next_id, f'Unreachable or extra ID {i}')
        children = set()
        for token in refs.split():
            check(token.isascii() and token.isdecimal() and len(token) <= len(str(count)),
                  f'Invalid dependency ID at {i}')
            child = int(token)
            check(child < count and child <= next_id and str(child) == token,
                  f'Unknown or out-of-order dependency {child} at {i}')
            check(child not in children, f'Duplicate dependency {child} at {i}')
            children.add(child)
            if child == next_id:
                next_id += 1
        if i in required_edges:
            check(required_edges[i] <= children, f'Missing direct challenge reference at {i}')
        edges += len(children)
        nrows += 1
    check(nrows == next_id == count, 'Incomplete graph')

    imports = (D / 'imports.txt').read_text(encoding='utf-8').splitlines()
    imported = set(imports)
    check(len(imported) == len(imports) and all(imports), 'Empty or duplicate module in imports.txt')
    check(set(modules) <= imported, f'Unimported modules: {sorted(set(modules) - imported)}')
    local = project_modules()
    roots = {m.split('.')[0] for m in local}
    seen = {m for m in imported if m.split('.')[0] in roots}
    check(local == seen, f'Project/import mismatch: {sorted(local ^ seen)}')
    check(not {'challenge', 'Mazur', 'Hilbert10Q', 'Challenge', 'Requested', 'RequestedBound',
               'comparator.Challenge', 'BoundedProof', 'Hilbert10.Challenge', 'Hilbert10.Solution', 'Admitted',
               'WeakenedStatement', 'AlteredSemantics', 'ExpectedFailures.WeakenedStatement',
               'ExpectedFailures.AlteredSemantics'} & imported,
          'Unexpected challenge, legacy or comparison-only module in the solution')
    with (D / 'modules.tsv').open('w', encoding='utf-8') as out:
        print('module\tproject_source\treachable_declarations', file=out)
        for m in sorted(imported):
            print(m, 'yes' if m in local else 'no', modules[m], sep='\t', file=out)
    print(f'Theorem: {THEOREM}')
    print(f'Reachable constants: {count:,}')
    print(f'Distinct direct dependency edges: {edges:,}')
    print(f'Modules in the solution environment: {len(imported):,}')
    print(f'Modules containing reachable constants: {len(modules):,}')
    print(f'Project modules in the import closure: {len(local):,}')
    print(f'Project modules containing reachable constants: {len(local.intersection(modules)):,}')
    print(f'Reachable constants from project sources: {sum(modules[n] for n in local):,}')
    print('Axioms: ' + ', '.join(sorted(axioms)))
    for k in sorted(kinds):
        print(f'{k}: {kinds[k]:,}')
    print('Every ID is reachable. The statement, size estimates and root-number proof are present.')
    print('No forbidden dependency, including sorryAx or the Cassels–Tate assumptions, occurs.')


if __name__ == '__main__':
    try:
        main()
    except (OSError, EOFError, UnicodeError) as exc:
        raise SystemExit(f'Unable to read or write the graph: {exc}') from exc
