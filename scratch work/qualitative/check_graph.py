#!/usr/bin/env python3
"""Check that the graph is rooted at the headline. Summarize without loading all edges into memory."""
import collections
import gzip
import os
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
D = Path(os.environ.get('CLOSURE_DIR', ROOT / 'source/closure'))
THEOREM = 'ZInQ.Bridge.headline'
KINDS = {'axiom', 'theorem', 'def', 'opaque', 'inductive', 'constructor', 'recursor', 'quotient'}


def check(ok, msg):
    if not ok:
        raise SystemExit(msg)


def table(stem):
    p = D / (stem + '.tsv')
    return p.open() if p.is_file() else gzip.open(str(p) + '.gz', 'rt')


def main():
    modules = collections.Counter()
    kinds = collections.Counter()
    names, axioms = set(), set()
    with table('declarations') as f:
        check(f.readline().strip() == 'id\tdeclaration\tmodule\tkind', 'Unexpected declaration format')
        for i, line in enumerate(f):
            idx, name, module, kind = line.rstrip('\n').split('\t')
            check(int(idx) == i and name not in names and kind in KINDS, f'Invalid declaration {idx} {name}')
            if i == 0:
                check((name, kind, module) == (THEOREM, 'theorem', 'ZInQBridge.RootNumber.Sign'), 'Wrong graph root')
            if kind == 'axiom':
                axioms.add(name)
            names.add(name)
            modules[module] += 1
            kinds[kind] += 1
    check(len(names) == 496680, 'Count differs from the original verification')
    check(axioms == {'propext', 'Classical.choice', 'Quot.sound'}, f'Unexpected axioms {axioms}')
    expected = {'ZInQ.Headline', 'ZInQ.Bridge.rootNumberNegOneCurves', 'ZInQ.Bridge.headline_of_rootNumber',
                'ZInQ.Bridge.RootNumber.rank_curve_959', 'ZInQ.Bridge.RootNumber.rank_curve_1139',
                'ZInQ.Bridge.RootNumber.exists_twist_completion', 'ZInQ.Bridge.RootNumber.sign_eq_of_eulerFactors_eq',
                'ZInQ.Bridge.sixContactMinExists', 'ZInQ.Bridge.poleCompleteness_of_vanishing',
                'OAI.NumberTheory.ABC.abc.variants.lt_constant_mul', 'OAI.NumberTheory.BSD.RADCOM.main',
                'OAI.NumberTheory.BSD.RADCOM.independent', 'OAI.NumberTheory.RankCircuits.LT.modularity',
                'OAI.NumberTheory.RankCircuits.XL.Modularity.completion', 'OAI.NumberTheory.EllipticRank.upper',
                'ZInQ.Manuscript.PoleS12.dimThreeCount', 'ZInQ.greenTaoDense'}
    forbidden = {'sorryAx', 'ZInQ.Bridge.headline_of_casselsIV', 'ZInQ.Bridge.headline_of_casselsTateSquare',
                 'ZInQ.Manuscript.PoleS12.CasselsTateSquareCurves', 'ZInQ.Manuscript.SelmerTwoPower.CasselsIVThm11Elliptic',
                 'ZInQ.Bridge.finite_sha', 'ZInQ.Bridge.restrictedConverseGenuine', 'OAI.NumberTheory.ShaFiniteness.main'}
    check(expected <= names, f'Missing proof steps {expected - names}')
    check(not forbidden.intersection(names), f'Unexpected dependencies {forbidden.intersection(names)}')
    # In discovery order each ID must have been reached before its own row.
    reached = bytearray(len(names))
    reached[0] = 1
    edges = rows = 0
    with table('dependencies') as f:
        check(f.readline().strip() == 'id\tdirect_dependency_ids', 'Unexpected edge format')
        for i, line in enumerate(f):
            idx, refs = line.rstrip('\n').split('\t')
            check(int(idx) == i and reached[i] == 1, f'Unreachable ID {i}')
            children = list(map(int, refs.split()))
            check(len(children) == len(set(children)), f'Duplicate edge at {i}')
            for child in children:
                if not 0 <= child < len(names):
                    raise SystemExit(f'Unknown dependency {child}')
                reached[child] = 1
            edges += len(children)
            rows += 1
    check(rows == len(names) and all(reached), 'Incomplete graph')
    imported = set((D / 'imports.txt').read_text().splitlines())
    check(set(modules) <= imported, 'Unknown module')
    local = {'.'.join(p.relative_to(ROOT / 'source').with_suffix('').parts) for p in (ROOT / 'source').rglob('*.lean')}
    check(local <= imported and 'Challenge' not in imported, 'Wrong solution imports')
    with (D / 'modules.tsv').open('w') as out:
        print('module\tproject_source\treachable_declarations', file=out)
        for m in sorted(imported):
            print(m, 'yes' if m in local else 'no', modules[m], sep='\t', file=out)
    print(f'Theorem: {THEOREM}')
    print(f'Reachable constants: {len(names):,}')
    print(f'Distinct direct dependency edges: {edges:,}')
    print(f'Modules in the solution environment: {len(imported):,}')
    print(f'Modules containing reachable constants: {len(modules):,}')
    print(f'Project modules in the import closure: {len(local):,}')
    print(f'Project modules containing reachable constants: {len(local.intersection(modules)):,}')
    print(f'Reachable constants from project sources: {sum(modules[n] for n in local):,}')
    print('Axioms: ' + ', '.join(sorted(axioms)))
    for k in sorted(kinds):
        print(f'{k}: {kinds[k]:,}')
    print('Every ID is reachable. All expected proof steps are present. No Cassels–Tate assumption or sorryAx occurs.')


if __name__ == '__main__':
    main()
