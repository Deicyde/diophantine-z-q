#!/usr/bin/env python3
"""Show a shortest chain of direct references from the headline to one named constant."""
import argparse
from array import array
import gzip
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('name', help='exact Lean declaration name, including its namespace')
    parser.add_argument('--dir', type=Path, default=Path(__file__).resolve().parent.parent / 'source/closure')
    args = parser.parse_args()
    names = []
    with gzip.open(args.dir / 'declarations.tsv.gz', 'rt', encoding='utf-8') as f:
        next(f)
        for line in f:
            _, name, _, _ = line.rstrip('\n').split('\t')
            names.append(name)
            if name == args.name:
                break
        else:
            raise SystemExit(f'{args.name} is absent from the proof closure.')
    target = len(names) - 1
    # Extract.lean uses breadth-first discovery. The first parent of each ID is on a shortest path.
    parent = array('i', [-1]) * len(names)
    parent[0] = 0
    with gzip.open(args.dir / 'dependencies.tsv.gz', 'rt', encoding='utf-8') as f:
        next(f)
        for line in f:
            if parent[target] >= 0:
                break
            idx, refs = line.rstrip('\n').split('\t')
            i = int(idx)
            for child in map(int, refs.split()):
                if child <= target and parent[child] == -1:
                    parent[child] = i
    path = [target]
    while path[-1] != 0:
        j = parent[path[-1]]
        if j < 0 or j >= path[-1]:
            raise SystemExit('The dependency graph is incomplete or out of discovery order.')
        path.append(j)
    for i in reversed(path):
        print(names[i])


if __name__ == '__main__':
    main()
