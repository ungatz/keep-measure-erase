#!/usr/bin/env python3
"""Check a finite rational round for coherent feedback and all-input agreement.

The input is a .iso round with rational coefficients, in the form that
exact_round_source.py reads, or a JSON table {"external": n, "matrix": rows}
whose entries are integers or quoted ratios such as "-4/5". Inputs label
columns and outputs label rows, with the n exits before the returns.

For m returning values the first m+1 exit maps decide agreement
(paper: thm:axis). The command prints x0, ..., xm and, when they agree, each
as a multiple of the first nonzero one. Otherwise it prints an entry that
breaks the proportion. Eliminating the returns one at a time, in reverse
order with --reverse, then gives the self-entry d of each and the closed
gate L (paper: prop:elim). Either verdict exits with status 0. A refused
input prints its reason on stderr and exits with status 2."""
import argparse
import doctest
from fractions import Fraction
import json
from pathlib import Path
import sys

import exact_round_source as source


def product(left, right):
    """Multiply matrices with matching inner dimension.

    >>> product([[1, 2]], [[3], [4]])
    [[11]]
    """
    columns = list(zip(*right))
    return [[sum(a * b for a, b in zip(row, col)) for col in columns] for row in left]


def check_unitary(matrix):
    """Require square rational input and an exact identity column Gram matrix.

    >>> check_unitary([[Fraction(-1)]])
    >>> check_unitary([[Fraction(3, 5)]])
    Traceback (most recent call last):
    ...
    ValueError: column inner product (0,0) is 9/25, expected 1
    """
    n = len(matrix)
    if not all(len(row) == n for row in matrix):
        raise ValueError('expected a square matrix')
    gram = product(zip(*matrix), matrix)
    for i, row in enumerate(gram):
        for j, entry in enumerate(row):
            if entry != int(i == j):
                raise ValueError(f'column inner product ({i},{j}) is {entry}, expected {int(i == j)}')


def exit_maps(matrix, n):
    """Return A followed by BC, BDC, ..., up to the last required exit.

    >>> exit_maps([[0,1],[1,0]], 1)
    [[[0]], [[1]]]
    """
    exits = [[row[:n] for row in matrix[:n]]]
    b = [row[n:] for row in matrix[:n]]
    pending = [row[:n] for row in matrix[n:]]
    d = [row[n:] for row in matrix[n:]]
    m = len(d)
    for depth in range(1, m + 1):
        exits.append(product(b, pending))
        if depth < m:
            pending = product(d, pending)
    return exits


def agreement(exits):
    """Return the reference exit and either its multiples or a failed entry comparison.

    >>> agreement([[[Fraction(0)]], [[Fraction(-1)]]])
    (1, [Fraction(0, 1), Fraction(1, 1)], None)
    """
    for ref, matrix in enumerate(exits):
        pivot = next(((i, j) for i, row in enumerate(matrix)
                      for j, value in enumerate(row) if value), None)
        if pivot is not None:
            break
    else:
        raise ValueError('no nonzero exit on a nonempty external space')
    i, j = pivot
    multiples = []
    for depth, other in enumerate(exits):
        scale = other[i][j] / matrix[i][j]
        for r, row in enumerate(other):
            for c, actual in enumerate(row):
                expected = scale * matrix[r][c]
                if actual != expected:
                    return ref, multiples, (depth, r, c, actual, expected, scale)
        multiples.append(scale)
    return ref, multiples, None


def eliminate(matrix, labels, order):
    """Close one basis value at a time, retaining the exceptional d=1 branch.

    >>> eliminate([[Fraction(-1), 0], [0, Fraction(1)]], ['e','q'], ['q'])
    ([('q', Fraction(1, 1))], [[Fraction(-1, 1)]])
    """
    pivots = []
    for label in order:
        q = labels.index(label)
        keep = [i for i in range(len(labels)) if i != q]
        d = matrix[q][q]
        pivots.append((label, d))
        if d == 1:
            if any(matrix[q][i] or matrix[i][q] for i in keep):
                raise ValueError('a unit diagonal entry is coupled to another port')
            matrix = [[matrix[i][j] for j in keep] for i in keep]
        else:
            matrix = [[matrix[i][j] + matrix[i][q] * matrix[q][j] / (1 - d)
                       for j in keep] for i in keep]
        labels = [labels[i] for i in keep]
    return pivots, matrix


def matrix_text(matrix):
    """Render rows with integers and reduced fractions.

    >>> matrix_text([[Fraction(3, 5), 0], [0, 1]])
    '[[3/5, 0], [0, 1]]'
    """
    return '[' + ', '.join('[' + ', '.join(map(str, row)) + ']' for row in matrix) + ']'


def expanded_table(text):
    """Read a square JSON table with the external dimension and exact entries.

    >>> expanded_table('{"external":1,"matrix":[[0,"-1"],[1,0]]}')[1]
    ['exit 0', 'back 0']
    """
    data = json.loads(text)
    if not isinstance(data, dict) or set(data) != {'external', 'matrix'}:
        raise ValueError('expected exactly the JSON fields external and matrix')
    n, raw = data['external'], data['matrix']
    if not isinstance(raw, list) or type(n) is not int or not 1 <= n <= len(raw):
        raise ValueError('external must be a positive integer at most the table dimension')
    rows = []
    for row in raw:
        if not isinstance(row, list) or len(row) != len(raw):
            raise ValueError('expected square matrix rows')
        if any(type(x) not in (str, int) for x in row):
            raise ValueError('matrix entries must be integers or quoted integer ratios')
        rows.append([source.coefficient(str(value)) for value in row])
    labels = [f'exit {i}' for i in range(n)] + [f'back {i}' for i in range(len(rows) - n)]
    return 'expanded table', labels, rows


def report(name, ports, matrix, reverse=False):
    """Compute one transcript, with evidence for both agreement and disagreement.

    >>> print(report(*expanded_table('{"external": 1, "matrix": [["3/5", "-4/5"], ["4/5", "3/5"]]}')))
    expanded table: 1 external, 1 returning
    x0 = [[3/5]]
    x1 = [[-16/25]]
    agreement = yes (multiples of x0: 1, -16/15)
    eliminate back 0: d = 3/5
    L = [[-1]]
    """
    check_unitary(matrix)
    n = sum(port.startswith('exit ') for port in ports)
    returning = ports[n:]
    exits = exit_maps(matrix, n)
    lines = [f'{name}: {n} external, {len(returning)} returning']
    lines.extend(f'x{k} = {matrix_text(exit_map)}' for k, exit_map in enumerate(exits))
    ref, multiples, witness = agreement(exits)
    if witness:
        k, row, col, actual, expected, scale = witness
        lines.append(f'agreement = no (x{k}[{row},{col}] = {actual}, '
                     f'but ({scale} * x{ref})[{row},{col}] = {expected})')
    else:
        lines.append(f'agreement = yes (multiples of x{ref}: ' + ', '.join(map(str, multiples)) + ')')
    pivots, closed = eliminate(matrix, ports, list(reversed(returning)) if reverse else returning)
    for label, diagonal in pivots:
        lines.append(f'eliminate {label}: d = {diagonal}')
    check_unitary(closed)
    lines.append('L = ' + matrix_text(closed))
    return '\n'.join(lines)


def read_round(path):
    """Dispatch by input format, rejecting unknown formats.

    >>> read_round(Path(__file__).parent / 'examples/guard-round.iso')[0]
    'guardRound'
    """
    if path.suffix not in ('.iso', '.json'):
        raise ValueError('expected a .iso source or a .json expanded table')
    text = path.read_text(encoding='utf-8')
    return source.source_table(text) if path.suffix == '.iso' else expanded_table(text)


def main():
    """Print the exact certificate, or send an input refusal to stderr."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument('file', nargs='?', type=Path, help='rational .iso round or expanded .json table')
    group.add_argument('--selftest', action='store_true', help='run the examples in this file and its reader')
    parser.add_argument('--reverse', action='store_true', help='eliminate the return basis in reverse order')
    args = parser.parse_args()
    if args.selftest:
        results = [doctest.testmod(module) for module in (sys.modules[__name__], source)]
        print(f'{sum(r.attempted for r in results)} exact doctests, {sum(r.failed for r in results)} failed')
        return int(any(r.failed for r in results))
    try:
        print(report(*read_round(args.file), reverse=args.reverse))
    except (ValueError, OSError) as error:
        print(f'{args.file}: {error}', file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
