#!/usr/bin/env python3
"""Compare the exact checker with a direct solution of the wire and channel equations.

A round body U = [[A, B], [C, D]] has exit rows before return rows. Closing the
return wire solves (I - D)F = C and gives the gate L = A + BF. The same
equations for the superoperators of A, B, C and D give the channel of the loop
that measures its tag every round. The two loops agree exactly when that channel
is the channel of L. For nine real rational bodies, certify.py must print the
same gate in both elimination orders and the same verdict. The ext and ret
columns give the dimensions dim X and dim Y of the paper's table, and the
agreement column gives its verdict (paper: tab:compiled-cases). Every quantity
is an exact fraction, and a disagreement stops the table with status 1.
"""
import argparse
import doctest
from fractions import Fraction
from pathlib import Path
import sys

import certify

ROOT = Path(__file__).resolve().parent
HEADER = 'body | ext | ret | rank(I-D) | rank(I-D⊗D) | pivots both orders | agreement'


def rows(h, w, entry):
    """Build an h by w matrix whose entry in row i and column j is entry(i, j).

    >>> rows(2, 3, lambda i, j: i + j)
    [[0, 1, 2], [1, 2, 3]]
    """
    return [[entry(i, j) for j in range(w)] for i in range(h)]


def times(a, b):
    """Multiply two matrices, skipping zero entries.

    >>> times([[1, 2]], [[3], [4]])
    [[11]]
    """
    out = rows(len(a), len(b[0]), lambda i, j: 0)
    for i, row in enumerate(a):
        for k, u in enumerate(row):
            if u:
                for j, v in enumerate(b[k]):
                    if v:
                        out[i][j] += u * v
    return out


def plus(a, b):
    """Add two matrices of the same shape.

    >>> plus([[1, 2]], [[3, 4]])
    [[4, 6]]
    """
    return [[x + y for x, y in zip(row, other)] for row, other in zip(a, b)]


def superop(a):
    """For a real matrix a, the matrix of rho -> a rho a^T on matrix units in lexicographic order.

    >>> superop([[Fraction(3, 5)]])
    [[Fraction(9, 25)]]
    >>> superop([[0, 1], [1, 0]])
    [[0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0]]
    """
    h, w = len(a), len(a[0])
    return rows(h * h, w * w, lambda ij, kl: a[ij // h][kl // w] * a[ij % h][kl % w])


def close(a, b, c, d):
    """Solve (I - D)F = C by Gauss-Jordan elimination and return A + BF with the rank of I - D.

    A free row of F is set to zero, and the solution is checked in the original
    equations. For guardRound the return wire carries 2 and the loop gives -1.
    An isolated fixed return has rank zero and leaves A unchanged.

    >>> close([[Fraction(3, 5)]], [[Fraction(-4, 5)]], [[Fraction(4, 5)]], [[Fraction(3, 5)]])
    ([[Fraction(-1, 1)]], 1)
    >>> close([[-1]], [[0]], [[0]], [[1]])
    ([[-1]], 0)
    >>> close([[1]], [[1]], [[1]], [[1]])
    Traceback (most recent call last):
    ...
    ValueError: the wire equations (I - D)F = C have no solution
    """
    n, m = len(a), len(d)
    coeff = rows(m, m, lambda i, j: int(i == j) - d[i][j])
    aug = [row + rhs for row, rhs in zip(coeff, c)]
    pivots = []
    for col in range(m):
        r = len(pivots)
        p = next((p for p in range(r, m) if aug[p][col]), None)
        if p is None:
            continue
        aug[r], aug[p] = aug[p], aug[r]
        pivot = aug[r][col]
        aug[r] = [Fraction(x) / pivot for x in aug[r]]
        for i, row in enumerate(aug):
            if i != r and row[col]:
                factor = row[col]
                aug[i] = [x - factor * y for x, y in zip(row, aug[r])]
        pivots.append(col)
    f = rows(m, n, lambda i, j: 0)
    for i, col in enumerate(pivots):
        f[col] = aug[i][m:]
    if times(coeff, f) != c:
        raise ValueError('the wire equations (I - D)F = C have no solution')
    return plus(a, times(b, f)), len(pivots)


def rotation_family(n, mix):
    """The body R tensor M on 2n basis values, with M = I or the reflection I - 2J/n.

    Here R rotates by the guard angle and J is the all-ones matrix.

    >>> rotation_family(1, False)
    [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]
    >>> rotation_family(2, True)[0]
    [Fraction(0, 1), Fraction(-3, 5), Fraction(0, 1), Fraction(4, 5)]
    """
    rotation = [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]]

    def entry(i, j):
        """Scale the rotation entry of block (i, j) by the entry of M."""
        m = int(i % n == j % n) - (Fraction(2, n) if mix else 0)
        return rotation[i // n][j // n] * m
    return rows(2 * n, 2 * n, entry)


def cases(root):
    """Yield the name, exit dimension and table of each body in the comparison.

    The first six are the paper's rounds in examples/. The mixed isolated return
    adds a trapped return to guardRound and then mixes the two return coordinates,
    so the trapped direction is no longer a basis value.

    >>> [(name, n, len(u)) for name, n, u in cases(ROOT)][:3]
    [('guardRound', 1, 2), ('bypassRound', 2, 3), ('flipRound', 2, 4)]
    >>> [(name, n, len(u)) for name, n, u in cases(ROOT)][6:]
    [('mixed isolated return', 1, 3), ('dense reflection', 8, 16), ('independent rotations', 16, 32)]
    """
    for filename in ['guard-round', 'with-reference', 'flip-round',
                     'flip-on-exit', 'reflection', 'two-sections']:
        name, labels, u = certify.read_round(root / 'examples' / f'{filename}.iso')
        n = sum(s.startswith('exit ') for s in labels)
        yield name, n, u
    r = rotation_family(1, False)
    u = [row + [0] for row in r] + [[0, 0, 1]]
    q = [[1, 0, 0]] + [[0] + row for row in r]
    yield 'mixed isolated return', 1, times(times(q, u), list(zip(*q)))
    yield 'dense reflection', 8, rotation_family(8, True)
    yield 'independent rotations', 16, rotation_family(16, False)


def table_row(name, n, u):
    """Close one body both ways, check certify.py against the result and print a table row.

    >>> table_row('guardRound', 1, [[Fraction(3, 5), Fraction(-4, 5)], [Fraction(4, 5), Fraction(3, 5)]])
    'guardRound | 1 | 1 | 1 | 1 | match | yes'
    """
    a, b = [r[:n] for r in u[:n]], [r[n:] for r in u[:n]]
    c, d = [r[:n] for r in u[n:]], [r[n:] for r in u[n:]]
    gate, wire_rank = close(a, b, c, d)
    channel, channel_rank = close(*(superop(z) for z in (a, b, c, d)))
    agrees = channel == superop(gate)
    labels = [f'exit {i}' for i in range(n)] + [f'back {i}' for i in range(len(d))]
    for reverse in (False, True):
        out = certify.report(name, labels, u, reverse).splitlines()
        if out[-1] != 'L = ' + certify.matrix_text(gate):
            raise ValueError(f'{name}: certify.py eliminates to a different gate')
        verdict = next(line for line in out if line.startswith('agreement = '))
        if ('agreement = yes' in verdict) != agrees:
            raise ValueError(f'{name}: certify.py and the channel equations disagree')
    return f'{name} | {n} | {len(d)} | {wire_rank} | {channel_rank} | match | {"yes" if agrees else "no"}'


def main():
    """Print the comparison table, or run the examples above with --selftest."""
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('--selftest', action='store_true', help='run the examples in this file')
    args = parser.parse_args()
    if args.selftest:
        result = doctest.testmod()
        print(f'{result.attempted} comparison doctests, {result.failed} failed')
        return int(bool(result.failed))
    print(HEADER)
    try:
        for name, n, u in cases(ROOT):
            print(table_row(name, n, u))
    except ValueError as error:
        print(f'FAIL {error}', file=sys.stderr)
        return 1
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
