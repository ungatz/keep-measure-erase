"""Read the columns of a finite round from its rational iso clauses.

The file holds one round R : E + Y, with E Unit or Qubit and Y Unit, Qubit
or 0, optionally after one qubit permutation F. Each clause matches exit or
back with a basis value or x, and the clauses cover each input once. A right
side is a tagged value or a bracketed sum of them with integer or ratio
coefficients, and under let y = F x in each branch returns y. The file ends
with trace R on a combination of external values of squared norm one. Line
comments are skipped. Decimal and complex coefficients, which the interpreter
evaluates in floating point, are refused.

Each input pattern supplies a column. Coefficients retain their exact
fractions and rows are ordered by output port."""
from fractions import Fraction
import re

VALUES = {'0': [], 'Unit': ['unit'], 'Qubit': ['0', '1']}
NUMBER = r'-?[0-9]+(?:/[0-9]+)?'
NAME = r'[A-Za-z][A-Za-z0-9]*'
RESERVED = set('Unit Zero zero Int mu fix trace dagger exit back Qubit unit left right let in '
               'count while arr lift hide body alloc succ on id swap assocl assocr dist factor '
               'unite uniti clone discard measure'.split())


def match(pattern, text, expected):
    """Match an entire supported phrase, including its last character.

    >>> match(r'[01]', '0', 'bit')[0]
    '0'
    """
    found = re.fullmatch(pattern, text.strip(), re.DOTALL | re.ASCII)
    if not found:
        raise ValueError(f'expected {expected}, got {text.strip()!r}')
    return found


def coefficient(text):
    """Read an integer or ratio exactly, rejecting decimal and complex syntax.

    >>> coefficient('-4/5')
    Fraction(-4, 5)
    """
    match(NUMBER, text, 'an integer or a ratio')
    try:
        return Fraction(text)
    except ZeroDivisionError as error:
        raise ValueError('zero denominator in ' + text) from error


def permutation(prelude):
    """Read an optional preceding qubit identity or literal basis permutation.

    >>> permutation('F :: Qubit <-> Qubit F = {1 <-> 0; 0 <-> 1}')
    ('F', {'1': '0', '0': '1'})
    """
    if not prelude.strip():
        return None, {}
    gate, body = match(rf'({NAME})\s*::\s*Qubit\s*<->\s*Qubit\s+\1\s*=\s*\{{([^{{}}]+)\}}',
                       prelude, 'one qubit permutation definition').groups()
    if gate in RESERVED:
        raise ValueError('reserved gate name ' + gate)
    if re.fullmatch(r'\s*x\s*<->\s*x\s*', body):
        return gate, {'0': '0', '1': '1'}
    clauses = [match(r'([01])\s*<->\s*([01])', c, 'a basis permutation clause').groups()
               for c in body.split(';')]
    table = dict(clauses)
    if len(clauses) != 2 or set(table) != {'0', '1'} or set(table.values()) != {'0', '1'}:
        raise ValueError('the declared qubit gate must permute both basis values')
    return gate, table


def weighted_terms(text, pattern):
    """Pair each term with its signed rational coefficient.

    >>> weighted_terms('3/5 . 0 + 4/5 . 1', r'[01]')
    [(Fraction(3, 5), '0'), (Fraction(4, 5), '1')]
    """
    result = []
    for term in text.split('+'):
        scalar, value = match(rf'(?:({NUMBER})\s*\.\s*)?({pattern})',
                              term, 'a rational basis term').groups()
        literal = scalar or '1'
        result.append((coefficient(literal), value))
    return result


def clause_columns(clause, bases, gate, perm):
    """Expand one tagged clause on the input values it matches.

    >>> clause_columns('exit x <-> let y = X x in exit y',
    ...                {'exit': ['0','1'], 'back': []}, 'X', {'0':'1','1':'0'})
    {('exit', '0'): {('exit', '1'): Fraction(1, 1)}, ('exit', '1'): {('exit', '0'): Fraction(1, 1)}}
    """
    tag, pattern, rhs = match(r'(exit|back)\s+(unit|0|1|x)\s*<->\s*(.+)',
                              clause, 'a tagged round clause').groups()
    domain = bases[tag] if pattern == 'x' else [pattern]
    if not domain or any(value not in bases[tag] for value in domain):
        raise ValueError('input pattern outside the declared basis ' + clause)
    binding = pattern if pattern == 'x' else None
    local = re.fullmatch(rf'let\s+y\s*=\s*({NAME})\s+x\s+in\s+(.+)', rhs, re.DOTALL)
    if local:
        if pattern != 'x' or bases[tag] != VALUES['Qubit'] or local[1] != gate:
            raise ValueError('local binding requires the declared qubit permutation on x')
        binding, rhs = 'y', local[2]
    if rhs.startswith('[') and rhs.endswith(']'):
        rhs = rhs[1:-1]
        if '+' not in rhs:
            raise ValueError('a bracketed superposition requires at least two terms')
    elif '+' in rhs:
        raise ValueError('enclose a sum of round outputs in brackets')
    terms = weighted_terms(rhs, r'(?:exit|back)\s+(?:unit|0|1|x|y)')
    columns = {}
    for value in domain:
        column = {}
        for weight, target in terms:
            out_tag, operand = target.split()
            if binding and operand != binding:
                raise ValueError('each branch must return its bound value ' + binding)
            out_value = (perm[value] if local else value) if binding else operand
            if out_value not in bases[out_tag] or (out_tag, out_value) in column:
                raise ValueError('unknown or repeated output basis value ' + target)
            column[out_tag, out_value] = weight
        columns[tag, value] = column
    return columns


def source_table(text):
    """Read the complete restricted file and return name, ports and expanded rows.

    >>> name, ports, table = source_table('-- No returns.\\nround R : Unit + 0 = {exit unit <-> exit unit} trace R on unit')
    >>> name, ports, table
    ('R', ['exit unit'], [[Fraction(1, 1)]])
    """
    program = (rf'(.*?)\bround\s+({NAME})\s*:\s*(Unit|Qubit)\s*\+\s*(Unit|Qubit|0)'
               r'\s*=\s*\{([^{}]+)\}\s*trace\s+\2\s+on\s+(.+)')
    text = re.sub(r'--[^\n]*', '', text)
    prelude, name, external, returning, clauses, sample = match(
        program, text, 'a rational round and its trace invocation').groups()
    gate, perm = permutation(prelude)
    if name in RESERVED or name == gate:
        raise ValueError('reserved or repeated round name ' + name)
    bases = {'exit': VALUES[external], 'back': VALUES[returning]}
    amplitudes = {value: Fraction(0) for value in bases['exit']}
    for weight, value in weighted_terms(sample, r'(?:unit|0|1)'):
        if value not in bases['exit']:
            raise ValueError('trace input outside the external basis ' + value)
        amplitudes[value] += weight
    if sum(a*a for a in amplitudes.values()) != 1:
        raise ValueError('trace input must have exact squared norm one')
    ports = [(tag, value) for tag, values in bases.items() for value in values]
    columns = {}
    for clause in clauses.split(';'):
        new = clause_columns(clause, bases, gate, perm)
        if columns.keys() & new.keys():
            raise ValueError('overlapping input patterns in ' + clause)
        columns.update(new)
    if set(columns) != set(ports):
        raise ValueError('round clauses must cover the declared basis')
    rows = [[columns[col].get(row, Fraction(0)) for col in ports] for row in ports]
    return name, [' '.join(port) for port in ports], rows
