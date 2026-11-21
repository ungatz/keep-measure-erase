# iso

Inherited: the [original interpreter](original/README.md) implements reversible pattern
matching and translates programs to PERPL and factor graph grammars. The
`original/` directory contains the complete source from
[chihyang/iso at `0c98077`](https://github.com/chihyang/iso/tree/0c98077d09253000e054737c1454a9cd2b4247d5).

New files: `src/Finite.hs` checks a program before it runs, `src/Floor.hs`
runs its loops and `examples/` holds the programs from the paper. `certify.py`
checks rational clause tables exactly, and `compare-rounds.py` compares it
with a direct channel calculation.

*Keep, Measure, Erase* adds finite rounds, allocation and hiding. A round can
feed its return port back into its input (`trace`), record the number of
returns modulo a given size (`count`), or measure the tag each time (`while`).
The interpreter in this directory runs those programs.

## Run a loop

The Stack project pins GHC 9.6.4, which must already be installed. The first
build needs the dependencies in the Stack cache or a network connection.

```sh
stack build
stack exec iso-exe -- run examples/guard-round.iso
```

The output includes `output: -1 . unit`. In this example the direct exit has
amplitude 3/5. The returning paths add up to −8/5.

## Check the paper examples

The paper's programs are in `examples/`. Each begins with a comment naming its
part of the paper and what it prints, and runs with the `run` command, as above:

```sh
stack exec iso-exe -- run examples/with-reference.iso
stack exec iso-exe -- run examples/with-reference-while.iso
```
