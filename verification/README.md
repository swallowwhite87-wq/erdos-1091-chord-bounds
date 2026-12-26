# Reproducing the checks

**Part II** · See [the classification checks](part2/README.md). Its Lean formalisation is planned for a future update. The Lean commands below cover **Part I only**.

Run the commands below at the repository root. The Part I construction for odd rim lengths of at least five is proved in Lean. The Python checks exercise six small graphs by two different methods.

## 1. Lean proof

Use [Lean 4.28.0](https://github.com/leanprover/lean4/releases/tag/v4.28.0) with its bundled `leanchecker`. The [toolchain file](../lean-toolchain) pins this version for elan users. No Lake project or Mathlib download is required.

~~~sh
python verification/verify_lean.py
~~~

The wrapper needs only Python 3.12 and the Lean installation. It copies [Wheel1091.lean](../Wheel1091.lean) into an empty temporary directory, treats warnings as errors, checks all seven axiom reports against the standard set `propext`, `Classical.choice`, `Quot.sound`, and asks Lean to replay declarations in a fresh environment. The [local log](results/lean-check.txt) records the run. This replay uses Lean's own kernel.

To inspect the proof without the wrapper, run the following in a POSIX shell.

~~~sh
lean -DwarningAsError=true -o Wheel1091.olean Wheel1091.lean
LEAN_PATH="$PWD" "$(lean --print-prefix)/bin/leanchecker" --fresh -v Wheel1091
~~~

### What to inspect

| Declaration in namespace `Wheel` | Interpretation |
| --- | --- |
| `arc`, `adj`, `asymm`, `edgeDelta` | The seven edge types at each index count every edge once in a fixed orientation. Adjacency is symmetric. |
| `Cycle`, `volume` | An injective cyclic ordering of at least three vertices preserves every step including the closing edge. |
| `Cycle.bounds` | Counts induced edges minus the length. Equality at five forces an even cycle. |
| `Strict`, `degenerate`, `subThree` | Proper subgraphs are strict symmetric subrelations. Missing vertices can be retained as isolates. Every vertex originally has a neighbour. |
| `main`, `unbounded` | The whole family, both equality witnesses and the existence of examples of unbounded order. |
| `Cycle.direct_eq`, `Cycle.direct_bounds` | Counting unused edges directly agrees with the induced-edge formula and satisfies both bounds. |

The definitions are local to this file. The proof does not include a conversion to Mathlib's `SimpleGraph` API or a library-wide definition of the extremal function $g_4$. The inequality for $g_4$ follows from the examples by its definition.

## 2. Enumeration

~~~sh
python verification/enumerate_cycles.py 5 7 9 11 13 15
~~~

This [standard-library script](enumerate_cycles.py) builds the graph from the edge list, checks colouring with backtracking, tests each edge deletion, and enumerates all simple cycles. Assertions must be enabled. Check the [reference counts](results/enumeration.txt) against $1+3n+16n(n-1)$.

## 3. Constraint solver

In a separate Python 3.12 virtual environment, run

~~~sh
python -m pip install -r verification/requirements.txt
python verification/solver.py 5 7 9 11 13 15
~~~

The [solver](solver.py) builds a wheel and performs Hajós joins with copies of $K_4$ using NetworkX. Z3 chooses a nonempty connected 2-regular subgraph. The descending-rank constraint connects each selected vertex to the least selected vertex. The solver counts unused edges with both endpoints selected.

| Query | Expected result |
| --- | --- |
| A 3-colouring of the whole graph | UNSAT |
| A 3-colouring after each single edge deletion | SAT for every deletion |
| At least 5 chords, or at least 4 on an odd cycle, tested separately | SAT for both |
| At least 6 chords, or at least 5 on an odd cycle, tested separately | UNSAT for both |

An unknown answer or timeout fails the check. [Reference solver output](results/solver.txt)

## 4. Combined paper

Run `pdflatex -halt-on-error OddCycles.tex` twice inside [paper](../paper). The figures in the paper are drawn with TikZ. The [workflow](../.github/workflows/verify.yml) checks Part I in Lean and runs the finite tests for both parts. It does not build the paper.
