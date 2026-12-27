# Reproducing the checks

[Paper](../paper/OddCycles.pdf) · [Repository overview](../README.md) · [Workflow](../.github/workflows/verify.yml)

The only result that depends on computation is Proposition 6.1, the exclusion of exactly three high vertices. All other computational checks are supplementary. The original Lean proof is separate.

## Setup and execution

Use Python 3.12 and run from the repository root. A virtual environment is recommended. Keep assertions enabled. The closure suite requires a 64-bit C compiler supporting the GCC bit-count and trailing-zero builtins. Use GCC or Clang on Linux and Zig or MinGW GCC on Windows.

~~~sh
python -m pip install -r verification/requirements.txt
python -B verification/check.py all
~~~

The [driver](check.py) runs each program as a subprocess in a temporary copy of the verification directory. It ignores existing binaries and generated tables. A failed assertion, a compiler error, a solver failure or a mismatch with the expected results stops the run. Replace the final argument with a suite name to run it separately.

| Suite | Purpose | Reference |
| --- | --- | --- |
| wheel | Enumerate all cycles and check every edge deletion for odd rims 3 through 15. Rebuild by Hajós joins and run Z3. | [Enumeration](results/enumeration.txt) · [Z3](results/solver.txt) |
| one | Test the equality classification on 3,731 cycle-tree layouts of orders 11 through 23 after the structural reduction. | [Counts](part2/results/tree-check.txt) |
| small | Check explicit upper witnesses and six unrestricted lower-bound SAT queries of orders 6 through 11. No independently checked UNSAT certificates are claimed. | [Method](part2/README.md) · [Queries](part2/results/sat.txt) |
| two | Generate low components through order 17 without the leaf bounds of §5. The 56,492 layouts contain one surviving isomorphism class at order 8. | [Output](two-high-sharp/results.txt) |
| triangle | Enumerate forcing assignments when the three high vertices form a triangle, through order 17. | [Output](three-high/triangle.txt) |
| closure | Regenerate all eleven tables and combine components. Repeat the colouring and cycle checks described below. | [Output](three-high/closure/results.txt) |
| fixed | Test the strip construction, the 18-interval refinement, signature words and path decoding. Only Python's standard library is required. | [Routes](fixed-high/strip-results.txt) · [Insertions](fixed-high/routing18-results.txt) · [Decoding](fixed-high/encoding-results.txt) |

The two order-17 searches include repeated layouts. They test the arguments at small orders. The closure search has a different stopping criterion. Wall times, counter display order and some solver statistics can vary.

## Rebuilding the computer-assisted argument

To retain intermediate tables, run the following inside [three-high/closure](three-high/closure/). On Windows replace the compiler line with the command below the block.

~~~sh
gcc -O3 -fPIC -shared -o kernel.so kernel.c
python -B runall.py
python -B crosscheck.py
python -B audit_assembly.py
~~~

~~~powershell
zig cc -O3 -shared -o kernel.dll kernel.c
~~~

1. [runall.py](three-high/closure/runall.py) uses up to four processes. Each generated file in run/ is named by the environment mask followed by the three-digit pattern. The low three bits encode the edges ab, bc and ca. The auxiliary masks used are 8 for E on ab, 32 for B on ab, 64 for E on ac and 512 for O on bc.
2. [generate.py](three-high/closure/generate.py) reports a closed layer for every job in Table 1. Limits on weight or vertex count raise errors if exceeded. The [manifest](three-high/closure/tables.sha256) hashes the sorted original words written with LF separators and no trailing newline. It tests reproducibility of the tables.
3. [glue.py](three-high/closure/glue.py) checks the external-path condition on 846 words. [combine.py](three-high/closure/combine.py) retains 13, 55, 223 and 900 representatives for edge masks 7, 3, 1 and 0. In the triangle case the cover and degree filters leave no assembly requiring a cycle test. None of the four cases yields a complete admissible cover.
4. [crosscheck.py](three-high/closure/crosscheck.py) compares a direct colouring search on all five assignments for 2,506 distinct words and samples 704 cycle tests with seed 1091. See the [results](three-high/closure/crosscheck.txt).
5. [audit_assembly.py](three-high/closure/audit_assembly.py) checks the manifest, replays Table 2, decodes the words separately and counts induced edges at each odd closure using Python sets. [All 250,595 comparisons](three-high/closure/assembly.txt) match the C kernel. A passed test may be an incomplete assembly. The replay shares the generator, isomorphism filter and cover search. It cannot certify the completeness of these steps.

## Local tests for the general bound

The original route tests cover 248 templates and 2,421 pairs of boundary vertices. The shortened construction checks 170 templates, 1,826 parity flips and 5,645 pairs, including insertions of four missing high endpoints. The encoding test decodes 99,335 endpoints in 250 synthetic trees. These trees need not arise from critical graphs. The proofs of the profile and diameter bounds are in §§7–9.

## Original Lean proof

[Wheel1091.lean](../Wheel1091.lean) and the [toolchain](../lean-toolchain) are unchanged. With Lean 4.28.0 and its bundled leanchecker on the path, the optional command is

~~~sh
python verification/verify_lean.py
~~~

The wrapper compiles in a fresh directory, checks seven axiom reports and replays the declarations. The [archived log](results/lean-check.txt) belongs to the earlier release. The statements use local definitions. Wheel.main and Wheel.unbounded cover the expansion family for odd rim length at least five. Wheel.Cycle.direct_eq compares direct chord counting with induced edges minus cycle length. No other part of the paper is claimed to be formalised.
