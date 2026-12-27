# Chords of odd cycles in 4-critical graphs with few high vertices

[Manuscript (PDF)](paper/OddCycles.pdf) · [LaTeX](paper/OddCycles.tex) · [中文说明](README.zh-CN.md) · [Reproduction guide](verification/README.md)

Pengxiang Bai + GPT · Research draft · 28 December 2026

How few chords can one force on odd cycles of a large 4-critical graph? Let $M(G)$ be the maximum number of chords on an odd cycle and let $S$ be the vertices of degree at least four.

**Four is sharp for families of unbounded order with bounded $|S|$.** Replacing each spoke of an odd wheel by a diamond followed by an edge gives $M(G)=4$ with just one high vertex. Conversely, if $|S|\le h$ and $M(G)\le 3$, the draft gives $|V(G)|\le 2^{200h^2}$ for every integer $h\ge1$.

The arguments leave open whether $M(G)\le3$ is possible at arbitrarily large orders when the number of high vertices may grow.

## Results and dependencies

| Result | Statement | Where to check |
| --- | --- | --- |
| 1.1 | For every odd rim $n\ge3$, the expansion has $4n+1$ vertices and $7n$ edges. The maxima are four on odd cycles and five on all cycles. | §2, [enumeration](verification/results/enumeration.txt), [Z3](verification/results/solver.txt) |
| 1.2 | With at most one high vertex and order at least 11, $M(G)\ge4$. Exactly those expansions attain equality. | §§3–4, [cycle trees](verification/part2/README.md) |
| 1.3 | With at most three high vertices, the only examples with $M(G)\le3$ are $K_4$, the pentagonal wheel and one eight-vertex graph $J$. | §§3–6, [two high vertices](verification/two-high-sharp/), [three high vertices](verification/three-high/closure/) |
| 1.4 | The explicit order bound for each fixed $h$ implies $|S|\ge\sqrt{(\log_2 N)/200}$ for $N>4$ and $M(G)\le3$. | §§3, 7–9, [local tests](verification/fixed-high/) |

The two graphs drawn in Figure 1 of the article are cycles in the same expansion. Changing the rim arc from one edge to the complementary path adds one chord and reverses parity.

**Only the exclusion of exactly three high vertices in Theorem 1.3 relies on computation.** The eleven generation tables reach closure. The largest stopping layer is 46, a generation weight. The [assembly log](verification/three-high/closure/results.txt) records all four cases. A second decoder and cycle search agree on [all 250,595 assembly tests](verification/three-high/closure/assembly.txt). They use the same candidate tables and assembly logic. Theorem 1.4 uses neither the computer-assisted exclusion nor the two-high classification.

The existing [Lean proof](Wheel1091.lean) covers the construction for odd $n\ge5$ only. The triangular rim and all later results have no Lean formalisation in this release.

## Reproduce

Use Python 3.12 with assertions enabled. A C compiler is needed for the closure calculation. On Windows use Zig or MinGW GCC. See the [guide](verification/README.md) for individual checks, reference counts and the optional replay of the original formal proof.

~~~sh
python -m pip install -r verification/requirements.txt
python -B verification/check.py all
~~~

To rebuild the paper, run the following inside the repository.

~~~sh
cd paper
pdflatex -halt-on-error OddCycles.tex
pdflatex -halt-on-error OddCycles.tex
pdflatex -halt-on-error OddCycles.tex
~~~

## Context and attribution

[Alexeev et al., Theorem 4.1](https://arxiv.org/pdf/2604.06609#page=15) answered the growth question in [Erdős Problem 1091](https://www.erdosproblems.com/1091) with a uniform bound of ten on all cycles. The expansions here have different orders. In the notation of [Chen and Ning](https://arxiv.org/abs/2607.15501), they give $g_4(8s+5)\le4$ for $s\ge1$. See [related work](docs/related-work.md) for the distinction between restricted and unrestricted bounds.

This draft consolidates the [earlier two-part version](https://github.com/swallowwhite87-wq/erdos-1091-chord-bounds/tree/7f85df73399caa66c27d2ae44422ca98377cda01) and subsequent arguments. Pengxiang Bai posed the research questions, requested verification and maintains the repository. GPT, an AI system, developed the construction and arguments, implemented the checks and drafted the manuscript. The work awaits independent review. No claim of priority or unrestricted optimality is made.

[Citation metadata](CITATION.cff) · [Licence scope](LICENSING.md) · [Apache-2.0 for code](LICENSE) · [CC BY 4.0 for mathematical text and figures](paper/CC-BY-4.0.txt)
