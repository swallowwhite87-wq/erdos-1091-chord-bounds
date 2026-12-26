# Four-critical graphs with at most four chords in every odd cycle

[中文说明](README.zh-CN.md) · [Combined paper · PDF](paper/OddCycles.pdf) · [Part I · Lean proof](Wheel1091.lean) · [Reproduce the checks](verification/README.md)

**Pengxiang Bai + GPT**

Research draft for review · 27 December 2026

| Part | Result | Verification |
| --- | --- | --- |
| I · pp. 1–2 | A family with at most four chords on odd cycles | [Lean 4.28.0](Wheel1091.lean), rim length $n\ge5$ odd |
| II · pp. 3–5 | A lower bound and equality classification with at most one high vertex | Mathematical proof and [finite checks](verification/part2/README.md). **Lean formalisation is planned for a future update.** |

## Part I · Diamond expansions

Start with an odd wheel and replace every spoke by a diamond and a single edge. The resulting graphs are arbitrarily large, require four colours, and become 3-colourable after deleting any edge. The maximum number of chords on a cycle depends on its parity.

| For every odd rim length $n \ge 5$ | Maximum number of chords | Length of a witness |
| --- | ---: | ---: |
| Odd cycles | **4** | $9$ |
| All cycles | **5** | $n+7$ (even) |

![Two cycles in the same graph with rim length five. The nine-cycle on the left has four dashed chords. The twelve-cycle on the right has five.](figures/extremal-cycles.png)

The two cycles use the same paths through the diamonds. Taking the long way around the rim adds one chord, the unused edge joining the two ends of the rim path. Reaching five chords forces this choice and gives even length.

### Construction and scope

Take a cycle on $x_0,\ldots,x_{n-1}$ and a hub $v$. At each index $i$, introduce fresh vertices $a_i,b_i,y_i$ and add the edges

$$
va_i,\quad vb_i,\quad a_i b_i,\quad a_i y_i,\quad b_i y_i,\quad y_i x_i.
$$

The graph has $4n+1$ vertices, $7n$ edges and no $K_4$. Every proper subgraph is 2-degenerate. The two maxima above are exact **within this family**.

[Alexeev et al., Theorem 4.1](https://arxiv.org/abs/2604.06609) already answered the second part of [Erdős Problem #1091](https://www.erdosproblems.com/1091) negatively, with a uniform bound of 10. Our family gives $g_4(8s+5)\le 4$ for $s\ge 2$ in the notation of [Chen and Ning](https://arxiv.org/abs/2607.15501). The two constructions have different orders. We make no claim about the optimal constant across all families.

## Part II · When four chords are unavoidable

Call a vertex *high* if its degree is at least four. Let $M(G)$ be the maximum number of chords on any odd cycle of $G$.

**Theorem 2.** If $G$ is 4-critical, has at least 11 vertices and has at most one high vertex, then $M(G)\ge4$. Equality holds precisely for the diamond expansions of odd wheels from Part I, now also allowing the triangular rim ($n=3$). Thus the equality graphs have order $4n+1$ and are unique up to isomorphism at each admissible order.

The proof deletes the hub and reduces the remaining graph to a tree of odd cycles. Two leaves force four chords. Equality forces a star with a triangle at each leaf and a bridge at every vertex of the central cycle.

An arbitrarily large family with at most three chords per odd cycle would therefore need at least two high vertices in every member of order 11 or more. The general case is unresolved in this paper.

[Classification proof in Chinese](docs/classification.zh-CN.md) · [Computational evidence](verification/part2/README.md) · [Additional local obstruction in Chinese](docs/obstruction.zh-CN.md)

## Verify locally

Install the version in [lean-toolchain](lean-toolchain). From the repository root, run the following with Python 3.12 and Lean available on your path.

~~~sh
python verification/verify_lean.py
~~~

For **Part I only**, the script compiles a fresh copy, checks the reported axioms and runs `leanchecker --fresh`. The [verification guide](verification/README.md) also covers a Python-only enumeration and a separate Z3 search. For Part II, see the [reproduction commands](verification/part2/README.md). The [workflow](.github/workflows/verify.yml) checks both parts in separately labelled jobs.

## Review and attribution

The [manuscript](paper/OddCycles.tex) is a working draft. No priority or global optimality claim is made. References to earlier constructions, especially in the literature on wheel morasses and chord bounds, are welcome in Issues. See [related work](docs/related-work.md) for the precise comparison.

Pengxiang Bai set the goal of improving a bound, asked whether three chords suffice, requested the formal and computational checks and maintains this repository. GPT, an AI system, proposed the construction, developed the arguments, produced the Lean and Python code and drafted the note. The checks use different methods. Independent human review is still welcome.

**Repository maintainer** · Pengxiang Bai  
**Citation** · [Draft and software metadata](CITATION.cff)  
**Licensing** · [Apache-2.0](LICENSE) for code and Lean proofs · [CC BY 4.0](paper/CC-BY-4.0.txt) for the paper and figures. See [scope and attribution](LICENSING.md).
