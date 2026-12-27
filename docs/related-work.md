# What is being compared?

The second part of [Erdős Problem #1091](https://www.erdosproblems.com/1091) asks for a growing lower bound on the number of chords in some odd cycle when a 4-chromatic graph has no small 4-chromatic subgraph. A family of arbitrarily large 4-critical graphs with a uniform upper bound rules out such growth.

## Construction

Deleting a spoke $vx_i$ of an odd wheel, deleting $v'y_i$ in a fresh copy of $K_4$, identifying $v'$ with $v$ and joining $x_i$ to $y_i$ is a Hajós join. Apply it once to each spoke. Since $K_4$ itself is an odd wheel, the resulting graphs are wheel morasses. [Aboulker et al., Proposition 3.8](https://arxiv.org/pdf/1505.01616#page=10) already gives 4-criticality for this class. The note proves directly that every proper subgraph of this particular family is 2-degenerate.

## Orders and quantifiers

| Construction | Number of vertices | Upper bound on all cycles | Upper bound on odd cycles |
| --- | --- | ---: | ---: |
| [Alexeev et al., Theorem 4.1](https://arxiv.org/html/2604.06609v1#S4), $m\ge 1$ | $20m+31$ | 10 | 10 implied by the stated bound |
| [Diamond expansion](../paper/OddCycles.pdf), $s\ge 1$ | $8s+5$ | 5 | 4 |

The first orders are congruent to 3 or 7 modulo 8. The second are congruent to 5. This comparison concerns the constants attainable along unbounded families. It leaves the first sequence of orders unchanged.

In [Chen and Ning, §1](https://arxiv.org/pdf/2607.15501#page=3), $g_4(N)$ is the minimum over 4-critical graphs of order $N$ of the maximum chord count on an odd cycle. The examples give $g_4(8s+5)\le 4$. Proposition 1.13 in the same paper guarantees a cycle with at least four chords under its hypotheses, but the cycle may be even.

## The restriction in Theorem 1.2

Theorem 1.2 applies only to graphs of order at least 11 with at most one vertex of degree four or more. It gives a lower bound of four for the maximum chord count on odd cycles within this class and identifies every equality case. The function $g_4$ takes a minimum over all 4-critical graphs at a given order, including graphs outside this class. The theorem therefore does not yield the corresponding unrestricted lower bound.

## Review status

The manuscript is a draft. The family-specific equalities follow from explicit witnesses. Establishing the best uniform constant over every possible family, or priority for this application of Hajós joins, would require further work. We welcome references, including earlier work using the terms *diagonals*, *wheel morasses*, or *critical graphs with one high vertex*.
