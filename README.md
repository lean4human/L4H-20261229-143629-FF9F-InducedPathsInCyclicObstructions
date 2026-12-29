# A sharper induced-path bound for the cyclic obstruction graphs

## Original statement

For every odd integer $q \ge 3$ and every integer $p \ge 1$, the graph $G_{q,p}$ has no induced subgraph isomorphic to the path on $3q-2$ vertices.

## Source or original work

Jan Goedgebeur, Jorik Jooken, Karolina Okrasa, Paweł Rzążewski and Oliver Schaudt posed this conjecture in their April 2024 preprint and retained it in the second arXiv edition.

## Definitions and assumptions

Let the vertices of $G_{q,p}$ be the integers from $0$ to $qp-3$ inclusive. For two distinct vertices, put $d=|i-j|$. They are adjacent exactly when $d=1$, $d=qp-3$, or $d\bmod q=q-1$. The subgraph on the selected vertices retains every edge between those vertices.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Section 6.4. Longest induced paths in the obstruction graphs

https://arxiv.org/pdf/2404.11704v2

Paper 6b33b75fb55dd6c01cbbfe2a / 8 / longest-induced-paths

SHA-256: 27454dbd6397bdf17bc4093bf9961ebf7a2ef0f884acd19af75d1076668cdae6

PDF page 23, Section 6.4, Conjecture 6.7

Let $q \ge 3$ be odd. For every $p \ge 1$, the graph $G_{q,p}$ is $P_{3q-2}$-free.
