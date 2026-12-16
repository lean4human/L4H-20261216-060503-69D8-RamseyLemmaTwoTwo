# Bounding out-neighborhood distance by two-step connection weight

## Original statement

Under the weighting cap $1/L$ with $L>0$, if distinct vertices $x,y$ have scores in descending order, their weighted out-neighborhood distance is at most twice the weight of the two-step connections from $x$ to $y$ plus $2/L$.

## Source or original work

Ai, Shi and Yuster state the result and give its context in the cited edition.

## Definitions and assumptions

Vertex sets are finite, and weights and capacities are real-valued. The ordered tournament, capacity, and candidate conditions are those stated at the cited locator.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Subdivided acyclic digraphs have linear oriented Ramsey numbers

https://arxiv.org/pdf/2612.22807v1

File SHA-256: 484dcde89600e6d0ef464a5fce612385cf99e00fb916ecfb420e864c913d3c17

Section 2.1, Lemma 2.2

Let $L>0$ be a real number and let $p$ be a weighting of $T$ such that $p(z)\leq 1/L$ for every $z\in V$. If $x$ and $y$ are two distinct vertices of $T$ with $\sigma_{p}(x)\geq\sigma_{p}(y)$, then $\delta_{p}(x,y)\leq 2p(\Lambda(x,y))+2/L$.
