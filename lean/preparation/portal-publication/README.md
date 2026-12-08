# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Notik’s question on shortest real Golomb rulers with eight, nine, and ten marks

## Original statement

    For each $n\in\{8,9,10\}$, is the set of all shortest normalized real $1$-separated rulers with $n$ marks exactly the set of all optimal normalized integer Golomb rulers with $n$ marks, viewed as real tuples? Thus each shortest real ruler must be an optimal integer ruler, and each optimal integer ruler must be a shortest real ruler.

## Source or original work

    Esther Notik, Golomb rulers with real marks: the real and integer optima agree up to ten marks, arXiv:2611.22656v1 (2026), DOI 10.48550/arXiv.2611.22656. §10, third bullet (“Uniqueness for n = 8, 9, 10”), printed p. 8, PDF page 8. Definitions are on p. 1, and Theorem 1 is on p. 3.

## Definitions and assumptions

    Write the ordered marks as $0=x_1<x_2<\cdots<x_n$ and put $d_{ij}=x_j-x_i$ for $i<j$. For a real $1$-separated ruler, require $d_{ij}\ge 1$ for every $i<j$ and $|d_{ij}-d_{kl}|\ge 1$ whenever $i<j$, $k<l$, and $(i,j)\ne(k,l)$. For an integer Golomb ruler the marks are integers and the $d_{ij}$ are pairwise distinct. In each class the length is $x_n$, and a ruler is shortest if its length is at most that of every ruler in that class with $n$ marks. The reflected ruler has ordered marks $x_n-x_{n+1-i}$ for $1\le i\le n$ and is included as a tuple in its own right.
