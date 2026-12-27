# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two recurrences for a triangle with arbitrary integer weights

## Original statement

    Let $f$ be any integer-valued function on the positive integers. Define $T(n,k)$ for integers $1\le k\le n$ by $T(n,n)=1$ and, when $k<n$,
    $$T(n,k)=\sum_{j=2}^{n-k+1}f(j)\binom{-k}{j}T(n,k+j-1).$$
    Here $\binom{-k}{j}=(-1)^j\binom{k+j-1}{j}$.
    Is it true that for every $1\le k<n$ the same array satisfies
    $$T(n,k)=\sum_{j=2}^{n-k+1} f(j)\binom{n}{j}T(n-j+1,k)(-1)^j.$$

## Source or original work

    user231922 proposed the conjecture and supplied the PARI program. Nulhomologous asked for the index range. The author confirmed that the array is triangular with positive row and column indices.

## Definitions and assumptions

    Both formulas use the same $f$ and the same diagonal $T(n,n)=1$. Values outside $1\le k\le n$ are never needed. The weights may be zero or negative.
