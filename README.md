# Two recurrences for a triangle with arbitrary integer weights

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

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Property of the family of integer coefficients

https://api.stackexchange.com/2.3/revisions/8456124B-2474-4DC9-B520-3EB3A3721A43?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b30f70a02cdd4afa4a519ec / 3 / root

SHA-256: 4c6970d04669c835b73b7a81bafa0fcd86ccf405844d25c14a36d10702f8fa4b

MathOverflow question 488560, first revision, the opening list and both displays through the repeated diagonal value. Comment 1274033 confirms the triangular range.

Let $f(n)$ be an arbitrary function with integer values.
Let $T(n,k)$ be an integer coefficients such that
$$
T(n,k) = \sum\limits_{j=2}^{n-k+1} f(j) \binom{-k}{j} T(n, k+j-1), \\
T(n,n) = 1.
$$

I conjecture that
$$
T(n,k) = \sum\limits_{j=2}^{n-k+1} f(j) \binom{n}{j} T(n-j+1, k) (-1)^j, \\
T(n,n) = 1.
$$
