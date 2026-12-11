# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Gy’s elementary symmetric polynomial inequality for positive log-concave sequences

## Original statement

    For the sequence in the assumptions, let $X_m=(x_1,\ldots,x_m)$ for $m\ge 0$, with $X_0$ the empty tuple. For each positive integer $d$, the degree-$d$ elementary symmetric polynomial on this prefix is
    $$
    e_d(X_m)=\sum_{1\le i_1<\cdots<i_d\le m} x_{i_1}\cdots x_{i_d}.
    $$
    Use the convention $e_0(X_m)=1$ and take an empty sum to be zero.
    
    Prove that for every such sequence and every triple of integers $1\le j\le p\le n$,
    $$
    \frac{e_{n-p}(X_n)e_{p-j}(X_p)}
         {e_{n-p}(X_{n-1})e_{p-j}(X_{p-1})}
    \ge
    \frac{e_{n-j}(X_n)}{e_{n-j}(X_{n-1})}.
    $$

## Source or original work

    René Gy, On Certain Products of Three Stirling Numbers, Integers 26 (2026), article A108. The first inequality of Conjecture 3.1 on page 6 of Section 3.

## Definitions and assumptions

    Let $(x_k)_{k\ge1}$ be any sequence of positive real numbers. Assume $x_k^2\ge x_{k-1}x_{k+1}$ for every integer $k\ge2$. The integers $n,p,j$ satisfy $1\le j\le p\le n$.
