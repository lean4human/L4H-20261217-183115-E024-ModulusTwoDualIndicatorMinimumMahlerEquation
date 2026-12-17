# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    The minimum Mahler equation for Ding’s modulus-two dual indicator series

## Original statement

    Prove that the least order of a homogeneous scalar 2-Mahler equation for the fixed series $F(x)=\sum_{n\ge0} b_2(n)x^n$ is five. In $\mathbb{Q}[[x]]$, a relation has order $k$ if it has the form
    
    $$
    \sum_{i=0}^{k} p_i(x) F(x^{2^i})=0,\qquad
    p_i\in\mathbb Q[x],\quad p_k\ne 0.
    $$
    
    Use the following polynomial matrix and row to specify an operator of order five.
    
    $$
    M(t)=\begin{pmatrix}
    1&2t^3&0&2t^3&-2t\\
    1&1&0&t&0\\
    -1&0&1+t+t^2&0&2t+2t^2\\
    0&t&0&0&0\\
    0&t^2&0&t^2&0
    \end{pmatrix},
    \qquad a(t)=(0,t,t,t,2t).
    $$
    
    Form a six-by-five matrix $R(x)$ whose rows are indexed from zero and given by
    
    $$
    R_i(x)=a(x^{2^i})\prod_{j=i}^{4}M(x^{2^j}),\qquad 0\le i\le 5.
    $$
    
    The product is in increasing order of $j$ from left to right and is the identity for $i=5$. Let $R_{\widehat{i}}(x)$ be $R(x)$ with row $i$ deleted, with the other rows in their original order. Set $c_i(x)=(-1)^i\det R_{\widehat{i}}(x)$. Prove that $c_5\ne 0$ and that these coefficients give the equation
    
    $$
    \sum_{i=0}^{5} c_i(x) F(x^{2^i})=0.
    $$

## Source or original work

    Yubo Ding, Reduction and Complexity of Meta-Automatic and Meta-Regular Sequences, arXiv preprint, version two, 2026. Section 13, Question 5, the minimum-equation clause for the modulus-two dual indicator series, page 41. The sequence is defined by equation 11.2 on page 34.

## Definitions and assumptions

    The sequence takes values in $\mathbb{N}_0$, starts at $b_2(0)=0$ and $b_2(1)=1$, and satisfies, for every integer $n\ge1$,
    
    $$
    b_2(2n)=b_2(n),\qquad
    b_2(2n+1)=b_2(n)+b_2\!\left(n+1-(b_2(n)\bmod 2)\right).
    $$
    
    Thus the odd rule adds $b_2(n+1)$ when $b_2(n)$ is even and adds $b_2(n)$ when it is odd. Interpret $F(x^{2^i})$ by formal substitution. The least order is the same over $\mathbb Q(x)$, since one can clear denominators in $\mathbb Q((x))$ without changing the highest nonzero index.
