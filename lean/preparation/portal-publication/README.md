# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Bonin’s Conjecture 1 on positivity in the rooted shadow Markoff tree

## Original statement

    Let $(\alpha,\beta,\gamma)\in\mathbb{N}^3$ be distinct from $(0,0,0)$, with $0\in\mathbb{N}$. Start the shadow Markoff tree at $(1,\alpha,1,\beta,1,\gamma)$. Take the mandatory right move and then the mandatory left move. After that, allow every finite word in the two moves, including the empty word.
    
    Prove that all six entries of every node, including the root and the nodes reached by the two mandatory moves, belong to $\mathbb{N}$ if and only if $\gamma>0$ and the point $(\alpha/\gamma,\beta/\gamma)$ lies in the rational convex hull of $(0,0)$, $(1/2,0)$, $(1,1)$, and $(0,2)$. These are the projective vertices $(0:0:1)$, $(1:0:2)$, $(1:1:1)$, and $(0:2:1)$ in the chart $\gamma=1$.

## Source or original work

    Nathan Bonin, Conditions of Positivity on a Shadow Markoff Tree, Journal of Integer Sequences 27 (2024), Article 24.8.3. The cited text is arXiv:2403.07668v2 (24 January 2025). §1, p. 3, Equation (8) and Conjecture 1. Equations (5)–(7) are on p. 2. The rooted order is in §2, p. 4, and the path definition is in §5, p. 9.

## Definitions and assumptions

    Write a node as $(a,x,b,y,c,z)$, recording each ordinary coordinate next to its shadow. The left move mutates the second pair and gives
    $$
    (a,x,c,z,u,(-uy+2ax+2cz)/b),\qquad u=(a^2+c^2)/b.
    $$
    The right move mutates the first pair and gives
    $$
    (c,z,b,y,v,(-vx+2by+2cz)/a),\qquad v=(b^2+c^2)/a.
    $$
    All operations in these formulas take place in $\mathbb{Q}$. Each move includes the reordering shown in the formula.
