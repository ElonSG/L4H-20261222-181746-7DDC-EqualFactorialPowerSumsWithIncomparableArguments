# Can disjoint sets of factorial powers with incomparable indices have equal sums?

## Original statement

Do there exist disjoint nonempty finite sets $A,K$ of positive integers and positive integer exponents $d_a$ for $a\in A$ and $\ell_k$ for $k\in K$ such that for any distinct $x,y\in A\cup K$ one has $x\nmid y$ and $y\nmid x$, and $$\sum_{a\in A}(a!)^{d_a}=\sum_{k\in K}(k!)^{\ell_k}\,?$$

## Source or original work

Hidden-246 posed the question on MathOverflow. Revision 1 specifies positive exponents. Revision 9 gives the displayed equation. Saša Novaković studies related equations with two parameters and prescribed exponents.

## Definitions and assumptions

The nondivisibility condition concerns the arguments of the factorials, within each set and across the two sets. Each argument occurs once. Exponents may repeat. Revision 1 explicitly requires positive exponents and fixes that convention for $\mathbb N$ in revision 9.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Factorial power-sum equation with no divisibility relations

https://api.stackexchange.com/2.3/revisions/667C616D-C8CF-405A-BE54-C2151D80C486?site=mathoverflow&filter=%21X%2Ae7ZtwXGmYxmriqOsSXO

Paper 6b2aa799e3a24feb00048109 / 3 / root

SHA-256: a73b9eb25b89149b1a87fba4602e031ca04324f0d87eba7a27475f075c377c7a

MathOverflow 510636, revision 9, first paragraph including the displayed equality

Let $A={a_1,\ldots,a_c}\subset\mathbb{N}$ and $K={k_1,\ldots,k_m}\subset\mathbb{N}$ be nonempty finite sets such that $A\cap K=\varnothing$. Assume that for all distinct $x,y\in A\cup K$, we have $x\nmid y$ and $y\nmid x$.
Let $d_1,\ldots,d_c,\ell_1,\ldots,\ell_m\in\mathbb{N}$.
Is it possible that
$$\sum_{i=1}^{c}(a_i!)^{d_i}=\sum_{j=1}^{m}(k_j!)^{\ell_j}$$
holds under these conditions?
