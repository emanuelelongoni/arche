---
id: dev.grp.products.aut-of-product-factorwise.more-than-pairs
title: What are the symmetries of a product?
status: draft
commission: symmetries in docs/proposals/levels/designs/direct.yaml
purpose: >-
  For a reader who knows how homomorphisms into and out of a product are made: which automorphisms a product has beside
  those of its factors, when there are no others, and how to write and count them as matrices.
raised: 2026-12-27
assumes:
  - {atom: grp.products.homs-out-of-product, capability: apply}
  - {atom: grp.products.product-universal-property, capability: apply}
  - {atom: grp.homs.automorphism-group, capability: apply}
  - {atom: grp.homs.aut-of-s3, capability: read}
---

An *automorphism* of a group is an isomorphism from the group to itself, a symmetry of its multiplication. A group with two elements has only one, the identity. How many has the product of two such groups?

Let $C_2 \times C_2$ consist of $0 = (0, 0)$, $a = (1, 0)$, $b = (0, 1)$ and $a + b = (1, 1)$. The sum of any two of the last three is the third, and twice each of them is $0$. So [every permutation of these three][^three] is an automorphism, if $0$ stays in place. There are six.

[^three]: ![three]
  The three elements of order two in $C_2 \times C_2$. The sum of any two is the third, so addition does not tell them apart.

Only one of the six comes from automorphisms of the factors. Where do the others come from?

:::write guess short | A guess
Take any two groups $G$ and $H$. What can an automorphism of $G \times H$ do that does not come from automorphisms of $G$ and of $H$? Name all the ways that you can think of.
:::

## Those that keep the factors

If $\alpha$ is an automorphism of $G$ and $\beta$ one of $H$, then $(g, h) \mapsto (\alpha(g), \beta(h))$ is an automorphism of $G \times H$. It carries each of the two factors to itself. For short write $G$ also for the subgroup of all $(g, e)$ and $H$ for that of all $(e, h)$.

:::atom grp.products.aut-of-product-factorwise | Automorphisms that keep both factors
The automorphisms $(g, h) \mapsto (\alpha(g), \beta(h))$ form a subgroup of $\operatorname{Aut}(G \times H)$ that is isomorphic to $\operatorname{Aut}(G) \times \operatorname{Aut}(H)$. It consists of those automorphisms that carry $G$ into $G$ and $H$ into $H$.
:::

:::aloud
$\operatorname{Aut}(G)$ | the automorphisms of G, or Aut G
$(\alpha(g), \beta(h))$ | the pair alpha of g, beta of h
$Z(G)$ | the centre of G
:::

To see this, let $\varphi$ carry $G$ into $G$ and $H$ into $H$. Then $\varphi(g, e) = (\alpha(g), e)$ and $\varphi(e, h) = (e, \beta(h))$ with homomorphisms $\alpha$ and $\beta$, and $\varphi(g, h) = (\alpha(g), \beta(h))$. As $\varphi$ is bijective, $\alpha$ and $\beta$ are bijective too.

So if every automorphism must carry each factor into itself, there are no others. This is so when each factor can be described by the multiplication of the product alone.

:::pause
Let $G$ have $4$ elements and $H$ have $9$. Describe the elements of $G$ in $G \times H$ by an equation for $x$ in which only the multiplication of the product occurs.
+++
They are the elements $x$ with $x^4 = e$. For $(g, h)^4 = (g^4, h^4) = (e, h^4)$. If $h^4 = e$, the order of $h$ divides $4$ and $9$, so $h = e$. An automorphism carries solutions of $x^4 = e$ to solutions. So it carries $G$ to $G$. In the same way $H$ consists of the solutions of $x^9 = e$.
:::

:::atom grp.products.aut-of-coprime-product | Orders without a common divisor
Let $G$ and $H$ be finite groups whose orders have no common divisor except $1$. Then $\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$.
:::

:::atom grp.products.aut-of-coprime-product.proof-torsion-parts-are-characteristic | An equation for each factor
This is the argument with $4$ and $9$. For $n = |G|$, the group $G$ consists of all $x$ with $x^n = e$, and every automorphism carries it to itself. The same holds for $H$, with $|H|$ in place of $n$.
:::

For instance $C_2 \times C_3$ has $1 \cdot 2 = 2$ automorphisms. The group is cyclic with six elements, and they are $x \mapsto x$ and $x \mapsto -x$.

::drills factors

## Shears

In $C_2 \times C_2$ there is the automorphism that keeps $a$ and sends $b$ to $a + b$. As a formula: $(x, y) \mapsto (x + y, y)$. The second entry stays, and it pushes the first one. Can this be done in other products?

:::pause
Let $f : H \to G$ be a homomorphism. When is $(g, h) \mapsto (g\,f(h), h)$ a homomorphism?
+++
The elements $(g, e)$ go to $(g, e)$, and the elements $(e, h)$ go to $(f(h), h)$. The images must commute: $(g, e)(f(h), h) = (f(h), h)(g, e)$ for all $g$ and $h$. So every $f(h)$ must commute with every $g$. In other words, $f$ must go into the centre $Z(G)$ of $G$.

This is also enough. For then $gg'f(h)f(h') = g\,f(h) \cdot g'f(h')$.
:::

:::atom grp.products.central-automorphisms-of-product | A shear for each homomorphism into the centre
Let $f : H \to Z(G)$ be a homomorphism. Then

$$(g, h) \mapsto (g\,f(h),\ h)$$

is an automorphism of $G \times H$. We call it a *shear*. It leaves the elements of $G$ in place and carries $H$ to the set of all $(f(h), h)$. So it keeps both factors only if $f$ is trivial. In the same way a homomorphism $k : G \to Z(H)$ gives the automorphism $(g, h) \mapsto (g, k(g)h)$.
:::

To undo it, use $h \mapsto f(h)^{-1}$ instead of $f$. This is a homomorphism too, because the centre is abelian.

::drills shears

:::pause yes
Has $S_3 \times C_2$ a shear that is not the identity? Which homomorphism does it come from?
+++
The centre of $S_3$ has only one element. But all of $C_2$ is its centre, and there is a homomorphism from $S_3$ onto $C_2$: it tells whether a permutation is even or odd.
:::

:::atom grp.products.eg-aut-of-s3-times-c2 | The symmetries of $S_3 \times C_2$
The centre of $S_3$ is trivial, so $C_2$ cannot push $S_3$. But the centre of $C_2$ is $C_2$, and the sign is a homomorphism from $S_3$ to it. This gives [the shear][^shear]

$$\psi(g, c) = (g,\ c + \operatorname{sgn} g) ,$$

where the sign is $0$ for even and $1$ for odd permutations. An automorphism of $S_3$ permutes the three transpositions, and these generate $S_3$. So $S_3$ has at most six automorphisms. The conjugations with its elements are six different ones, since the centre is trivial. With $\psi$ one gets twelve automorphisms, and there are no others.
:::

[^shear]: ![shear]
  The twelve elements of $S_3 \times C_2$, the even permutations at the left and the odd ones at the right. The shear exchanges the two rows at the odd ones. The dark elements form the factor $S_3$, the framed ones its image.

Why are there no others? An automorphism carries the centre, which is the factor $C_2$, to itself. It carries the factor $S_3$ to a subgroup $T$ that is isomorphic to $S_3$ and meets the centre only in the identity. Two elements of $T$ with the same first entry differ by an element of the centre, so they are equal. As $T$ has six elements, it contains for each $g$ exactly one $(g, f(g))$, and $f$ is a homomorphism from $S_3$ to $C_2$. There are only two, the trivial one and the sign. So $T$ is $S_3$, or $\psi$ carries it back to $S_3$. In both cases six automorphisms are possible, those that come from $S_3$, with $\psi$ after them in the second case. This makes $6 + 6 = 12$.

## Exchanges

If $G = H$, one can also exchange the two entries. This needs no homomorphism into a centre. If $G$ and $H$ are only partly alike, one can exchange the parts that are, for instance the two groups $S_3$ in $(S_3 \times C_5) \times (S_3 \times C_7)$.

:::atom grp.products.false-centreless-product-aut | If the centres are trivial
*"If $G$ and $H$ have trivial centres, then $\operatorname{Aut}(G \times H) \cong \operatorname{Aut}(G) \times \operatorname{Aut}(H)$."*

The only shear is then the identity. But for $G = H = S_3$ there is the exchange $(g, h) \mapsto (h, g)$. The group $\operatorname{Aut}(S_3) \times \operatorname{Aut}(S_3)$ has $36$ elements, and $\operatorname{Aut}(S_3 \times S_3)$ has $72$, as a problem below shows.
:::

:::atom grp.products.aut-of-power | Several equal factors
Let $G$ be a group that is not abelian and has no normal subgroup except $\lbrace e \rbrace$ and $G$. Then every automorphism of $G^n = G \times \cdots \times G$ permutes the $n$ entries and applies an automorphism of $G$ to each, which may be different ones. If $G$ is finite, there are $|\operatorname{Aut}(G)|^n \cdot n!$ of them.
:::

For $n = 2$ one can see this quickly, if one knows the normal subgroups of $G \times G$. There are only four: the trivial one, the two factors, and the whole group. So an automorphism either keeps both factors or exchanges them. For larger $n$ it is known that every normal subgroup of $G^n$ is the product of some of the factors. So the factors are the smallest normal subgroups except the trivial one, and an automorphism permutes them. If one undoes the permutation, every factor is carried to itself.

For other groups this list need not be complete. It names what one should look for first.

:::recall guess
Had you thought of shears and of exchanges? Did you name something else?
:::

::drills nothing-else

## Abelian factors: matrices

If $G$ and $H$ are abelian, everything commutes. Then every homomorphism from one factor to the other gives a shear, in both directions. We call them $A$ and $B$ and write them with addition. A homomorphism out of $A \times B$ is a pair of homomorphisms, one from $A$ and one from $B$. A homomorphism into $A \times B$ is also a pair. So a homomorphism from $A \times B$ to itself consists of [four][^four].

[^four]: ![four]
  A homomorphism from $A \times B$ (left) to $A \times B$ (right). The two arrows that end at the same group are added.

:::atom grp.products.endomorphisms-as-matrices | Four homomorphisms in a square
Let $A$ and $B$ be abelian groups. Every homomorphism $\varphi$ from $A \times B$ to itself has the form

$$\varphi(a, b) = \big( f_{11}(a) + f_{12}(b),\ f_{21}(a) + f_{22}(b) \big)$$

with homomorphisms $f_{11} : A \to A$, $f_{12} : B \to A$, $f_{21} : A \to B$ and $f_{22} : B \to B$. Any four will do, and $\varphi$ determines them. Write them as a matrix $(f_{ij})$, with $f_{11}$ and $f_{12}$ in the first row. If $\psi$ has the matrix $(g_{ij})$, then $\psi \circ \varphi$ has the product $(g_{ij})(f_{ij})$, where to multiply two entries means to compose them.
:::

:::atom grp.products.endomorphisms-as-matrices.proof-both-universal-properties | In and out
To give $\varphi$ is to give its two entries, homomorphisms from $A \times B$ to $A$ and to $B$. Each of these is a pair of homomorphisms from $A$ and from $B$, and there is no condition, since the groups are abelian. This makes four.

Let $\psi$ have the matrix $(g_{ij})$. The first entry of $\psi(\varphi(a, b))$ is

$$g_{11}\big(f_{11}(a) + f_{12}(b)\big) + g_{12}\big(f_{21}(a) + f_{22}(b)\big) .$$

The part that depends on $a$ is $(g_{11}f_{11} + g_{12}f_{21})(a)$. This is the rule for the first entry of a product of matrices. The other three are found in the same way.
:::

:::atom grp.products.pair-klein-and-c2-c3 | Two products compared
A homomorphism is an automorphism exactly when its matrix has an inverse. For $C_2 \times C_2$ each of the four places can hold $0$, the trivial homomorphism, or $1$, the identity. The matrices with an inverse are

$$\begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix},\ \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix},\ \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix},\ \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix},\ \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix},\ \begin{pmatrix} 0 & 1 \\ 1 & 1 \end{pmatrix} .$$

For $C_2 \times C_3$ the two places off the diagonal can hold only $0$, since there is no homomorphism between $C_2$ and $C_3$ except the trivial one.
:::

:::pause
Which of the six matrices, besides the identity, are shears, and which one is the exchange?
+++
The second is the exchange, the third and the fourth are shears. The last two are products of these: they move $a$, $b$ and $a + b$ round in a circle.
:::

:::atom grp.products.eg-aut-of-c4-times-c2 | The symmetries of $C_4 \times C_2$
The four places hold

- a homomorphism $C_4 \to C_4$, multiplication by $u = 0, 1, 2, 3$;
- a homomorphism $C_2 \to C_4$, sending $1$ to $0$ or to $2$;
- a homomorphism $C_4 \to C_2$, sending $1$ to $0$ or to $1$;
- a homomorphism $C_2 \to C_2$, sending $1$ to $0$ or to $1$.

There are $32$ matrices. An automorphism is obtained exactly when $u$ is $1$ or $3$ and the last one is the identity. So there are $2 \cdot 2 \cdot 2 = 8$ automorphisms.
:::

:::pause
Explain why $u$ must be odd, and why the last entry must be the identity.
+++
The element $(1, 0)$ goes to $(u, \ldots)$ and must keep its order $4$. An element of $C_4 \times C_2$ has [order $4$][^orders] exactly when its first entry is odd. So $u$ is $1$ or $3$.

The element $(0, 1)$ goes to an element whose first entry is $0$ or $2$. If its second entry were $0$, it would go to $(0, 0)$ or to $(2, 0)$. But $(0, 0)$ is impossible, and $(2, 0)$ is already the image of $(2, 0)$, since twice $(u, \ldots)$ is $(2, 0)$.

Conversely, if both conditions hold, only $(0, 0)$ goes to $(0, 0)$: let $(s, t)$ go to $(0, 0)$. The first entry $us + f_{12}(t)$ is $0$, and $f_{12}(t)$ is even, so $s$ is even. Then the second entry is $f_{21}(s) + t = t$, so $t = 0$, and $us = 0$ gives $s = 0$. So the map is injective, and as the group is finite, it is bijective.
:::

[^orders]: ![orders]
  The elements $(s, t)$ of $C_4 \times C_2$, with $s$ to the right and $t$ upwards. The four of order $4$ are dark. Twice each of them is $(2, 0)$, which has a frame.

::live grp-products/shears

::drills squares

## What to take with you

- To find all automorphisms, look first for something that every automorphism must keep: the centre, the solutions of an equation, the only subgroups of some kind.
- An automorphism that does not keep the factors is often a shear or an exchange, of the factors or of parts of them. For a shear, look for a homomorphism from one factor into the centre of the other.
- For abelian groups, write a homomorphism as a matrix whose entries are homomorphisms. Then count the possible entries first, and ask afterwards which matrices can be inverted.

:::write whole-proof proof | The theorem from memory
Let $f : H \to G$ be a homomorphism.

(a) Prove that $(g, h) \mapsto (g\,f(h), h)$ is a homomorphism from $G \times H$ to itself exactly when every $f(h)$ commutes with every element of $G$.

(b) Prove that it is then an automorphism, and find its inverse. When does it carry the factor $H$ to itself?
:::

## Problems

An *endomorphism* is a homomorphism from a group to itself. The map $(g, h) \mapsto (\alpha(g), \beta(h))$ is written $\alpha \times \beta$, and $G \times 1$, $1 \times H$ are the two factors. The projection to the first entry is $p_1$. For a matrix with the rows $(a, b)$ and $(c, d)$ the determinant is $ad - bc$.

::problem x.grp.products.homs-and-automorphisms-of-products.05

::problem x.grp.products.homs-and-automorphisms-of-products.08

::problem x.grp.products.homs-and-automorphisms-of-products.11
