---
id: dev.grp.products.product-universal-property.in-and-out
title: What does a product receive, and what does it send?
status: draft
commission: in-and-out in docs/proposals/levels/designs/direct.yaml
purpose: >-
  For a reader who knows direct products and homomorphisms: how homomorphisms into and out of a product are made from
  homomorphisms of the factors, where a condition is needed, and why the projections determine the product.
raised: 2026-12-27
assumes:
  - {atom: grp.products.direct-product, capability: apply}
  - {atom: grp.homs.homomorphism, capability: apply}
  - {atom: grp.homs.kernel-normal, capability: read}
---

Take the group $S_3$ of the permutations of $1, 2, 3$, and take the identity map of $S_3$ twice. From these two maps one gets at once a homomorphism from $S_3$ to the group $S_3 \times S_3$ of all pairs, namely $g \mapsto (g, g)$.

Now turn the arrows round. Is there a homomorphism $\varphi$ from $S_3 \times S_3$ to $S_3$ that is the identity [on each of the two factors][^two]? That is, $\varphi(g, e) = g$ and $\varphi(e, h) = h$ for all $g$ and $h$.

[^two]: ![two]
  To go to the right means to multiply by $(g, e)$, to go up means to multiply by $(e, h)$. In the product it does not matter whether one goes first to the right and then up, or first up and then to the right. Both ways end at $(g, h)$.

:::pause no
Is there such a homomorphism? Try it with $g = (1\,2)$ and $h = (1\,3)$. Products of permutations are read from right to left.
+++
In the product $(g, e)(e, h) = (g, h) = (e, h)(g, e)$. So $\varphi(g, h)$ would have to be $gh$ and also $hg$. But $(1\,2)(1\,3) = (1\,3\,2)$ and $(1\,3)(1\,2) = (1\,2\,3)$. So there is no such homomorphism.
:::

Say that a group *receives* the homomorphisms that go into it, and *sends* those that go out of it. A product seems to be more particular about what it sends than about what it receives. Let us see what each side asks for.

:::write guess short | A guess
You have a homomorphism $\alpha$ from $G$ to $K$ and a homomorphism $\beta$ from $H$ to $K$. What must be true of them, so that together they give a homomorphism from $G \times H$ to $K$?
:::

## What it receives

A map into $G \times H$ gives for each element a pair. So it consists of two maps, one into $G$ and one into $H$. The map is a homomorphism exactly when both entries are, because pairs are multiplied entry by entry. So [two homomorphisms make one][^into].

[^into]: ![into]
  From $\alpha$ and $\beta$ one gets $\varphi$. Going down and then to the side is the same as going to the side at once.

:::atom grp.products.product-universal-property | Homomorphisms into a product
Let $p_1(g, h) = g$ and $p_2(g, h) = h$ be the projections of $G \times H$ to $G$ and to $H$. For every group $K$ and all homomorphisms $\alpha : K \to G$ and $\beta : K \to H$ there is exactly one homomorphism $\varphi : K \to G \times H$ with $p_1 \circ \varphi = \alpha$ and $p_2 \circ \varphi = \beta$. It is $\varphi(k) = (\alpha(k), \beta(k))$.

This property determines the group $G \times H$ together with its projections, up to an isomorphism that respects the projections.
:::

:::aloud
$p_1 \circ \varphi = \alpha$ | p one after phi is alpha
$\varphi : K \to G \times H$ | phi from K to G times H
:::

So to count homomorphisms into a product, multiply.

:::pause
How many elements $x$ of $S_3 \times S_3$ satisfy $x^2 = e$? Count homomorphisms from the group $C_2$ with two elements.
+++
A homomorphism from $C_2$ to a group is given by the image $x$ of the generator, and any $x$ with $x^2 = e$ will do. In $S_3$ there are four such elements, $e$ and the three transpositions. So there are four homomorphisms from $C_2$ to $S_3$, and $4 \cdot 4 = 16$ to $S_3 \times S_3$. There are $16$ such elements.
:::

::drills entries

## Why the projections are enough

The last sentence of the statement is worth a proof. Suppose that somebody shows us a group $P$ with two homomorphisms $q_1 : P \to G$ and $q_2 : P \to H$. We do not know what its elements are. We know only that for all $\alpha : K \to G$ and $\beta : K \to H$ there is exactly one homomorphism $\psi : K \to P$ with $q_1 \circ \psi = \alpha$ and $q_2 \circ \psi = \beta$. Then $P$ is isomorphic to $G \times H$, and the isomorphism carries $q_1$ and $q_2$ to the projections.

For we can use the property of [each of the two groups on the other one][^mutual].

[^mutual]: ![mutual]
  $P$ and $G \times H$ both have maps to $G$ and to $H$. Each of the two groups receives the maps of the other one.

- $G \times H$ receives $q_1$ and $q_2$. This gives a homomorphism $\theta : P \to G \times H$ with $p_i \circ \theta = q_i$.
- $P$ receives $p_1$ and $p_2$. This gives a homomorphism $\eta : G \times H \to P$ with $q_i \circ \eta = p_i$.

:::pause
Show that $\eta \circ \theta$ is the identity of $P$. Which half of the property do you need, that there is a homomorphism, or that there is only one?
+++
We have $q_i \circ (\eta \circ \theta) = p_i \circ \theta = q_i$ for $i = 1, 2$. The identity of $P$ has the same property: $q_i \circ \mathrm{id} = q_i$. There is only one homomorphism $\psi : P \to P$ with $q_1 \circ \psi = q_1$ and $q_2 \circ \psi = q_2$. So the two are equal. In the same way $\theta \circ \eta$ is the identity of $G \times H$.
:::

No element of $P$ was mentioned. So one could take the property as the definition of a product. This is what one does in settings where there are no elements to form pairs from. The set of pairs is one way to build a group with this property, and whatever else has the property is isomorphic to it.

::drills known-by-maps

## What it sends

Let $\varphi : G \times H \to K$ be a homomorphism. Put $\alpha(g) = \varphi(g, e)$ and $\beta(h) = \varphi(e, h)$. As $(g, h) = (g, e)(e, h)$, we have $\varphi(g, h) = \alpha(g)\beta(h)$. So $\varphi$ is known when $\alpha$ and $\beta$ are known. But they are not free. The elements $(g, e)$ and $(e, h)$ commute, and so their images must commute.

:::atom grp.products.homs-out-of-product | Homomorphisms out of a product
Let $\alpha : G \to K$ and $\beta : H \to K$ be homomorphisms. There is a homomorphism $\varphi : G \times H \to K$ with $\varphi(g, e) = \alpha(g)$ and $\varphi(e, h) = \beta(h)$ exactly when

$$\alpha(g)\beta(h) = \beta(h)\alpha(g) \quad \text{for all } g \in G,\ h \in H .$$

Then $\varphi$ is the only one, and $\varphi(g, h) = \alpha(g)\beta(h)$.
:::

:::atom grp.products.homs-out-of-product.proof-restrict-to-factors | Move one factor past another
We have seen that the condition is necessary, and that $\varphi(g, h)$ can only be $\alpha(g)\beta(h)$. Suppose now that the images commute, and define $\varphi$ in this way. Then

$$\varphi(gg', hh') = \alpha(g)\alpha(g')\,\beta(h)\beta(h')$$

and

$$\varphi(g, h)\,\varphi(g', h') = \alpha(g)\beta(h)\,\alpha(g')\beta(h') .$$

The two agree because $\alpha(g')$ and $\beta(h)$ commute. Also $\varphi(g, e) = \alpha(g)\beta(e) = \alpha(g)$, and in the same way $\varphi(e, h) = \beta(h)$.
:::

:::recall guess
Was this your condition, or did you ask for more, or for less?
:::

If $K$ is abelian, the condition always holds. Then the product sends as freely as it receives.

:::atom grp.products.eg-hom-counts-of-cyclic-products | Counting with cyclic groups
There are $\gcd(m, k)$ homomorphisms from $C_m$ to $C_k$: the generator can go to any $x$ whose order divides $m$. The order of $x$ also divides $k$. So it divides $\gcd(m, k)$, and these $x$ form the only subgroup of $C_k$ with $\gcd(m, k)$ elements. So there are

$$\gcd(m, k) \cdot \gcd(n, k)$$

homomorphisms from $C_m \times C_n$ to $C_k$. For instance there are $4 \cdot 2 = 8$ from $C_4 \times C_6$ to $C_8$.
:::

:::atom grp.products.false-homs-out-are-pairs | Without the condition
*"Any two homomorphisms $G \to K$ and $H \to K$ come from a homomorphism $G \times H \to K$."*

This fails even for the group $C_2 \times C_2$. Send the generator of the first factor to $(1\,2)$ and that of the second to $(1\,3)$, in $S_3$. Write the group with addition, so that these generators are $(1, 0)$ and $(0, 1)$. Their sum $(1, 1)$ has order two. But it would have to go to $(1\,2)(1\,3)$, which has order three. The image of an element of order two has order one or two.
:::

::live grp-products/joined

::drills sending

:::pause
For which groups $G$ is there a homomorphism $G \times G \to G$ that is the identity on both factors?
+++
The images of the two factors are both all of $G$. So every element of $G$ must commute with every other. This holds exactly for the abelian groups. Then the homomorphism is $(g, h) \mapsto gh$. So the multiplication of a group is itself a homomorphism exactly when the group is abelian.
:::

In $S_3$ [half of all pairs][^commuting] commute. For a homomorphism to $S_3$ that is the identity on both factors, all would have to.

[^commuting]: ![commuting]
  A dark circle stands for a pair in $S_3 \times S_3$ whose two entries commute. The columns have the same order as the rows.

## Which elements commute with everything

The centre $Z(G)$ consists of the elements that commute with all elements of $G$. A pair commutes with all pairs exactly when each entry commutes with everything in its own group.

:::atom grp.products.product-centre-coordinatewise | The centre of a product
For all groups $G$ and $H$

$$Z(G \times H) = Z(G) \times Z(H) .$$
:::

For $(a, b)(g, h) = (g, h)(a, b)$ says that $ag = ga$ and $bh = hb$, and $g$ and $h$ can be chosen freely. So $G \times H$ is abelian exactly when $G$ and $H$ are.

A subgroup $N$ of a group is *normal* if $xNx^{-1} = N$ for every element $x$. In a product one can try this with pairs in which one entry is $e$.

::drills one-entry

## What to take with you

- To define a homomorphism into a product, give a homomorphism for each entry. No condition links the two.
- To define a homomorphism out of a product, give a homomorphism on each factor, and check that the images commute.
- To show that a map is the identity, find a property that both the map and the identity have and that only one map can have.
- When a construction works in one direction, turn all arrows round and ask what is missing.

:::write whole-proof proof | The theorem from memory
Let $\alpha : G \to K$ and $\beta : H \to K$ be homomorphisms.

(a) Suppose that there is a homomorphism $\varphi : G \times H \to K$ with $\varphi(g, e) = \alpha(g)$ and $\varphi(e, h) = \beta(h)$ for all $g$ and $h$. Prove that every $\alpha(g)$ commutes with every $\beta(h)$, and that $\varphi$ is the only one.

(b) Suppose that every $\alpha(g)$ commutes with every $\beta(h)$. Prove that there is such a $\varphi$.
:::

## Problems

In the first problem $\operatorname{sgn}$ is $0$ for even and $1$ for odd permutations. A group is *simple* if it has more than one element and no normal subgroup except $\lbrace e \rbrace$ and itself. In $G \times 1$ and $1 \times H$ the $1$ stands for the subgroup $\lbrace e \rbrace$.

::problem x.grp.products.homs-and-automorphisms-of-products.02

::problem x.grp.products.direct-product.11

::problem x.grp.products.homs-and-automorphisms-of-products.13
