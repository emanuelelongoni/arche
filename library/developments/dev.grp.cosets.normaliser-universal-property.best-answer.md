---
id: dev.grp.cosets.normaliser-universal-property.best-answer
title: What do centralisers and normalisers hold?
status: draft
commission: centralisers-and-normalisers in docs/proposals/levels/designs/quotient-group.yaml
purpose: >-
  For a reader who knows normal subgroups and kernels: the largest subgroup in which a given subgroup is normal, the
  elements that the subgroup does not notice, what the quotient of the two does, and how to calculate both from
  generators.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.normal-subgroup-equivalences, capability: apply}
  - {atom: grp.cosets.quotient-group, capability: apply}
  - {atom: grp.homs.kernel-normal, capability: apply}
---

Let $s$ be the reflection of a square in one of its diagonals. The subgroup $H = \lbrace e, s \rbrace$ of the group $D_4$ of all eight symmetries is not normal. For if $r$ is a quarter turn, $rsr^{-1}$ is the reflection in the other diagonal.

Suppose that we want $H$ to be normal, and that we are ready to give up a part of $D_4$ for this. So we look for a subgroup $K$ with $H \le K \le D_4$ in which $H$ is normal. We could take $K = H$. But we would like to give up as little as possible.

For a symmetry $k$, the element $ksk^{-1}$ is the reflection in the axis to which $k$ carries the axis of $s$. So $H$ is normal in $K$ if each $k$ in $K$ carries this axis to itself.

:::pause
Which symmetries of the square carry the axis of $s$ to itself?
+++
The identity, the half turn $r^2$, the reflection $s$ itself, and the reflection $r^2s$ in the other diagonal.
:::

These four symmetries [form a subgroup][^axis], and $H$ is normal in it. No other symmetry can be allowed, since for the other four $ksk^{-1}$ is $r^2s$, which is not in $H$. So for this $H$ there is a best answer.

[^axis]: ![axis]
  The square with the axis of $s$, red, and the axis of $r^2s$, dotted.

Is there always one? It could happen that $H$ is normal in two subgroups $K$ and $L$, and that one has to choose between them.

:::write guess short | A guess
Let now $H$ be a subgroup of any group $G$. What do you expect? Is there always one largest subgroup of $G$ in which $H$ is normal? And is there always one largest subgroup of $G$ that is abelian?
:::

## The best answer

$H$ is normal in $K$ exactly when $H \le K$ and $kHk^{-1} = H$ for each $k$ in $K$. So look at all elements that are allowed.

:::atom grp.cosets.normaliser | The normaliser
Let $H$ be a subgroup of $G$. The *normaliser* of $H$ in $G$ is
$$N_G(H) = \lbrace g \in G : gHg^{-1} = H \rbrace .$$
Here $gHg^{-1}$ is the set of all $ghg^{-1}$ with $h$ in $H$. One says that $K$ *normalises* $H$ if $K \le N_G(H)$.
:::

:::aloud
$N_G(H)$ | the normaliser of H in G
$gHg^{-1} = H$ | g H g inverse is H
:::

:::pause
Why is this a subgroup?
+++
It contains $e$. If $g$ and $k$ are in it, $(gk)H(gk)^{-1} = g(kHk^{-1})g^{-1} = gHg^{-1} = H$. And from $gHg^{-1} = H$ it follows that $H = g^{-1}Hg$.
:::

So one never has to choose. Together, the elements that are allowed form a subgroup.

:::atom grp.cosets.normaliser-universal-property | The largest one
Let $H \le G$. The normaliser $N_G(H)$ is a subgroup of $G$ that contains $H$. If $H \le K \le G$, then $H$ is normal in $K$ exactly when $K \le N_G(H)$.

So $N_G(H)$ is the largest subgroup of $G$ in which $H$ is normal. And $H$ is normal in $G$ exactly when $N_G(H) = G$.
:::

For $h$ in $H$ we have $hHh^{-1} = H$. So $H$ lies in its normaliser. The rest is the definition.

::drills the-largest

## What $H$ does not notice

The elements of the normaliser carry $H$ to itself. But they may move the elements of $H$. Some elements do not even do that.

The *centraliser* of $H$ in $G$ is the set $C_G(H)$ of all $g$ in $G$ with $gh = hg$ for each $h$ in $H$. It is also a subgroup. It lies in $N_G(H)$, for if $g$ commutes with each $h$, then $ghg^{-1} = h$. For a single element $x$ one writes $C_G(x)$ for the set of all $g$ with $gx = xg$. And $C_G(G)$ is the *centre* $Z(G)$.

:::aloud
$C_G(H)$ | the centraliser of H in G
$Z(G)$ | the centre of G
:::

An example in $S_4$: let $c = (1\,2\,3)$ and $H = \lbrace e, c, c^2 \rbrace$. The permutation $gcg^{-1}$ sends $g(1)$ to $g(2)$, $g(2)$ to $g(3)$ and $g(3)$ to $g(1)$. So $gcg^{-1} = (g(1)\,g(2)\,g(3))$.

:::pause
Find $N_{S_4}(H)$ and $C_{S_4}(H)$.
+++
As $c$ generates $H$, it is enough to look at $gcg^{-1}$: if it is in $H$, then $gHg^{-1} \subseteq H$, and the two are equal, since $H$ is finite. Now $gcg^{-1}$ is in $H$ exactly when $g$ carries $\lbrace 1, 2, 3 \rbrace$ to itself. So $g$ leaves $4$ in its place, and the normaliser consists of the six permutations of $1, 2, 3$. And $gcg^{-1} = c$ exactly when $g$ is $e$, $c$ or $c^2$. So the centraliser is $H$ itself. The transposition $(1\,2)$ is in the normaliser, and it exchanges $c$ and $c^2$.
:::

[^nested]: ![nested]
  The $24$ elements of $S_4$. The first row is the normaliser $N$ of $H$. The light dots on the pale band are $H$, which is also its centraliser.

So here [the centraliser][^nested] is smaller than the normaliser, and the normaliser is smaller than $S_4$.

Each $g$ in the normaliser gives a map $H \to H$, $h \mapsto ghg^{-1}$. It respects products, and it can be undone. Such a map is called an *automorphism* of $H$. All automorphisms of $H$ form a group $\operatorname{Aut}(H)$. The centraliser consists of the $g$ for which this map does nothing.

:::atom grp.cosets.centraliser-normal-in-normaliser | One is normal in the other
Let $H \le G$. Then $C_G(H)$ is a normal subgroup of $N_G(H)$.
:::

:::atom grp.cosets.centraliser-normal-in-normaliser.proof-kernel-of-conjugation | It is a kernel
Send $g$ in $N_G(H)$ to the automorphism $h \mapsto ghg^{-1}$ of $H$. This is a homomorphism from $N_G(H)$ to $\operatorname{Aut}(H)$, since $(gg')h(gg')^{-1} = g(g'hg'^{-1})g^{-1}$. Its kernel consists of the $g$ with $ghg^{-1} = h$ for all $h$ in $H$. That is $C_G(H)$. And kernels are normal.
:::

:::atom grp.homs.n-over-c | What the quotient does
Let $H \le G$. The quotient $N_G(H)/C_G(H)$ is isomorphic to a subgroup of $\operatorname{Aut}(H)$.
:::

Send the coset $gC_G(H)$ to the automorphism $h \mapsto ghg^{-1}$. Two elements give the same automorphism exactly when they lie in the same coset of the kernel. So this is well defined and injective, and it respects products. In this way each element of the quotient permutes the elements of $H$, and only the identity moves nothing.

In the example let $N$ be the normaliser and $C$ the centraliser of $H$. Then $N/C$ has two elements. One does nothing, and the other exchanges $c$ and $c^2$. The group $H$ has no other automorphisms, since $c$ must go to an element of order $3$.

:::pause
Let $H$ have two elements. What can you say about $N_G(H)$ and $C_G(H)$?
+++
They are equal. An automorphism of $H$ leaves $e$ in its place, and so it leaves the other element in its place too. So $\operatorname{Aut}(H)$ has one element. In particular, a normal subgroup with two elements lies in the centre.
:::

::live grp-cosets/own-sub begin=0

::drills how-it-moves

## Products of subgroups

The product $HK$ of two subgroups is the set of all $hk$. In general it is not a subgroup. In $S_3$ the product of $\lbrace e, (1\,2) \rbrace$ and $\lbrace e, (1\,3) \rbrace$ has [four elements][^four], and $4$ does not divide $6$, as it would have to by Lagrange's theorem. To have a subgroup, one must be able to bring $hk \cdot h'k'$ into the form $h''k''$.

[^four]: ![four]
  The six elements of $S_3$. The filled ones are the products $hk$, with $e$ and $(1\,2)$ for $h$ in the rows, and $e$ and $(1\,3)$ for $k$ in the columns. The hollow ones are not reached.

:::atom grp.cosets.normalising-product | One normalises the other
Let $H$ and $K$ be subgroups of $G$, and let $K \le N_G(H)$. Then $HK = KH$ is a subgroup of $G$, and $H$ is normal in it.
:::

For $kh' = (kh'k^{-1})k$. So
$$hk \cdot h'k' = h\,(kh'k^{-1}) \cdot kk' ,$$
and $kh'k^{-1}$ lies in $H$. The same rule shows $KH \subseteq HK$, and with inverses one gets the other inclusion. And $(hk)^{-1} = k^{-1}h^{-1}$ lies in $KH = HK$. All elements of $H$ and of $K$ normalise $H$, and so do their products.

Now let both subgroups be normal in $G$. Then one can say more.

:::pause
Let $N$ and $M$ be normal in $G$, let $n$ be in $N$ and $m$ in $M$. In which subgroups does the element $nmn^{-1}m^{-1}$ lie? Set the brackets in two ways.
+++
$(nmn^{-1})\,m^{-1}$ is a product of two elements of $M$, since $M$ is normal. And $n\,(mn^{-1}m^{-1})$ is a product of two elements of $N$, since $N$ is normal. So it lies in $N \cap M$.
:::

:::atom grp.cosets.disjoint-normals-commute | Normal subgroups that hardly meet
Let $N$ and $M$ be normal in $G$ with $N \cap M = \lbrace e \rbrace$. Then $nm = mn$ for all $n$ in $N$ and $m$ in $M$.

In particular this holds if $N$ and $M$ are finite and their orders have no common divisor except $1$.
:::

:::atom grp.cosets.disjoint-normals-commute.proof-commutator-lies-in-both | One element, two brackets
The element $nmn^{-1}m^{-1}$ lies in $M$ and in $N$, as we have just seen. So it is $e$. Multiply $nmn^{-1}m^{-1} = e$ on the right by $m$ and then by $n$. This gives $nm = mn$.

If the orders have no common divisor except $1$, then $N \cap M$ has one element. For its order divides both.
:::

::drills products

It is not enough that one of them is normal. In $S_3$ the subgroups $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ and $\lbrace e, (1\,2) \rbrace$ meet only in $e$, and the first one is normal. But $(1\,2)$ and $(1\,2\,3)$ do not commute.

## Calculating with generators

The elements that commute with $g$ form a subgroup $C_G(g)$. So if $g$ commutes with generators of a subgroup $H$, it commutes with all of $H$. This shortens the search for a centraliser. For $H = G$ it gives the centre.

:::atom grp.cosets.centre-from-generators | The centre from generators
Let $G$ be generated by a set $S$. Then $Z(G)$ consists of the elements that commute with each element of $S$.
:::

:::atom grp.cosets.eg-centre-of-dn | The centre of $D_n$
Let $n \ge 3$, and let $D_n$ be the group of the symmetries of a regular polygon with $n$ corners. Let $r$ be the turn by $\frac1n$ of a circle and $s$ a reflection. The elements are the rotations $r^k$ and the reflections $r^ks$, so $r$ and $s$ generate $D_n$. As $srs^{-1}$ is the turn the other way, $sr^k = r^{-k}s$.

A reflection $r^ks$ does not commute with $r$, since $r \cdot r^ks = r^{k+1}s$ and $r^ks \cdot r = r^{k-1}s$, and $r^2 \neq e$.

A rotation $r^k$ commutes with $r$. It commutes with $s$ exactly when $r^k = r^{-k}$, that is, when $n$ divides $2k$.

So the centre is $\lbrace e \rbrace$ if $n$ is odd, and it consists of $e$ and [the half turn][^half] if $n$ is even.
:::

[^half]: ![half]
  From each corner a dotted line goes through the middle. In the hexagon it ends at the opposite corner, in the pentagon in the middle of a side. So only the hexagon has a half turn.

::drills commuting

## Equal to its own centraliser

A subgroup $A$ is abelian exactly when it lies in its own centraliser, $A \subseteq C_G(A)$. What does it mean that the two are equal?

:::atom grp.cosets.maximal-abelian-self-centralising | Maximal abelian subgroups
Let $A \le G$. Then $C_G(A) = A$ holds exactly when $A$ is abelian and no larger subgroup of $G$ that contains $A$ is abelian. Such an $A$ is called a *maximal abelian* subgroup. It contains the centre $Z(G)$.
:::

::live grp-cosets/own-sub show=abelian begin=1

Let $A$ be abelian. If $x$ commutes with all of $A$ and does not lie in $A$, then $A$ and $x$ generate a larger subgroup, and it is abelian, since its generators commute with each other. Conversely, if an abelian subgroup $B$ contains $A$, then $B$ lies in $C_G(A)$. If this is $A$, then $B = A$. And what commutes with all of $G$ commutes with $A$.

:::atom grp.cosets.eg-maximal-abelian-subgroups-of-d4 | Three in $D_4$
In $D_4$ there are exactly [three maximal abelian subgroups][^three], each with four elements:
$$\lbrace e, r, r^2, r^3 \rbrace, \quad \lbrace e, r^2, s, r^2s \rbrace, \quad \lbrace e, r^2, rs, r^3s \rbrace .$$
:::

[^three]: ![three]
  The rotations; the reflections in the diagonals; the other two reflections. The half turn and $e$ belong to all three subgroups.

:::pause
Why is there no fourth one?
+++
A maximal abelian subgroup $A$ contains the centre $\lbrace e, r^2 \rbrace$. The centre itself is not maximal, since it lies in the abelian subgroup of the rotations. So $A$ contains some $x$ other than $e$ and $r^2$. Then $A$ lies in $C_{D_4}(x)$. Each such $x$ lies in one of the three subgroups, and $C_{D_4}(x)$ is this subgroup: it contains these four elements, its order divides $8$, and it is not all of $D_4$, since $x$ is not in the centre. As $A$ is maximal, it is equal to it.
:::

So *maximal* does not mean that there is only one. For the normaliser there was a single best answer. Here there are three, and none contains another.

:::recall guess
Both questions ask for something largest. The elements that carry $H$ to itself can all be allowed together. Two elements that commute with $r^2$ need not commute with each other.
:::

::drills several-answers

## What to take with you

- If you look for the largest thing with some property, collect all elements that are allowed, and see whether they are allowed together.
- One way to show that a subgroup is normal is to find a homomorphism whose kernel it is.
- The element $nmn^{-1}m^{-1}$ measures how far $n$ and $m$ are from commuting. Bracket it in two ways.
- To find the centraliser of $H$, test generators of $H$.

:::write whole-proof proof | Two proofs from memory
(a) Let $H$ be a subgroup of $G$, and let $N_G(H)$ consist of the $g$ in $G$ with $gHg^{-1} = H$. Prove that this is a subgroup, that $H$ is normal in it, and that it contains every subgroup $K$ of $G$ in which $H$ is normal.

(b) Let $N$ and $M$ be normal subgroups of $G$ with $N \cap M = \lbrace e \rbrace$. Prove that $nm = mn$ for all $n$ in $N$ and $m$ in $M$.
+++ hint
In (a) the word *normal* gives you the last two claims almost at once. In (b) look at $nmn^{-1}m^{-1}$.
+++
(a) $N_G(H)$ contains $e$. If $g$ and $k$ lie in it, then $(gk)H(gk)^{-1} = g(kHk^{-1})g^{-1} = gHg^{-1} = H$. Conjugate $gHg^{-1} = H$ by $g^{-1}$, and get $H = g^{-1}Hg$. So it is a subgroup. For $h$ in $H$ we have $hHh^{-1} = H$, so it contains $H$. Each of its elements carries $H$ to itself, so $H$ is normal in it. If $H$ is normal in $K$, then $kHk^{-1} = H$ for each $k$ in $K$. So $K$ lies in $N_G(H)$.

(b) The element $(nmn^{-1})\,m^{-1}$ lies in $M$, since $M$ is normal. The same element is $n\,(mn^{-1}m^{-1})$, and this lies in $N$, since $N$ is normal. So it lies in $N \cap M$, and it is $e$. From $nmn^{-1}m^{-1} = e$ follows $nm = mn$.
:::

## Problems

In the first problem $Q_8$ is the group of the quaternions $\pm 1, \pm i, \pm j, \pm k$, with $i^2 = j^2 = k^2 = -1$ and $ij = k = -ji$. In the solutions $S_3$ and $S_4$ are the groups of the permutations of three and of four things, $A_3$ is the subgroup of $S_3$ that consists of $e$ and the two cycles of length three, $C_3$ is a cyclic group with three elements, and $\langle x \rangle$ consists of the powers of $x$. In the last problem a *field* is a set with an addition and a multiplication that satisfy the usual rules, in which one can divide by everything except $0$. Examples are the rational numbers and the residues modulo $5$. And $GL_2(F)$ is the group of the invertible $2 \times 2$ matrices with entries in a field $F$, and $I$ is the identity matrix.

::problem x.grp.cosets.centre-and-centralisers.20

::problem x.grp.cosets.centre-and-centralisers.15

::problem x.grp.cosets.centre-and-centralisers.10

::problem x.grp.cosets.centre-and-centralisers.05
