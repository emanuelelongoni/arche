---
id: dev.fld.between.middle-symmetries.twins
title: Which symmetries does a field in between have itself?
status: draft
commission: the reading "what-symmetries-has-middle-field" of the inquiry "galois" in docs/proposals/levels
mathematics: dev.fld.between.middle-symmetries.twins/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.galois.correspondence, capability: apply}
  - {atom: fld.embeddings.count, capability: recall}
  - {atom: grp.homs.first-isomorphism, capability: apply}
---

Let again $c=\sqrt[4]2$, and let $L$ be the field of the four roots $c,ic,-c,-ic$ of $X^4-2$. The quarter turn $\rho$ sends $c$ to $ic$. So it carries the field $\mathbb{Q}(c)$ to the field $\mathbb{Q}(ic)$. The two are different: one contains only real numbers, and the other does not. But they are *copies* of each other.

The field $\mathbb{Q}(\sqrt2,i)$ has the degree $4$ as well. But whatever automorphism of $L$ one applies, this field is carried to itself. It has no twin.

Now look only at [the eight symmetries of the square][^names]. The group of $\mathbb{Q}(c)$ consists of the identity and the reflection in the diagonal through $c$ and $-c$. The group of $\mathbb{Q}(\sqrt2,i)$ consists of the identity and the half turn. Each has two elements.

[^names]: The quarter turn $\rho$ has $\rho(c)=ic$ and $\rho(i)=i$. The complex conjugation $\kappa$ is the reflection that fixes $c$. The list of all ten fields: [Do the subgroups find every field in between?](/read/dev.fld.galois.correspondence.two-missing-fields)

:::write guess line
Could you have told from the way these two groups lie among the eight symmetries that the first field has a twin and the second has none? What is the difference?
:::

## Carry a field with a symmetry

Let $L$ be a finite Galois extension of $K$ with the group $G$. Let $M$ be a field in between with the group $H$. A symmetry $\sigma\in G$ carries $M$ to a field $\sigma(M)$, again between $K$ and $L$. Which group does this field have?

:::pause
When does $\tau\in G$ fix every element $\sigma(m)$ with $m\in M$? Rewrite the condition $\tau\sigma(m)=\sigma(m)$ so that it speaks about $m$.
+++
$\sigma^{-1}\tau\sigma(m)=m$ for all $m\in M$, so $\sigma^{-1}\tau\sigma\in H$, so $\tau\in\sigma H\sigma^{-1}$.
:::

So *the group of $\sigma(M)$ is $\sigma H\sigma^{-1}$*. To carry the field is to conjugate the group.

This answers the opening. If one conjugates the reflection in one diagonal with a quarter turn, one gets the reflection in the *other* diagonal. So $\mathbb{Q}(c)$ has a twin. But the half turn commutes with all symmetries of the square. It stays the half turn under each conjugation. So its field stays where it is.

::live fld-between/carry

## Symmetries that a field has itself

Which automorphisms does the field $M$ have over $K$, considered for itself? One would like to take a symmetry of $L$ and restrict it to $M$.

:::pause no
"Restrict each $\sigma\in G$ to $M$. This gives an automorphism of $M$." Test it with $\rho$ and $M=\mathbb{Q}(c)$. Is it right?
+++
It is wrong. $\rho$ carries $\mathbb{Q}(c)$ to $\mathbb{Q}(ic)$, which is another field. The restriction is an *embedding* of $M$ into $L$, and not an automorphism of $M$.
:::

Only those $\sigma$ help that carry $M$ to itself. By what we have seen these are the $\sigma$ with $\sigma H\sigma^{-1}=H$. They form a group, [the normaliser][^normaliser] $N$ of $H$ in $G$.

[^normaliser]: The largest subgroup of $G$ in which $H$ is normal. [What do centralisers and normalisers hold?](/read/dev.grp.cosets.normaliser-universal-property.best-answer)

Each $\sigma\in N$ gives an automorphism of $M$ over $K$. Two of them give the same one if they agree on $M$, so if they differ by an element of $H$. So $N/H$ lies in the group $\operatorname{Aut}(M/K)$. Are these all? Could the field $M$ have a private symmetry that does not come from $L$?

:::pause
Count. How many different embeddings of $M$ into $L$ do the elements of $G$ give by restriction? How many embeddings over $K$ can there be at most?
+++
$\sigma$ and $\tau$ agree on $M$ exactly if $\tau^{-1}\sigma\in H$, so if $\sigma H=\tau H$. So there are $[G:H]$ different restrictions. And there are at most $[M:K]$ embeddings of $M$ over $K$. By the correspondence these two numbers are equal. So *every* embedding of $M$ into $L$ over $K$ is a restriction.
:::

An automorphism of $M$ *over $K$* is also an embedding of $M$ into $L$ over $K$. So it comes from some $\sigma\in G$, and this $\sigma$ lies in $N$. There are no private symmetries over $K$.

:::atom fld.between.middle-symmetries | Symmetries times copies
Let $L$ be a finite Galois extension of $K$ with the group $G$. Let $M=L^H$, and let $N$ be the normaliser of $H$ in $G$.

(a) The embeddings of $M$ into $L$ over $K$ correspond to the cosets $\sigma H$, by restriction of $\sigma$.

(b) Two fields $L^H$ and $L^{H'}$ are isomorphic over $K$ if and only if $H$ and $H'$ are conjugate in $G$.

(c) $\operatorname{Aut}(M/K)\cong N/H$, by restriction.

(d) There are $[G:N]$ different fields $\sigma(M)$. So
$$[M:K]=|\operatorname{Aut}(M/K)|\cdot(\text{number of copies, }M\text{ included}) .$$
:::

:::pause
Prove (d), if you know (c). When are $\sigma(M)$ and $\tau(M)$ the same field?
+++
If $\tau^{-1}\sigma$ carries $M$ to itself, so if $\sigma N=\tau N$. So there are $[G:N]$ copies. And $[M:K]=[G:H]=[G:N]\cdot[N:H]$.
:::

[For our ten fields][^diagram] this gives the following. Six of them have only one copy. The other four form two pairs.

[^diagram]: ![pairs]
  The ten fields once more. Two pairs are joined by arrows: a symmetry carries one to the other. All other fields are carried to themselves by every symmetry.

::drills count

## Four equals four times one, two times two, one times four

Let $M$ have the degree $4$ over $\mathbb{Q}$, and let $L$ be a finite Galois extension of $\mathbb{Q}$ that contains $M$. Then there are three ways to divide the $4$ into symmetries and copies, and all three occur.

| Field | Symmetries | Copies |
|---|---|---|
| $\mathbb{Q}(e^{2\pi i/5})$ | $4$ | $1$ |
| $\mathbb{Q}(\sqrt[4]2)$ | $2$ | $2$ |
| $\mathbb{Q}(a)$ with $a^4-2a-2=0$ | $1$ | $4$ |

Let $\zeta=e^{2\pi i/5}$. The first field contains with $\zeta$ all roots of $X^5-1$, since these are the powers of $\zeta$. So it is Galois. [It has the degree $4$.][^five] The second contains two of the four roots of $X^4-2$, namely $c$ and $-c$.

[^five]: $\zeta$ is a root of $f=X^4+X^3+X^2+X+1$. Here $f(X+1)=\frac{(X+1)^5-1}X=X^4+5X^3+10X^2+10X+5$, and this is irreducible by Eisenstein's criterion with $5$. So $f$ is irreducible as well.

:::pause
Why has the third field no symmetry except the identity? You know that it contains no field of degree $2$ over $\mathbb{Q}$.
+++
The number of the symmetries divides $4$. If it were $2$ or $4$, there would be a symmetry $\sigma\ne1$ with $\sigma^2=1$. By the theorem of Artin the field that it fixes lies two steps below $\mathbb{Q}(a)$, so it has the degree $2$ over $\mathbb{Q}$. There is no such field.
:::

So the four roots of $X^4-2X-2$ lead to four different fields. As sets of complex numbers one can tell them apart. But all four are isomorphic over $\mathbb{Q}$, so no property that is stated with sums, products and rational numbers alone distinguishes one from another.

## When there is only one copy

The extreme case is that $M$ has only one copy over $K$. This says that every $\sigma\in G$ carries $M$ to itself. In the group it says that $H$ is *normal* in $G$. Then $N=G$, and $\operatorname{Aut}(M/K)$ has $[G:H]=[M:K]$ elements, as many as the degree. So $M$ is Galois over $K$. And conversely: if $M$ is Galois over $K$, then $\operatorname{Aut}(M/K)$ has $[M:K]$ elements, so by (d) $M$ has only one copy.

:::atom fld.galois.normal-subgroups | Normal subgroups and Galois extensions
Let $L$ be a finite Galois extension of $K$ with the group $G$, and let $M=L^H$.

(a) For $\sigma\in G$ the field $\sigma(M)$ has the group $\sigma H\sigma^{-1}$.

(b) $M$ is Galois over $K$ if and only if $H$ is normal in $G$. Then $\operatorname{Aut}(M/K)\cong G/H$.
:::

So the word "normal" that one knows from groups finds its meaning here: *a normal subgroup of $G$ is the group of a field that no $\sigma\in G$ moves*. Historically it was this way round. Galois met the normal subgroups in equations.

:::pause no
"If $M$ is Galois over $K$ and $L$ is Galois over $M$, then $L$ is Galois over $K$." Try $\mathbb{Q}\subset\mathbb{Q}(\sqrt2)\subset\mathbb{Q}(\sqrt[4]2)$, and think of the fact about groups that lies behind it. Is the sentence right?
+++
It is false. Both steps have the degree $2$, and such steps are Galois in characteristic $0$. But $\mathbb{Q}(\sqrt[4]2)$ has only two symmetries. In the group of the square, $\{1,\kappa\}$ is normal in $\{1,\rho^2,\kappa,\rho^2\kappa\}$, and this is normal in the whole group. But $\{1,\kappa\}$ is not normal in the whole group.
:::

Every field $M$ is Galois over *something*. Which is the smallest field between $K$ and $M$ over which $M$ is Galois? A field $F$ between $K$ and $M$ belongs to a group $U\supseteq H$, and $M$ is Galois over $F$ exactly if $H$ is normal in $U$. The largest such $U$ is the normaliser. So the answer is $L^N$. For $\mathbb{Q}(c)$ it is $\mathbb{Q}(\sqrt2)$.

::drills normal

:::recall guess
This was your answer about the two groups with two elements. Which word would you use now?
:::

:::write whole-proof proof | Symmetries of a field in between, with nothing in front of you
Let $L$ be a finite Galois extension of $K$ with the group $G$, let $M=L^H$, and let $N$ be the normaliser of $H$ in $G$. Prove that $\operatorname{Aut}(M/K)\cong N/H$. You may use the correspondence, and that an extension of degree $n$ has at most $n$ embeddings over $K$ into $L$.
+++ hint
Show first: $\sigma(M)=M$ exactly if $\sigma\in N$. Then restrict.
+++ hint
For "onto", count the embeddings that come from $G$.
+++
*Which $\sigma$ carry $M$ to itself.* For $\sigma,\tau\in G$: $\tau$ fixes $\sigma(M)$ exactly if $\sigma^{-1}\tau\sigma$ fixes $M$, so if $\sigma^{-1}\tau\sigma\in H$. So $\sigma(M)$ has the group $\sigma H\sigma^{-1}$. By the correspondence fields are equal exactly if their groups are. So $\sigma(M)=M$ exactly if $\sigma\in N$.

*Restriction.* So $\sigma\mapsto\sigma|_M$ is a map from $N$ to $\operatorname{Aut}(M/K)$, and it is a homomorphism. Its kernel consists of the $\sigma\in N$ that fix $M$, so of $H$, as $H\subseteq N$. So $N/H$ is isomorphic to the image.

*The image is everything.* Two elements $\sigma,\tau$ of $G$ have the same restriction to $M$ exactly if $\tau^{-1}\sigma\in H$. So the elements of $G$ give $[G:H]=[M:K]$ different embeddings of $M$ into $L$ over $K$. There are not more. Let $\alpha$ be an automorphism of $M$ over $K$. As an embedding $M\to L$ it is the restriction of some $\sigma\in G$. Then $\sigma(M)=\alpha(M)=M$, so $\sigma\in N$, and $\alpha$ lies in the image.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let $L$ be finite and Galois over $K$ with the group $G$. Each $\sigma\in G$, so each symmetry of $L$ that fixes $K$, carries a field in between with the group $H$ to a field in between with the group $\sigma H\sigma^{-1}$. This may be the same field.
- A field in between has over $K$ the symmetries $N/H$, and each of them comes from above.
- Its degree over $K$ is the number of its symmetries over $K$ times the number of its copies in $L$. The group shows both.
- Only one copy over $K$ means: the subgroup is normal in $G$, and the field is Galois over $K$.
- Galois over Galois need not be Galois, because normal in normal need not be normal.
:::

## Problems

::problem x.fld.between.copies

:::write smallest-galois proof | The smallest Galois field above
Let $L$ be a finite Galois extension of $K$ with the group $G$, and let $M=L^H$ be a field in between.

(a) Show that the field that all copies $\sigma(M)$ generate belongs to the group $C=\bigcap_{\sigma\in G}\sigma H\sigma^{-1}$, and that it is the smallest field between $M$ and $L$ that is Galois over $K$.

(b) Let $M$ have the degree $n$ over $K$. Show that the degree of this field over $K$ divides $n!$.

(c) Let $K=\mathbb{Q}$, $M=\mathbb{Q}(\sqrt[4]2)$ and $L=\mathbb{Q}(\sqrt[4]2,i)$. What is this field, and what is its degree over $\mathbb{Q}$?
+++ hint
For (b), let $G$ act on the $n$ cosets of $H$.
+++
(a) The field generated by several fields has the intersection of their groups as its group. The group of $\sigma(M)$ is $\sigma H\sigma^{-1}$. So the group is $C$. It is normal in $G$, because conjugation only exchanges the $\sigma H\sigma^{-1}$. So its field is Galois over $K$. If $F\supseteq M$ is Galois over $K$, its group $U\subseteq H$ is normal, so $U=\sigma U\sigma^{-1}\subseteq\sigma H\sigma^{-1}$ for all $\sigma$, and $U\subseteq C$. So $F\supseteq L^C$.

(b) $G$ acts on the $n$ cosets of $H$ by multiplication. An element $\tau$ fixes the coset $\sigma H$ exactly if $\tau\in\sigma H\sigma^{-1}$. So the kernel of the action is $C$, and $G/C$ is isomorphic to a subgroup of $S_n$. The degree is $[G:C]$, and it divides $n!$.

(c) Let $c=\sqrt[4]2$. The copies are $\mathbb{Q}(c)$ and $\mathbb{Q}(ic)$. Together they contain $i=\frac{ic}c$, so they generate $\mathbb{Q}(c,i)$, of degree $8$.
:::

:::write no-symmetry proof | Fields without any symmetry
(a) Let $f$ be an irreducible polynomial over $\mathbb{Q}$ of degree $n\ge3$ for which all $n!$ permutations of the roots are symmetries. Let $a$ be a root. Show that $\mathbb{Q}(a)$ has only the identity as an automorphism.

(b) Show that no field lies strictly between $\mathbb{Q}$ and $\mathbb{Q}(a)$.

(c) What is different for $n=2$?
+++ hint
The group of $\mathbb{Q}(a)$ consists of the permutations that fix one root. For (b), let a larger subgroup contain a permutation that moves this root.
+++
(a) Let the root $a$ have the number $n$. The group $H$ of $\mathbb{Q}(a)$ consists of the permutations that fix $n$. It is $S_{n-1}$. Let $\sigma$ lie in its normaliser. Then $\sigma H\sigma^{-1}=H$ consists of the permutations that fix $\sigma(n)$. As $n\ge3$, the only number that all elements of $H$ fix is $n$. So $\sigma(n)=n$ and $\sigma\in H$. So $N=H$, and $\operatorname{Aut}(\mathbb{Q}(a)/\mathbb{Q})\cong N/H=1$.

(b) Let $U$ be a subgroup with $H\subset U$, $U\ne H$. It contains some $\sigma$ with $\sigma(n)=k\ne n$. For each $m<n$ there is a $\tau\in H$ with $\tau(k)=m$. So $\tau\sigma(n)=m$. So $U$ carries $n$ to every number, and $|U|=n\cdot|H|=n!$, because the elements of $U$ that fix $n$ are those of $H$. So $U=S_n$. By the correspondence there is no field strictly between.

(c) For $n=2$ the group $H$ is trivial, and it fixes both numbers. The field $\mathbb{Q}(a)$ is Galois and has two automorphisms. (b) remains true.
:::
