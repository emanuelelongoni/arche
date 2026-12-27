---
id: dev.fld.symmetry.larger-base.what-is-left
title: What remains of the symmetry when the base grows?
status: draft
commission: the reading "what-remains" of the inquiry "symmetric-extension" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.symmetry.larger-base.what-is-left/checks/
mathematics: dev.fld.symmetry.larger-base.what-is-left/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: fld.galois.group, capability: apply}
  - {atom: fld.symmetry.torsor, capability: apply}
  - {atom: fld.symmetry.relations, capability: apply}
---

The four complex roots of $X^4=2$ are the corners of a square. Let $c$ be the positive one. All eight symmetries of the square come from automorphisms of the field $L=\mathbb{Q}(c,i)$: none of them breaks an equation between the roots with *rational* coefficients.

Now I allow you more. You may use every *real* number as a coefficient. A symmetry is forbidden if it turns a true equation between the roots into a false one. Which of the eight can you still forbid?

:::pause
Name the corners $r_1=c$, $r_2=ic$, $r_3=-c$ and $r_4=-ic$. Find an equation with real coefficients that the quarter turn makes false. Can you find one that forbids six of the eight symmetries?
+++
Take $r_1-c=0$. Here $c$ is a real number, so it may be used as a coefficient. The equation forbids every symmetry that moves the corner $r_1$. That is six of the eight.

Other equations may forbid fewer: $r_1^2=\sqrt2$ stays true if $r_1$ goes to $r_3$, and forbids only four.
:::

Two symmetries are left, the identity and [the reflection in the real axis][^square]. The reflection cannot be forbidden by any real equation, for $z\mapsto\overline z$ respects sums and products and fixes all real numbers.

[^square]: ![square]
  The axis through $c$ and $-c$ stays. Of the eight symmetries of the square only the reflection in it is left, and the identity. The light corners stay, the dark ones change places.

There are very many real numbers, far more than elements in $L$. Yet they forbade no more than the single number $c$ did. Why?

:::write guess line
What is it in the field of real numbers that matters for the symmetries of $L$? Guess in one line.
:::

::drills base

## Two fields side by side

Let $L/K$ be a finite [Galois extension][^galois], and let $E$ be any other extension of $K$. We want to use $E$ as the new base. Both should lie in one larger field. Then let $LE$ be the smallest field in it that contains $L$ and $E$. It consists of the quotients of sums of products of elements of $L$ and $E$.

:::aloud
$LE$ | L E
$L\cap E$ | L intersected with E
$\sigma|_L$ | sigma, restricted to L
:::

[^galois]: This means that the elements of $K$ are the only ones that all automorphisms of $L$ over $K$ fix. It also means that $L/K$ is normal and separable, and that there are $[L:K]$ automorphisms. [When are there as many symmetries as the degree?](/read/dev.fld.symmetry.torsor.as-many-as-the-degree)

An automorphism of $LE$ over $E$ is a symmetry of the large field that respects the new base. What does it do with $L$?

:::pause
Let $\sigma$ be an automorphism of $LE$ over $E$. Show that $\sigma(L)=L$. Which elements of $L$ does $\sigma$ certainly fix? And if $\sigma$ fixes all elements of $L$, what is $\sigma$?
+++
Restricted to $L$, the map $\sigma$ is an embedding of $L$ into $LE$ over $K$. As $L/K$ is normal, all such embeddings have the same image. The inclusion is one of them, so $\sigma(L)=L$.

The map fixes the elements of $L$ that lie in $E$, so it fixes $L\cap E$. And if it fixes all of $L$, then it fixes $L$ and $E$, and so $LE$. Then it is the identity.
:::

So each symmetry over the new base can be seen on $L$ alone, and nothing is lost by looking only there. It is an automorphism of $L$ over $L\cap E$. Do we get all of these?

:::atom fld.symmetry.larger-base | Only the common part matters
Let $L/K$ be a finite Galois extension and $E$ an extension of $K$, both inside one field. Then $LE/E$ is a finite Galois extension too, and to restrict automorphisms from $LE$ to $L$ is an isomorphism

$$\operatorname{Aut}(LE/E)\to\operatorname{Aut}\bigl(L/(L\cap E)\bigr).$$
:::

That is the answer to the question about the real numbers. Of the field of real numbers only the part in $L$ matters, and this is $L\cap\mathbb{R}=\mathbb{Q}(c)$. It contains $\mathbb{Q}(c)$ and is not all of $L$, and $L$ has degree $2$ over $\mathbb{Q}(c)$. In the picture [the two marked sides][^diamond] have the same group.

::live fld-symmetry/base

[^diamond]: ![diamond]
  Four fields. The two sides with a double mark have the same group and the same degree. The field $K$ lies in $L\cap E$ and is not drawn.

*The new extension is Galois.* The field $L$ is a splitting field over $K$ of a polynomial $f$ without multiple roots. Then $LE$ is generated over $E$ by the roots of the same $f$. So it is a splitting field over $E$ of a polynomial without multiple roots, and this makes it Galois.

*Every automorphism of $L$ over $L\cap E$ occurs.* We do not construct it. We compare what is fixed. Let $H$ be the group of all restrictions $\sigma|_L$. If an element $a$ of $L$ is fixed by $H$, then it is fixed by all automorphisms of $LE$ over $E$. As $LE/E$ is Galois, $a$ lies in $E$, and so in $L\cap E$. So $H$ fixes nothing outside $L\cap E$. And $H$ is finite, since $L$ has at most $[L:K]$ automorphisms over $K$. A finite group of automorphisms is [the whole group over its fixed field][^artin].

[^artin]: The theorem of Artin: let $H$ be a finite group of automorphisms of a field $L$, and $F$ the field of the elements that $H$ fixes. Then $[L:F]=|H|$, and $H=\operatorname{Aut}(L/F)$. We use it here without proof. [The statement](/atom/fld.galois.artin)

Counting gives

$$[LE:E]=[L:L\cap E],$$

and this number divides $[L:K]$.

Subgroups obey a rule of the same shape. Let $U$ and $N$ be subgroups of a group, and $N$ normal. Then in $UN$ the subgroup $N$ has as many cosets as $U\cap N$ has in $U$. [What does the diamond of subgroups say?](/read/dev.grp.homs.isomorphism-theorems.second-and-third)

:::note
*To show that you have all of a finite group of automorphisms, look at what it fixes.* This often replaces the construction of elements.
:::

## Without enough symmetry

:::pause no
Let $L$ and $E$ be two different fields among the three that are generated by one cube root of $2$, say $L=\mathbb{Q}(\omega\sqrt[3]2)$ and $E=\mathbb{Q}(\sqrt[3]2)$ with $\omega=e^{2\pi i/3}$. Does $[LE:E]$ divide $[L:\mathbb{Q}]$?
+++
No, for $2$ does not divide $3$. The degree $[L:\mathbb{Q}]$ is $3$. Over $E$ the polynomial $X^3-2$ has the factor $X-\sqrt[3]2$. The other factor $X^2+\sqrt[3]2X+\sqrt[3]4$ has no real root, and $E$ consists of real numbers. So $\omega\sqrt[3]2$ has degree $2$ over $E$, and $[LE:E]=2$.
:::

Here $L\cap E=\mathbb{Q}$: the degree of this field divides $3$, and it is not $3$, since $L\ne E$. So the base has got nothing from $L$. And yet the degree has fallen from $3$ to $2$. The base knows something about $L$ without containing any of its new elements: it knows another root of the same polynomial. For a Galois extension this cannot happen. There $L$ contains all roots of the polynomial, and so also the coefficients of each factor with leading coefficient $1$ over $E$. These coefficients lie in $L\cap E$.

::drills degree

:::recall guess
What was it in the field of real numbers that mattered?
:::

## Which pairs of symmetries fit together?

Now let both fields be Galois. Let $L_1/K$ and $L_2/K$ be finite Galois extensions inside one field. An automorphism of $L_1L_2$ over $K$ gives an automorphism of $L_1$ and one of $L_2$. Which pairs do we get?

Take $L_1=\mathbb{Q}(\sqrt2,\sqrt3)$ and $L_2=\mathbb{Q}(\sqrt5,\sqrt6)$. Each has four automorphisms, so there are $16$ pairs. But $\sqrt6$ lies in both fields. If the first automorphism changes the sign of $\sqrt2$ only, it sends $\sqrt6$ to $-\sqrt6$. Then the second one must do so too.

This is the only condition.

:::atom fld.symmetry.product | Pairs that agree on the common part
Let $L_1/K$ and $L_2/K$ be finite Galois extensions inside one field, and $D=L_1\cap L_2$. Then $L_1L_2/K$ is a finite Galois extension. Its automorphisms over $K$ correspond to the pairs $(\sigma_1,\sigma_2)$ of automorphisms of $L_1$ and $L_2$ over $K$ that do the same with the elements of $D$.
:::

The field $L_1L_2$ is a splitting field, because $L_1$ and $L_2$ are, and it is separable. So it is Galois over $K$. Different automorphisms give different pairs, for $L_1$ and $L_2$ generate the large field. So it is enough to count.

:::pause
Count the pairs that agree on $D$, and compare with the degree of $L_1L_2$ over $K$. You may use that each automorphism of $D$ over $K$ extends to exactly $[L_2:D]$ automorphisms of $L_2$.
+++
For $\sigma_1$ there are $[L_1:K]$ possibilities. It maps $D$ onto $D$, because [$D/K$ is normal][^common]. What it does on $D$ can be continued to $L_2$ in $[L_2:D]$ ways. So there are $[L_1:K]\cdot[L_2:D]$ pairs.

By the statement on a larger base, with $L_2$ and $E=L_1$, we have $[L_1L_2:L_1]=[L_2:D]$. So

$$[L_1L_2:K]=[L_1:K]\cdot[L_2:D] .$$

There are as many automorphisms as this degree, and they give different pairs that agree on $D$. So all these pairs occur.
:::

[^common]: An irreducible polynomial over $K$ with one root in $D$ has all its roots in $L_1$ and all in $L_2$, so in $D$.

In the example $D=\mathbb{Q}(\sqrt6)$, since $D$ has degree $1$, $2$ or $4$, and $\sqrt5$ is not in $L_1$. And there are $4\cdot2=8$ pairs. This is the degree of $\mathbb{Q}(\sqrt2,\sqrt3,\sqrt5)$. If $D=K$, nothing has to agree, and all pairs occur.

## Two clocks

You have met this pattern elsewhere. Think of a clock with $4$ hours and one with $6$. A number leaves a remainder on division by $4$ and one on division by $6$. Do all pairs of remainders occur? The pair $(1,2)$ does not, for the number would be odd and even. Both clocks show whether the number is odd, and in this [they must agree](/read/dev.ring.crt.pair.which-remainders-occur).

| | Two remainders | Two Galois extensions |
|---|---|---|
| how many each has alone | $4$ and $6$ | $[L_1:K]$ and $[L_2:K]$ |
| what both see | the remainder modulo $2$ | what happens on $L_1\cap L_2$ |
| pairs that occur | those that agree on it | those that agree on it |
| how many | $\frac{4\cdot6}2=12$ | $\frac{[L_1:K]\,[L_2:K]}{[L_1\cap L_2:K]}$ |

This is more than a likeness. One of the problems asks you for a statement on groups that contains both.

::drills pairs

:::write whole-proof proof | A larger base, without looking back
Let $L/K$ be a finite Galois extension and $E$ an extension of $K$, both inside one field. Assume known that $LE/E$ is Galois. Prove that to restrict automorphisms from $LE$ to $L$ gives an isomorphism from $\operatorname{Aut}(LE/E)$ to $\operatorname{Aut}(L/(L\cap E))$. You may use the theorem of Artin: a finite group $H$ of automorphisms of $L$ is the group of all automorphisms over the field that it fixes.
+++ hint
For the last step do not construct an automorphism. What is fixed by all restrictions?
+++
Let $\sigma$ be an automorphism of $LE$ over $E$. Restricted to $L$ it is an embedding into $LE$ over $K$. As $L/K$ is normal, it has the same image as the inclusion, so $\sigma(L)=L$. It fixes $L\cap E$, because it fixes $E$. So the restriction is an element of $\operatorname{Aut}(L/(L\cap E))$. Restriction respects composition.

If the restriction is the identity, $\sigma$ fixes $L$ and $E$, and so the field $LE$ that they generate. Hence the homomorphism is injective.

Let $H$ be its image. It is finite, since $L$ has at most $[L:K]$ automorphisms over $K$. Let $a$ in $L$ be fixed by $H$. Then $a$ is fixed by every automorphism of $LE$ over $E$. As $LE/E$ is Galois, $a$ lies in $E$. So $H$ fixes exactly $L\cap E$. By the theorem of Artin $H=\operatorname{Aut}(L/(L\cap E))$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the base grows, only the part of it that lies in $L$ takes symmetries away, provided that $L/K$ is Galois.
- If $L/K$ is not Galois, the new base may know another root and split the polynomial without containing anything new of $L$.
- To show that you have all of a finite group of automorphisms, compare what is fixed.
- Symmetries of two finite Galois extensions of $K$ fit together exactly if they agree on the common part of the two fields.
- When the same count appears in two subjects, look for the statement behind both.
:::

## Problems

::problem x.fld.symmetry.how-many

::problem x.fld.symmetry.equal-degrees

:::write behind proof | One statement behind two
Let $G$ be a group with two normal subgroups $M$ and $N$. An element $g$ gives a pair of cosets $(gM,gN)$.

(a) Show that a pair $(gM,hN)$ comes from one element of $G$ if and only if $gMN=hMN$. When do two elements give the same pair?

(b) Take $G=\mathbb{Z}$, $M=4\mathbb{Z}$ and $N=6\mathbb{Z}$. What do you get? And for two natural numbers $a$ and $b$ in the place of $4$ and $6$?

(c) Take $G=\operatorname{Aut}(L_1L_2/K)$ with two finite Galois extensions $L_1$ and $L_2$ of $K$ inside one field. Let $M$ be the subgroup that fixes the elements of $L_1$, and $N$ the one that fixes those of $L_2$. What are $M\cap N$ and the cosets of $M$? Which elements does $MN$ fix?
+++ hint
In (a), $g^{-1}h=mn$ with $m\in M$ and $n\in N$. Bring $m$ to one side and $n$ to the other.
+++
(a) If both come from $x$, then $gM=xM$ and $hN=xN$, so $gMN=xMN$ and $hNM=xNM$. As $M$ and $N$ are normal, $MN=NM$, and so $gMN=hMN$. Conversely let $gMN=hMN$. Then $g^{-1}h=mn$ with $m\in M$, $n\in N$, so $gm=hn^{-1}$. Call this element $x$. Then $xM=gM$ and $xN=hN$. Two elements $x,y$ give the same pair exactly if $x^{-1}y$ lies in $M$ and in $N$, that is, in $M\cap N$.

(b) $M+N$ consists of all $4u+6v$, and this is $2\mathbb{Z}$. So the remainders $r$ modulo $4$ and $s$ modulo $6$ come from one integer exactly if $r-s$ is even. The integer is determined up to multiples of $12$, since $4\mathbb{Z}\cap6\mathbb{Z}=12\mathbb{Z}$. For $a$ and $b$ there are the greatest common divisor in the place of $2$ and the least common multiple in the place of $12$.

(c) Every $g$ in $G$ maps $L_1$ onto itself, because $L_1/K$ is normal. So $M$ is the kernel of the restriction to $L_1$, and it is normal. The same holds for $N$ and $L_2$.

An element of $M\cap N$ fixes $L_1$ and $L_2$, and so everything. So $M\cap N$ consists of the identity. Two elements lie in the same coset of $M$ exactly if they do the same with $L_1$. So a coset of $M$ is a restriction to $L_1$, and a coset of $N$ one to $L_2$. Every automorphism of $L_1$ over $K$ is such a restriction: it extends to an embedding of $L_1L_2$, and as $L_1L_2/K$ is normal, this is an automorphism. The same holds for $L_2$.

$MN$ fixes the elements of $D=L_1\cap L_2$. Conversely, an element that is fixed by $MN$ is fixed by $M$ and by $N$. As $L_1L_2$ is Galois over $L_1$ and over $L_2$, it lies in $L_1$ and in $L_2$, so in $D$. Hence $MN$ is, by the theorem of Artin, the group of all automorphisms that fix $D$. And $gMN=hMN$ says that $g$ and $h$ do the same with $D$. So (a) is the statement on pairs that agree on the common part.
:::
