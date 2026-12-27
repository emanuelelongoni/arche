---
id: dev.grp.cosets.index.multiply-and-meet
title: How do indices multiply and intersect?
status: draft
commission: multiply-and-meet in docs/proposals/levels/designs/index.yaml
purpose: >-
  For a reader who has compared the cosets of two subgroups with those of their intersection: how the index behaves along
  a chain and across several subgroups, why coprime indices leave no room for loss, and where finitely many and infinitely
  many subgroups part.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.index, capability: apply}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.cosets.index-of-intersection-equality, capability: apply}
---

I think of an integer. Divided by $4$ it leaves the remainder $1$, and divided by $6$ it leaves $3$. What do you know about it?

It may be $9$, or $21$, or $-3$. Any two such numbers differ by a multiple of $4$ and of $6$, and so by a multiple of $12$. So you know the remainder [modulo $12$][^strip]: it is $9$. Whether it is $9$ or $21$ modulo $24$ you cannot tell.

[^strip]: ![strip]
  The integers from $0$ to $23$. Above, those that leave $1$ modulo $4$. Below, those that leave $3$ modulo $6$. They come together at $9$ and $21$.

With $3$ and $4$ in place of $4$ and $6$ you would know the number modulo $12$ again, and now $12$ is the full product $3 \cdot 4$. What gets lost in one case and not in the other?

:::write guess short | A guess
Let $H$ and $K$ be two subgroups with finitely many cosets in a group $G$, and suppose that you know in which coset of $H$ and in which coset of $K$ an element lies. When do you think that nothing gets lost? Would the two indices $[G : H]$ and $[G : K]$ be enough to tell?
:::

## The index measures what we know

To know the remainder of $x$ modulo $4$ is to know in which coset of $4\mathbb{Z}$ it lies. In any group $G$ we can ask of an element in which coset of $H$ it lies. The answer is one of $[G : H]$ possible answers. So a large index means a sharp question.

If we make a question sharper in two steps, the numbers of answers multiply.

:::atom grp.cosets.index-multiplicative | Along a chain
Let $K \le H \le G$. If $[G : H]$ and $[H : K]$ are finite, then so is $[G : K]$, and

$$[G : K] = [G : H]\,[H : K] .$$
:::

Indeed, each coset $gH$ is cut into the cosets $ghK$, and there are $[H : K]$ of them, the same number in each.

Now ask two questions, one with $H$ and one with $K$. If we know both answers, we know the coset of $H \cap K$, for two elements $g$ and $g'$ have the same answers exactly when $g^{-1}g'$ lies in $H$ and in $K$. So there are at least as many pairs of answers as cosets of $H \cap K$.

:::atom grp.cosets.poincare | Across two subgroups
Let $H$ and $K$ have finite index in $G$. Then so has $H \cap K$, and

$$[G : H \cap K] \le [G : H]\,[G : K] .$$
:::

:::pause
Modulo $4$ and $6$ there are $24$ pairs of answers, and only $12$ occur. Name a pair that does not occur, and say what the first answer already tells about the second.
+++
The pair $0$ modulo $4$ and $1$ modulo $6$ does not occur, for such a number would be even and odd. The first answer tells whether the number is even or odd, and the second tells it again. This is what is lost: [something is said twice][^grids].
:::

[^grids]: ![grids]
  On the left the remainders modulo $4$ (rows) and $6$ (columns), on the right those modulo $3$ and $4$. A dark dot is a pair that occurs.

::live grp-cosets/residues m=4 n=6 x=9

::drills pairs-of-answers

We have equality exactly when every pair of answers occurs, and this is the case exactly when $HK = G$. To check it directly, one looks at $HK$ or at $H \cap K$. Is there a test that uses only the two indices?

## Coprime indices

Let $m = [G : H]$ and $n = [G : K]$ be finite. Then $[G : H \cap K]$ is finite too, and so are the indices of $H \cap K$ in $H$ and in $K$, for there are not more cosets in a part of $G$ than in $G$. From $G$ to $H \cap K$ there are [two chains][^diamond], one through $H$ and one through $K$. Along the first one the index of $H \cap K$ is a multiple of $m$, and along the second a multiple of $n$.

:::aloud
$[G : H]$ | the index of H in G
$H \cap K$ | the intersection of H and K
$HK = G$ | H times K is all of G
:::

[^diamond]: ![diamond]
  The index from top to bottom is $m$ times something, and also $n$ times something.

:::pause
Suppose that $m$ and $n$ have no common factor except $1$. Then what can $[G : H \cap K]$ be?
+++
A number that is a multiple of $m$ and of $n$ is a multiple of $mn$, because $m$ and $n$ are coprime. The index is not $0$, so it is at least $mn$. But we know that it is at most $mn$. So it is $mn$.
:::

Then the bound is reached, and $HK = G$. Taking inverses on both sides gives $KH = G$.

:::atom grp.cosets.coprime-indices | Nothing is said twice
Let $H$ and $K$ have finite indices $m$ and $n$ in $G$, and let $m$ and $n$ be coprime. Then $[G : H \cap K] = mn$, and $G = HK = KH$.
:::

This is a strong conclusion from two numbers. The group may be infinite, and we did not have to know any of its elements. If it has a subgroup of index $2$ and one of index $3$, then every element is a product of one from each.

:::atom grp.cosets.eg-s4-dihedral-meets-others | Three subgroups of $S_4$
Put $1, 2, 3, 4$ in order at the corners of a square, and let $D$ be the group of its eight symmetries. Its index in $S_4$ is $3$. The even permutations $A_4$ have index $2$, and the permutations $T$ that leave $4$ in place have index $4$. So

$$[S_4 : D \cap A_4] = 6, \qquad [S_4 : D \cap T] = 12,$$

and $S_4 = DA_4 = DT$.
:::

So $D \cap A_4$ has $4$ elements and $D \cap T$ has $2$, and we did not have to look for them.

::drills coprime

Now read the theorem backwards.

:::pause no
Let $G = HK$, with $H$ and $K$ of finite index. Must the two indices be coprime?
+++
Two questions can be independent of each other although both have the same number of answers. The smallest example has two questions of two answers each.
:::

:::atom grp.cosets.false-converse-of-coprime-indices.witness | Two halves of a group of four
Let $V = \lbrace e, a, b, ab \rbrace$ with $a^2 = b^2 = e$ and $ab = ba$, and let $H = \lbrace e, a \rbrace$ and $K = \lbrace e, b \rbrace$. Both have index $2$, and $HK = V$.
:::

Here the answer to the first question tells whether $b$ occurs in an element, and the answer to the second whether $a$ does. [Neither answer][^four] says anything about the other, although both have two values. In the integers this cannot happen: $m\mathbb{Z} + n\mathbb{Z}$ consists of the multiples of $\gcd(m, n)$, so there $HK = G$ does force the indices to be coprime.

[^four]: ![four]
  The rows are the cosets of $H$, the columns those of $K$. Every place is filled, once.

:::recall guess
What would you say now? If the two indices are coprime, they are enough to tell. If not, they may not be enough: in $V$ take $H$ and $K$, and then $H$ twice.
:::

::drills fill

## Many questions

With three, four or $r$ subgroups we can ask in the same way.

:::atom grp.cosets.poincare-several-subgroups | Several subgroups
Let $H_1, \dots, H_r$ have finite index in $G$, and let $D$ be their intersection. Then

$$[G : D] \le [G : H_1] \cdots [G : H_r] .$$
:::

:::pause
Prove it, once by counting lists of answers, and once from the case of two subgroups.
+++
A coset $gD$ determines the list $(gH_1, \dots, gH_r)$. If $g$ and $g'$ give the same list, then $g^{-1}g'$ lies in every $H_i$, and so in $D$. Hence different cosets of $D$ have different lists, and there are as many lists as the product says.

For the second proof, take the intersection of the first two. It has finite index, at most $[G : H_1]\,[G : H_2]$. Intersect it with $H_3$, and so on. After $r - 1$ steps we are done.
:::

The two proofs do not show the same thing. The first one describes a coset of $D$ by a list, and this description works for infinitely many subgroups as well. The second one takes finitely many steps.

If every two of the indices are coprime, we have equality again, by the same argument: the index of $D$ is a multiple of each of them, and so of their product, and it is not larger than the product.

What if there are infinitely many questions? The first proof still gives a list for each coset. But now there may be infinitely many lists.

*The intersection of any number of subgroups of finite index has finite index.* This is false.

:::atom grp.cosets.false-infinite-intersection-finite-index.witness | Only zero is left
In $\mathbb{Z}$ each $n\mathbb{Z}$ with $n \ge 1$ has finite index $n$. The only integer that lies in all of them is $0$. And $\lbrace 0 \rbrace$ has infinite index.
:::

[Each question alone][^thin] leaves infinitely many integers undecided, and so do finitely many together. But if you know all the remainders of an integer, you know the integer.

[^thin]: ![thin]
  The integers from $-24$ to $24$ that are multiples of $1$, of $1 \cdot 2$, of $1 \cdot 2 \cdot 3$ and of $1 \cdot 2 \cdot 3 \cdot 4$. The dark dot is $0$. Each row has finite index in the one above. If one goes on like this, only $0$ stays for ever.

:::pause
Why is this so? For two different integers $x$ and $y$, find a number $n$ for which their remainders modulo $n$ differ. Can one $n$ serve for all pairs?
+++
Take $n = |x - y| + 1$. It does not divide $x - y$, which is not $0$ and smaller in size than $n$.

No $n$ serves for all pairs, since $0$ and $n$ have the same remainder modulo $n$.
:::

::drills many-questions

## What to take with you

- Think of the index as the number of answers to one question, "in which coset?". A chain makes the question sharper, and an intersection asks two at once.
- A positive multiple of $mn$ that is at most $mn$ is $mn$. A bound from above and divisibility together often fix a number.
- Coprime indices are enough for $G = HK$, but not necessary.
- An induction over the number of subgroups reaches every finite number, and not infinity.

:::write whole-proof proof | A proof from memory
Let $H$ and $K$ be subgroups of a group $G$ with finite indices $m$ and $n$, and let $m$ and $n$ be coprime. Prove that $[G : H \cap K] = mn$, and then that $G = HK$.
+++ hint
For the index you need a bound from above and a divisibility. For $G = HK$ count pairs of cosets.
+++
Let $D = H \cap K$. Send $gD$ to the pair $(gH, gK)$. This does not depend on the choice of $g$ in its coset, because $D$ lies in $H$ and in $K$. If $(gH, gK) = (g'H, g'K)$, then $g^{-1}g'$ lies in $H$ and in $K$, so $gD = g'D$. So there are at most as many cosets of $D$ as pairs, and $[G : D] \le mn$.

Along the chain $D \le H \le G$ we have $[G : D] = m\,[H : D]$, and along $D \le K \le G$ we have $[G : D] = n\,[K : D]$. So $[G : D]$ is a multiple of $m$ and of $n$. Since these are coprime, it is a multiple of $mn$. It is positive and at most $mn$, so it is $mn$.

So different cosets of $D$ give different pairs, and there are as many cosets as pairs. Hence every pair occurs. Let $x$ be in $G$. The pair $(H, xK)$ occurs, so there is a $g$ with $gH = H$ and $gK = xK$. Then $g$ lies in $H$, and $x = gk$ for some $k$ in $K$. So $G = HK$.
:::

## Problems

::problem x.grp.cosets.poincare.02

::problem x.grp.cosets.poincare.03

::problem x.grp.cosets.poincare.09

In the last problem, a subgroup $N$ is called *normal* if $xNx^{-1} = N$ for every $x$ in $G$.

::problem x.grp.cosets.poincare.14
