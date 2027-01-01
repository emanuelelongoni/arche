---
id: dev.set.size.konig-sum.tower-of-sets
title: When do endless sequences make a set larger?
status: draft
commission: the reading "do-sequences-make-larger" of the inquiry "sizes" in docs/proposals/levels
mathematics: dev.set.size.konig-sum.tower-of-sets/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

There are more sequences of natural numbers than natural numbers. This is [Cantor's diagonal](/read/dev.set.match.missing-set.never-on-the-list). But there are only [as many sequences of real numbers as real numbers](/read/dev.set.size.continuum.weaving-two-decimals), because a list of lists is again a list.

So endless sequences make the one set larger and the other not. Which is the rule, and which the exception?

:::write guess line | Room enough
Think of a set that is larger than the line, or much larger still. Has it room enough for all its own sequences, as the line has? Are the natural numbers an exception, because they are so few?
:::

To decide this we need a new kind of diagonal. So far each *row* had a place of its own, at which it was contradicted. Now a whole *crowd* of rows will share one place.

## A place for each family

Six people belong to three families. Persons $1$ and $2$ form the first family, person $3$ alone the second, and $4,5,6$ the third. Each person writes down a word of three letters. The first letter must be $a$, $b$ or $c$, the second $d$ or $e$, and the third $u$, $v$, $w$ or $x$. Can the families arrange it so that every possible word is written?

Of course not, since there are $3\cdot2\cdot4=24$ words. But forget the counting, and look for a word that nobody writes, *with one glance at each family*. Below, the orange word is such a word. Press the letters to change them, and try to have it written by somebody.

::live set-size/columns

As soon as somebody writes the word, another one is missing. How is it found? The first family has two members, and there are three first letters. So one of the first letters is written by nobody *in this family*. Others may write it, but that does not matter. In the same way the second family leaves out a second letter, and the third family a third letter. Put these three letters together. The word differs from those of the first family in the first letter, from that of the second family in the second letter, and from those of the third family in the third.

Nothing in this needs six people or three families. It only needs that each family is *too small for its own column*.

:::pause
For infinite sets, "too small" needs a word. Let $|X|<|Y|$. This means that there is an injective map $X\to Y$ and no bijection. Why is there no *surjective* map $X\to Y$ either?
+++
Suppose that $s:X\to Y$ is surjective. For each $y$ [choose](/read/dev.set.maps.choice.hats-in-a-line) one $x$ with $s(x)=y$. This is a map $Y\to X$, and it is injective, since $y$ can be found again as $s(x)$. Now each set fits into the other, so by the theorem of [Cantor, Schröder and Bernstein](/read/dev.set.match.two-parts.disc-and-square) there is a bijection, against the assumption.
:::

Let $I$ be any set, finite or infinite. For each $i\in I$ let two sets with $|X_i|<|Y_i|$ be given. The *sum* of the sets $X_i$ puts them all side by side, [without common elements][^side]. The *product* of the $Y_i$ consists of all ways to choose one element from each $Y_i$, one for each $i$.

[^side]: If the sets have common elements, take copies. An element of the sum is then a pair $(i,x)$ with $x\in X_i$.

:::atom set.size.konig-sum | König's inequality
If $|X_i|<|Y_i|$ for all $i\in I$, then the sum of all $X_i$ is smaller than the product of all $Y_i$.
:::

*Proof.* First, *no map from the sum reaches the whole product.* Let $F$ be any map from the sum to the product. For each $i$ look only at the elements of $X_i$ and at their choices in the column $Y_i$. This is a map $X_i\to Y_i$, and it is not surjective. So [choose][^ac] an element $y_i\in Y_i$ that it leaves out. All these $y_i$ together are one element of the product, and it is not a value of $F$. For an element of $X_i$ disagrees with it in the column $i$.

Secondly, *the sum fits into the product*. Choose for each $i$ an injective map $X_i\to Y_i$. It is not a bijection, so its values are not the whole of $Y_i$. Let us think of $X_i$ as the part of $Y_i$ that they form. Choose $z_i\in Y_i$ outside this part. Send $x\in X_i$ to the choice that takes $x$ in the column $i$ and $z_j$ [in all other columns][^step]. From this choice one can read off $i$, since only there it does not take the $z$. And then one reads off $x$.

So there is an injective map from the sum to the product, and no bijection.

[^ac]: If $I$ is infinite, infinitely many choices are made here at once, and in general there is no rule for them. They are allowed by the *axiom of choice*. In the second half it is used again, for the injective maps and for the elements $z_i$.

[^step]: ![step]
  Four columns $Y_1,\dots,Y_4$ with their parts $X_1,\dots,X_4$ shaded. The element $x$ of $X_3$ goes to the choice that leaves the shaded parts in every column except the third.

The inequality bears the name of the Hungarian mathematician Julius König.

:::pause
What does the theorem say if every $X_i$ has exactly one element and every $Y_i$ exactly two?
+++
The sum has one element for each $i$, so it has the size of $I$. Call one element of each $Y_i$ *yes* and the other *no*. (If $I$ is infinite, this is a choice again.) Then an element of the product says yes or no to each $i$, so the product has the size of $\mathcal P(I)$. The theorem says that $|I|<|\mathcal P(I)|$. This is Cantor's theorem, and the proof becomes his proof: every element of $I$ is a family of one, and it is contradicted at its own place.
:::

::drills columns

## What the line is not made of

Colour every point of a square dark or light, in any way, as wildly as you like. *Then there are as many dark points, or as many light points, as points in the whole square.* One glance at the vertical lines is enough.

:::figure colours
On the left, one vertical line is dark from end to end. On the right there is no such line. So every vertical line has a light point, and one is marked on each of those drawn.
:::

If some vertical line is dark throughout, the dark points contain a whole segment. If there is no such line, every vertical line has a light point. Choose one on each. Points on different lines are different, so there are at least as many light points as vertical lines, and these are as many as the points of a side. And [a side has as many points as the square](/read/dev.set.size.continuum.weaving-two-decimals).

Say it once more in other words. Either the dark points come to *every height*, or the light points come to *every place from left to right*. So each colour has a coordinate of its own, at which we look: the height for dark, the place from left to right for light.

What if there are endlessly many colours, one for each natural number? Then we should like to have points with endlessly many coordinates, one for each colour. But we do have them. The sequences of real numbers are as many as the real numbers. So let us colour the *sequences* $(x_0,x_1,x_2,\dots)$ with the colours $0,1,2,\dots$

For each $n$ look only at the sequences of the colour $n$, and only at their member $x_n$. If for some $n$ every real number occurs there, then there are at least as many sequences of this colour as real numbers, and more there cannot be. If this happens for no $n$, each colour $n$ leaves out some real number $y_n$. Choose one for each $n$. Then the sequence $(y_0,y_1,y_2,\dots)$ of these numbers has none of the colours, although every sequence has one. This is König's proof, and every colour has the line itself as its partner.

> If the line is cut into countably many parts, one of the parts is as large as the line.

We knew already that not all parts can be countable, since a list of countable sets makes [only a countable set](/read/dev.set.match.next-fraction.no-fraction-twice). But perhaps there are sets that are larger than any list and still smaller than the line. [It does not matter][^ch]. The line cannot be put together from countably many of these either.

[^ch]: Whether there are any cannot be decided from the usual axioms, if these are free of contradictions. They forbid some possibilities, however. This is one of them.

::drills line

## A tower

In the last proof only one thing was special to the line: that it has no more sequences than elements. So the line is not made of countably many smaller parts. Now turn this round: what *is* made of such parts must have more sequences than elements.

> Let the infinite set $X$ be a union of countably many sets that are all smaller than $X$. Then $X$ has more sequences than elements.

For the proof give $X$ itself as a partner to every part. The product $X\times X\times\dots$ is the set of the sequences. By König's inequality no map from the sum of the parts reaches all sequences. So no map from $X$ does this either, since every element of $X$ comes from a part. And there are at least as many sequences as elements, since $(x,x,x,\dots)$ is one for each $x$.

The natural numbers are such a union, of sets with one element each. So here is a reason why sequences enlarge $\mathbb N$, and it does not say that $\mathbb N$ is small. Are there large sets of this kind? One can build them. Let
$$X_0=\mathbb N,\quad X_1=\mathcal P(X_0),\quad X_2=\mathcal P(X_1),$$
and so on without end. Each storey is [larger than the one below](/read/dev.set.match.missing-set.never-on-the-list). Let $T$ be [the whole tower][^tower], the sum of all storeys. So its elements are the pairs $(n,x)$ with $x\in X_n$, and every storey has a copy in it. No storey is as large as the tower, since the next storey is larger and has a copy in the tower too.

[^tower]: ![tower]
  Above $X_0$, every storey consists of all subsets of the one below. The second storey, $X_1$, is as large as the line. There is no top storey.

So $T$ is [a union of countably many smaller sets][^cof], and it has *more sequences than elements*. It is also much larger than the line, because already $X_2$ is.

[^cof]: *The usual name.* The size of an infinite set that is made of countably many smaller ones is said to have *countable cofinality*. The size of our tower is called $\beth_\omega$, "beth omega".

:::atom set.match.eg-tower | A set with more sequences than elements
Let $X_0=\mathbb N$, let $X_{n+1}$ be the set of all subsets of $X_n$, and let $T$ be the sum of all $X_n$, that is, the set of all pairs $(n,x)$ with $x\in X_n$. Then $T$ is larger than $\mathbb R$, and there are more sequences in $T$ than elements of $T$.
:::

Which is the rule, then, and which the exception? *Neither.* That $\mathbb N$ is small was not the reason. One can begin the tower with any set, and so beyond every size there are sets of this kind. And beyond every size there are also sets like the line, as the last problem shows.

:::recall guess
It is not a matter of being large. Some sets that are larger than the line have room for all their sequences, and others have not.
:::

With *pairs* in place of sequences nothing of this kind can happen. An infinite set is never enlarged [by a second copy or by all its pairs](/read/dev.set.size.square.blind-to-the-plane).

:::pause no
Does it follow that *every* set with more sequences than elements is a union of countably many smaller ones?
+++
No. We have shown one direction only. The other one does not follow, and one cannot prove it from the usual axioms, if these are free of contradictions. If there are sizes between $\mathbb N$ and the line, the smallest uncountable one is a counterexample. It has more sequences than elements, because the rows of zeros and ones are already more. But a union of countably many smaller, that is, countable sets is countable.
:::

::drills tower

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If each family is too small for its own column, there is a choice from all columns that nobody has made. This is Cantor's diagonal with families in place of single rows.
- König's inequality: if every $X_i$ is smaller than its partner $Y_i$, then all $X_i$ together are smaller than the product of all $Y_i$.
- If the line is cut into countably many parts, one of them is as large as the line.
- An infinite set that is a union of countably many smaller sets has more sequences than elements. The tower of the sets of subsets is an example, and it is larger than the line.
:::

## Problems

:::write memory proof | From memory
The real numbers are divided into countably many sets $X_0,X_1,X_2,\dots$ Prove that one of them has the size of $\mathbb R$. You may use that there is a bijection between $\mathbb R$ and the set of all sequences of real numbers.
+++ hint
Suppose that none has. Then no map $X_n\to\mathbb R$ is surjective.
+++ hint
By the bijection, each real number *is* a sequence. Look for a sequence that is in no $X_n$.
+++
Let $F$ be a bijection from $\mathbb R$ to the set of all sequences of real numbers. Suppose that no $X_n$ has the size of $\mathbb R$. Then $X_n$ is smaller than $\mathbb R$, and there is no surjective map $X_n\to\mathbb R$.

For each $n$ consider the map that sends $x\in X_n$ to the $n$-th member of the sequence $F(x)$. It is not surjective. So choose a real number $y_n$ that is not a value. Let $y=(y_0,y_1,y_2,\dots)$. As $F$ is surjective, there is a real number $x$ with $F(x)=y$. This $x$ lies in some $X_n$. Then $y_n$ is the $n$-th member of $F(x)$, although $y_n$ was no such value. This is a contradiction.
:::

::problem x.set.match.calm
