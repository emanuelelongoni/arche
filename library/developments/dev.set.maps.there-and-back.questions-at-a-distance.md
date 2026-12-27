---
id: dev.set.maps.there-and-back.questions-at-a-distance
title: What does a map do to the subsets of a set?
status: draft
commission: the reading "there-and-back" of the inquiry "maps" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.maps.there-and-back.questions-at-a-distance/checks/
mathematics: dev.set.maps.there-and-back.questions-at-a-distance/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Square the numbers $-3, -2, -1$, and square the numbers $1, 2, 3$. The two sets have no number in common. But their squares are the same: $1$, $4$ and $9$. [What was apart has fallen together][^squares].

[^squares]: ![squares]
  The integers from $-4$ to $4$, and below them their squares. The two shaded sets have the same squares.

Now go the other way. Take two sets of squares with nothing in common, $\lbrace 1, 4 \rbrace$ and $\lbrace 9, 16 \rbrace$. The integers whose squares lie in the first set are $-2, -1, 1, 2$. Those whose squares lie in the second are $-4, -3, 3, 4$. Again they have nothing in common. Was this luck?

:::pause no
Take any two sets of numbers that have no number in common. Collect all integers whose squares lie in the first set, and all integers whose squares lie in the second. Can some integer be in both collections?
+++
An integer has only one square. If this lies in the first set, it does not lie in the second.

Nothing here is about squares. The same happens with every map, because an element has only one value.
:::

So a map can carry sets in two directions, and backwards it seems to be better behaved. How much better?

:::write guess line
Forwards, two sets that were apart may meet. What else can go wrong forwards, and what can go wrong backwards? Guess in one line.
:::

## Forwards and backwards

If every element of $A$ is an element of $X$, then $A$ is a [*subset*][^subset] of $X$, written $A \subseteq X$. From two subsets one makes others:

- the *union* $A \cup A'$ of all elements that lie in $A$ or in $A'$, or in both;
- the *intersection* $A \cap A'$ of all elements that lie in $A$ and in $A'$;
- the *complement* $X \setminus A$ of all elements of $X$ that do not lie in $A$.

[^subset]: Among the subsets of $X$ are $X$ itself and the empty set $\varnothing$. Two sets are equal exactly if each is a subset of the other, and this is how one usually proves that they are. Sets whose intersection is empty are called *disjoint*.

:::aloud
$A \cup A'$ | A union A prime
$A \cap A'$ | A intersection A prime
$X \setminus A$ | X without A
$A \subseteq X$ | A is a subset of X
:::

:::atom grp.homs.image-and-preimage | Image and preimage
Let $f : X \to Y$ be a map.

The *image* of a subset $A \subseteq X$ is the set of all values $f(a)$ with $a \in A$. It is written $f(A)$, and it is a subset of $Y$.

The *preimage* of a subset $B \subseteq Y$ is the set of all $x \in X$ with $f(x) \in B$. It is written $f^{-1}(B)$, and it is a subset of $X$.
:::

:::aloud
$f(A)$ | the image of A under f
$f^{-1}(B)$ | the preimage of B under f
:::

The sign $f^{-1}(B)$ is dangerous. It looks as if [$f$ could be undone][^undo], but nothing of the kind is meant. Every map has preimages. If $f$ sends every integer to its square, then $f^{-1}(\lbrace 1, 4 \rbrace) = \lbrace -2, -1, 1, 2 \rbrace$, though $f$ cannot be undone. A preimage may also be empty: $f^{-1}(\lbrace 2, 3 \rbrace) = \varnothing$.

[^undo]: A map $f : X \to Y$ is *injective* if it takes no value twice, and *surjective* if every element of $Y$ is a value. If it is both, [it has an inverse](/read/dev.set.maps.composite.the-way-back) $f^{-1} : Y \to X$. Then $f^{-1}(B)$ can be read in two ways, and both give the same set.

::drills carry

## Why backwards is better

Whether $x$ lies in $f^{-1}(B)$ depends on one thing only: whether $f(x)$ lies in $B$. So a question about $x$ has become a question about $f(x)$, and it has only been asked somewhere else.

Let us take this seriously. A subset $B$ of $Y$ is a question that every element of $Y$ answers with yes or no: *do you lie in $B$?* Write $1$ for yes and $0$ for no. Then the subset is described by a map $\chi_B : Y \to \lbrace 0, 1 \rbrace$ (read "chi"). And the preimage is found by [asking after one has gone][^question].

[^question]: ![question]
  First $f$, then the question. The dark points of $Y$ form $B$. The points of $X$ that arrive at $1$ form the preimage of $B$.

:::atom set.maps.subsets-as-maps | A subset is a map to two answers
For a subset $A$ of $X$ let $\chi_A : X \to \lbrace 0, 1 \rbrace$ be the map with $\chi_A(x) = 1$ if $x \in A$, and $\chi_A(x) = 0$ if not.

Every map from $X$ to $\lbrace 0, 1 \rbrace$ is $\chi_A$ for exactly one subset $A$, namely for the set of all $x$ with the value $1$.

If $f : X \to Y$ is a map and $B \subseteq Y$, then

$$\chi_{f^{-1}(B)} = \chi_B \circ f .$$

Here $\chi_B \circ f$ means: first $f$, then $\chi_B$.
:::

A map to $\lbrace 0, 1 \rbrace$ and the set of points with the value $1$ tell the same thing, so there is nothing more to prove in the middle sentence. For the last one, both sides are $1$ at $x$ exactly if $f(x) \in B$.

Now the good behaviour explains itself. To lie in $B \cup B'$ is to answer yes to at least one of two questions, to lie in $B \cap B'$ is to answer yes to both, and to lie in the complement of $B$ is to answer no. If one asks these questions at $f(x)$, the answers are combined there in the same way as at any other point. So

$$\begin{aligned} f^{-1}(B \cup B') &= f^{-1}(B) \cup f^{-1}(B') , \\ f^{-1}(B \cap B') &= f^{-1}(B) \cap f^{-1}(B') , \\ f^{-1}(Y \setminus B) &= X \setminus f^{-1}(B) . \end{aligned}$$

So it was no luck that disjoint sets had disjoint preimages. And this holds for *everything* that can be decided at each point from the answers of this point. The set of the points that lie in exactly one of $B$ and $B'$ is respected too, and one need not check it.

:::note
*Whoever carries questions.* In topology a set comes with some subsets that are called *open*. The maps that one admits there are those for which [preimages of open sets are open](/read/dev.top.limits.continuity.open-sets-only). That one goes backwards is no accident. And open sets, too, [are the continuous maps to a certain space with two points](/read/dev.top.sierpinski.restore.two-point-maps).
:::

::drills questions

## Why forwards is worse

When does $y$ lie in $f(A)$? Exactly if there is *some* $a$ in $A$ with $f(a) = y$. This is not a question that is put to one point. One has to search, and for different sets one may find different points.

With unions this does no harm. If there is such a point in $A \cup A'$, it lies in $A$ or in $A'$, and conversely. So $f(A \cup A') = f(A) \cup f(A')$. For intersections it is tempting to argue in the same way: *let $y$ lie in $f(A)$ and in $f(A')$. Then $y = f(a)$ with $a$ in $A$, and with $a$ in $A'$. So $a$ lies in both.* But the $a$ that was found in $A$ and the $a$ that was found in $A'$ need not be the same. For $y = 9$ one search may end at $3$ and the other at $-3$.

What remains is one half. If $a$ lies in both sets, then $f(a)$ lies in both images.

:::atom grp.order.image-and-preimage | What images respect
Let $f : X \to Y$ be a map, and let $A, A' \subseteq X$. Then

$$\begin{aligned} f(A \cup A') &= f(A) \cup f(A') , \\ f(A \cap A') &\subseteq f(A) \cap f(A') . \end{aligned}$$

In the second line one has equality for all $A$ and $A'$ exactly if $f$ is injective.
:::

If $f$ is injective, the two searches must end at the same point, and the tempting argument is right. If $f$ is not injective, there are $x \ne x'$ with $f(x) = f(x')$. Take $A = \lbrace x \rbrace$ and $A' = \lbrace x' \rbrace$. They are disjoint, and their images are equal and not empty.

::live set-maps/subsets show=meet

For complements not even one half remains. Compared with $f(X \setminus A)$, the complement of $f(A)$ may have too many elements, or too few, or both at once, and it is worth finding out when.

::drills forwards

## There and back

Send $A$ to $Y$, and collect everything that arrives in the same places. We get $f^{-1}(f(A))$. Is it $A$ again? [For the squares, $\lbrace 3 \rbrace$ becomes $\lbrace 9 \rbrace$ and then $\lbrace -3, 3 \rbrace$][^round]. We have brought along everything that the map cannot tell apart from a point of $A$.

[^round]: ![round]
  Dark: where one begins. On the left $-3$ is added on the way back. On the right $5$ is lost.

Now begin on the other side. The preimage of $\lbrace 4, 5 \rbrace$ is $\lbrace -2, 2 \rbrace$, and the image of this is $\lbrace 4 \rbrace$. The elements that are not values are lost.

:::atom set.maps.there-and-back | Going there and back
Let $f : X \to Y$ be a map, $A \subseteq X$ and $B \subseteq Y$.

- $f(A) \subseteq B$ holds **exactly if** $A \subseteq f^{-1}(B)$ holds.
- $A \subseteq f^{-1}(f(A))$. One has equality for every $A$ exactly if $f$ is injective.
- $f(f^{-1}(B))$ consists of the elements of $B$ that are values of $f$. This is $B$ for every $B$ exactly if $f$ is surjective.
:::

The first sentence is the heart of it, and it needs no proof but a translation. Both sides say that $f(a) \in B$ for every $a \in A$. The left side says it of the values, and the right side of the points.

Yet it is a strange sentence. In general, image and preimage do not undo each other. But *they answer each other*: a question about where $A$ lands can be exchanged for a question about where $A$ is. And whoever knows only this can already find out much. For $B$ take $f(A)$. The left side is then true, so the right side is, and $A \subseteq f^{-1}(f(A))$. For $A$ take $f^{-1}(B)$. Now the right side is true, and so $f(f^{-1}(B)) \subseteq B$.

For the two equalities look at single points. If $f$ is injective and $f(x) = f(a)$, then $x = a$, so nothing new is brought along. If $f(x) = f(x')$ with $x \ne x'$, then $\lbrace x \rbrace$ comes back with $x'$ in it. On the other side, the elements of $f(f^{-1}(B))$ are the values that lie in $B$. If every element of $Y$ is a value, this is all of $B$. If some are not, take $B = Y$, and these are lost.

::live set-maps/subsets show=round

:::pause
Go there, back, and there again: $f\bigl(f^{-1}(f(A))\bigr)$. The way back may have made $A$ larger. Is the image now larger too?
+++
No. The points that were brought along have the same values as points of $A$. One can also argue without points. Let $A' = f^{-1}(f(A))$. We have $A \subseteq A'$, and $A' \subseteq f^{-1}(f(A'))$ holds for $A'$ as for every set. So $A \subseteq f^{-1}(f(A'))$, and this says $f(A) \subseteq f(A')$. And $f(f^{-1}(B)) \subseteq B$ for $B = f(A)$ says $f(A') \subseteq f(A)$. So the third journey brings nothing new.
:::

Two directions that answer each other in this manner form a *Galois connection*. It is an idea that one meets again and again, [with groups][^groups] and [with equations][^equations], where all inclusions are reversed.

[^groups]: See [Which subgroups does a quotient have?](/read/dev.grp.homs.correspondence.subgroups-of-a-quotient) This is for later. A quotient of a group is an image of it, and its subgroups match those subgroups above that come back unchanged.

[^equations]: Send a set of points to the equations that hold at all of them, and a set of equations to its solutions. More equations never have more solutions. See [the equations of a subspace](/read/dev.lin.dual.annihilator.equations-of-a-subspace).

::drills round-trips

:::recall guess
This is what you guessed. Forwards, points may fall together, and some points may never be reached. Backwards, a preimage may be empty though the set is not, but unions, intersections and complements are all respected.
:::

:::write whole-proof proof | When images respect intersections
Let $f : X \to Y$ be a map. Prove that $f(A \cap A') = f(A) \cap f(A')$ holds for all subsets $A$ and $A'$ of $X$ if and only if $f$ is injective.
+++ hint
An equality of sets consists of two inclusions. One of them holds for every map.
+++ hint
If $f$ is not injective, choose $A$ and $A'$ as small as possible.
+++
Let $y \in f(A \cap A')$. Then $y = f(a)$ for some $a$ that lies in $A$ and in $A'$. So $y$ lies in $f(A)$ and in $f(A')$. This holds for every map.

Let $f$ be injective, and let $y$ lie in $f(A)$ and in $f(A')$. Then $y = f(a)$ with $a \in A$, and $y = f(a')$ with $a' \in A'$. Since $f(a) = f(a')$, we have $a = a'$. So $a$ lies in $A \cap A'$, and $y \in f(A \cap A')$.

Let $f$ not be injective. Then there are $x \ne x'$ with $f(x) = f(x')$. Let $A = \lbrace x \rbrace$ and $A' = \lbrace x' \rbrace$. Then $A \cap A' = \varnothing$, and so $f(A \cap A') = \varnothing$. But $f(A) \cap f(A')$ contains $f(x)$. The sets are not equal.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A subset is a question with yes or no for an answer. To pull it back along a map is to ask it at the other end.
- If a condition speaks of one point, carry it backwards. If it says "there is some", be careful.
- When a proof finds one thing twice, ask whether it is the same thing.
- To show that $f(A)$ lies in $B$, show that every point of $A$ lies in the preimage of $B$.
- Two processes that do not undo each other may still answer each other, and that is often enough.
:::

## Problems

In the first problem "$k$ different values" means that $f(X)$ has $k$ elements. Its solution uses that a set with $k$ elements has $2^k$ subsets, because there are two answers for each element.

::problem x.set.maps.preimage-sets

:::write complements proof | Between two complements
Let $f : X \to Y$ be a map. Compare $f(X \setminus A)$ with $Y \setminus f(A)$.

1. Show that $f(X \setminus A) \subseteq Y \setminus f(A)$ holds for every $A \subseteq X$ if and only if $f$ is injective.
2. Show that $Y \setminus f(A) \subseteq f(X \setminus A)$ holds for every $A \subseteq X$ if and only if $f$ is surjective.
3. For which $f$ is $f(X \setminus A) = Y \setminus f(A)$ for every $A \subseteq X$?
+++ hint
In the first part, what does it mean that the inclusion fails? Some $y$ is a value at a point outside $A$ and also at a point in $A$.
+++ hint
For the second part try $A = \varnothing$ or $A = X$.
+++
1. The inclusion fails for $A$ exactly if some $y$ lies in $f(X \setminus A)$ and in $f(A)$. Then $y = f(x) = f(a)$ with $x \notin A$ and $a \in A$, so $x \ne a$, and $f$ is not injective. Conversely, if $f(x) = f(x')$ with $x \ne x'$, the inclusion fails for $A = \lbrace x \rbrace$.

2. Let $f$ be surjective and $y \notin f(A)$. There is an $x$ with $f(x) = y$, and it does not lie in $A$. So $y \in f(X \setminus A)$. Conversely, let the inclusion hold for $A = X$. It says $Y \setminus f(X) \subseteq f(\varnothing) = \varnothing$. So every element of $Y$ is a value.

3. By 1 and 2, both inclusions hold for every $A$ exactly if $f$ is injective and surjective, that is, *bijective*.
:::

:::write remainders proof | What a remainder knows
Somebody thinks of an integer $n$ and tells you only its remainder on division by $12$, a number from $0$ to $11$. For which whole numbers $d \ge 1$ can you always say whether $d$ divides $n$? Find all of them, and prove that there are no others.
+++ hint
Let $f$ send $n$ to its remainder. You can always answer exactly if the set of the multiples of $d$ is a preimage under $f$.
+++ hint
The numbers $0$ and $12$ have the same remainder.
+++
Exactly for the divisors of $12$, that is, for $1, 2, 3, 4, 6, 12$.

Let $d$ divide $12$. If $n$ has the remainder $r$, then $n = 12q + r$ for an integer $q$, and $d$ divides $12q$. So $d$ divides $n$ exactly if it divides $r$, and you know $r$.

Conversely, suppose that you can always answer. The numbers $0$ and $12$ have the same remainder, so they get the same answer. Every $d$ divides $0$. So $d$ divides $12$.

In other words, the set of the multiples of $d$ must contain, with each number, all the others that the map cannot tell from it. [What else a remainder keeps](/read/dev.nt.division.linear-congruence.what-remainders-keep) is a question of its own.
:::
