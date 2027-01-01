---
id: dev.set.choice.symmetry.finitely-many-names
title: How can one show that a choice cannot be made?
status: draft
commission: docs/commissions/trust-2026-12/15-choice.md, the reading "what-cannot-be-chosen" of the inquiry "choice" in docs/proposals/levels
checks: dev.set.choice.symmetry.finitely-many-names/checks/
mathematics: dev.set.choice.symmetry.finitely-many-names/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

There is an endless row of pairs of socks, one pair for each of the numbers $0, 1, 2, \dots$ The two socks of a pair look exactly alike. Somebody wants to take one sock from every pair, all at once.

With shoes one says “the left one”. For socks nobody has ever found such a rule. But people have failed to find many things that were found later.

:::write guess line
Could one *prove* that there is no way to choose? What would such a proof have to look at? Write one line.
:::

One cannot go through all rules and refute them one after the other. One has to find something that all rules have in common.

## Swap a pair

Suppose that you describe a set of socks to a friend on the telephone. You may point at single socks beforehand and give them names, “Anna”, “Bert” and so on, but your description must come to an end, so you can name only finitely many. Your friend has the same row of socks in front of them.

While you speak, somebody [exchanges the two socks][^swap] of a pair in which no sock has a name. Neither of you can notice it. Whatever set you have described, it is still the same set.

[^swap]: ![swap]
  The pair with the number $2$ is swapped. A set that contains both of its socks, or neither, stays what it is. A set with exactly one of them becomes another set.

So here is something that all describable sets have in common. Each of them is left alone by every swap outside of finitely many pairs. Try it with a set of your own.

::live set-choice/own-set

:::pause
Somebody has one sock from each pair in their set. How many names would they need to describe it?
+++
More than any finite number. If finitely many socks have names, some pair has none. Swap it. The set had one of the two socks, and now it has the other one. So it is not left alone, and the names were not enough.
:::

This is the whole idea, and the rest is care. For now we have shown something about descriptions on the telephone. We want to know something about sets.

## A world for such sets

A *swap* exchanges the socks in some of the pairs, perhaps in infinitely many at once. It moves every set of socks, and also every set of such sets, and so on: a set is moved by moving its elements. A set in which no sock occurs anywhere, such as the number $7$ or the set of all real numbers, is not moved at all.

Let us keep only those sets that can be described with finitely many names, and see whether one can do mathematics with them.

:::atom logic.symmetric.things | The world of symmetric sets
A set is *symmetric* if there are finitely many pairs such that every swap that leaves these pairs alone leaves the set as it is.

The world $\mathcal S$ consists of the socks and of all sets that are symmetric, whose elements are socks or symmetric sets, whose elements are again of this kind, and so on down.

- With two sets, $\mathcal S$ contains the set that has them as its elements. With a set $x$ it contains the union of the sets in $x$, the set of all those subsets of $x$ that belong to $\mathcal S$, and every part of $x$ that a formula about $\mathcal S$ cuts out.
- The sequence of the pairs belongs to $\mathcal S$.
- No function in $\mathcal S$ chooses one sock from each pair.
:::

:::pause
Why is it not enough to ask that the set itself is symmetric? Look at the set $C$ of *all* ways to choose one sock from each pair.
+++
Every swap turns a way to choose into another way to choose. So every swap leaves $C$ as it is, and $C$ is symmetric, without a single name. But no element of $C$ is symmetric. If we admitted $C$, our world would contain a set and not its elements. Inside the world $C$ would look empty, and yet it would differ from the empty set.
:::

The sequence of the pairs needs no names: a swap sends each pair to itself. So inside this world there is a sequence of pairs, everybody there can speak of it, each pair has two socks, and still there is no set that takes one from each. The proof is the one about the telephone.

:::write no-choice proof | No choice
Let $t$ be a function that assigns to each number $n$ a sock $t(n)$ of the pair number $n$. Show that $t$ is not symmetric. The function is the set of all pairs $(n, t(n))$.
+++ hint
Suppose that finitely many pairs of socks are enough for $t$. What does a swap of one other pair do to $(n, t(n))$?
+++
Suppose that $t$ is left alone by every swap that leaves the pairs with numbers in a finite set $D$ alone. Take a number $n$ outside $D$, and swap only the pair number $n$. This swap moves $(n, t(n))$ to $(n, s)$, where $s$ is the other sock of the pair. Since $t$ is left alone, $(n, s)$ belongs to $t$ as well. But $t$ is a function and has only one value at $n$. So $s = t(n)$, a contradiction.
:::

:::pause no
In this world take the set of all socks. Is there in $\mathcal S$ a list $s_0, s_1, s_2, \dots$ in which every sock occurs?
+++
No. With such a list one could choose from every pair: take the sock that comes first in the list. This rule is a formula, so the choice would belong to $\mathcal S$. In this world a union of a sequence of pairs is [no countable set][^union].
:::

[^union]: Seen from outside, the socks can of course be numbered. The numbering is a set too, but it is one of those that we did not admit.

::drills world

## Three are easy

Is every infinite choice impossible in this world? Let a set $F$ in $\mathcal S$ be given whose elements are sets with *three* elements each. They may be made of socks in any complicated way.

Let us look at one of them, $P = \{x, y, z\}$. Some swaps leave $P$ as it is, as a set, and move its three elements among themselves. If one does a swap twice, everything is back.

:::pause
Is there an element of $P$ that stays where it is under *all* swaps that leave $P$ as it is?
+++
Yes. These swaps can be done one after another in any order, and each of them done twice does nothing. The number of places to which they can move one element is then [a power of two][^orbit]: $1$, $2$, $4$ and so on. The three elements fall into groups of this kind. If no group had only one element, their number would be even. So somebody is alone in a group.
:::

[^orbit]: The places of $x$ correspond to the classes of swaps, where two swaps count as the same if they move $x$ to the same place. These classes form a finite group in which every element is its own inverse. Such a group has $2^k$ elements.

:::figure three
Three sets of three. The swaps that leave a set as it is may exchange two of its elements, but never all three in a circle. Somebody is always left alone.
:::

So in a set of three, one element can be distinguished. To do this for all sets of $F$ in such a way that the result is symmetric, go through $F$ family by family, where a family consists of all sets into which the admitted swaps can move one of them. In one set $P$ of each family take an element that stays where it is. [Then carry it][^carry] to the other sets of the family with the same swaps that carry $P$ there.

[^carry]: Two swaps may carry $P$ to the same set. Then they differ by a swap that leaves $P$ as it is, and this one does not move the chosen element. So both carry it to the same place. To take one set and one element for each family we choose without a rule, outside of the world $\mathcal S$. The result lies inside.

The same works for sets of $5$, of $7$, of any odd number of elements.

:::pause
Now turn the matter round. Instead of pairs there are sets of three things in a row, and in each of them the three things can be turned in a circle. Which choices are possible in the world of the sets that are symmetric for such turns?
+++
There is no choice from the sets of three things in the row, for the same reason as before: turn one of them that has no name. But one can choose from every family of *pairs*. A turn done three times does nothing, so the number of places of one element is $1$, $3$, $9$ and so on. In a pair nobody can have three places. So each of the two stays where it is under all turns that leave the pair as it is.
:::

:::atom logic.symmetric.things | One prime number at a time
Let $r$ be a prime number, and let there be a row of sets of $r$ things that can be turned in a circle, each set by itself. In the world of the symmetric sets no function chooses one thing from each set of the row. But if $m \ge 1$ is not divisible by $r$, every set in this world whose elements are sets with $m$ elements has a choice function there.
:::

Compare this with a fact that needs no symmetry. Whoever can choose from every pair can choose [from every set of four](/atom/set.choice.pairs-to-four): the four things have six pairs, and the six votes cannot be shared equally among them. So one may ask whether choices from all pairs give choices from all sets of three. In the world with the circles of three every family of pairs has its choice, and the threes have none.

::drills sizes

## What are socks made of?

One objection is left, and it is serious. In the usual theory of sets there are no socks. Everything is a set, and two sets with the same elements are equal. So the two socks of a pair are different sets, one of them has an element that the other one has not, and perhaps one can tell them apart by looking inside.

Abraham Fraenkel had the idea with the swaps in 1922. It took forty years until somebody could do the same with sets alone. Paul Cohen [did it in 1963][^cohen]. His socks are bags, and in each bag there are infinitely many sequences of zeros and ones. They are entirely new, so that no description can say more of them than finitely many digits.

[^cohen]: P. J. Cohen, [*The independence of the continuum hypothesis*](https://doi.org/10.1073/pnas.50.6.1143), 1963. Fraenkel's paper is *Der Begriff "definit" und die Unabhängigkeit des Auswahlaxioms*, 1922.

:::pause
Why does it not help to look into the two bags?
+++
Whatever finite piece of a sequence you find in one bag, there is a sequence with the same piece in the other one, even infinitely many. So nothing that depends on finitely many digits of finitely many sequences distinguishes the bags. To name single sequences does distinguish them, but this is one of the finitely many names that are allowed.
:::

How such sequences are added to a universe is [a longer story](/atom/logic.forcing.names). But what they do can be seen well in another question.

## A lamp that notices every switch

A lamp has one switch for each of the numbers $0, 1, 2, \dots$ Whatever the positions of all the switches are, if one of them is turned, the lamp changes: it goes on if it was off, and off if it was on. For ten switches this is easy, count whether the number of switches that are up is even. For endlessly many there is such a lamp too, [if one may choose][^lamp] infinitely often.

[^lamp]: Put two positions of all switches into one class if they differ at finitely many switches only. Choose one position in each class. The lamp is on if the present position differs from the chosen one at an odd number of switches.

Now let the switches stand like a new sequence $u$ of zeros and ones, one that was added to the universe. Is the lamp on or off? If the lamp belongs to a world of describable things, there is an answer, and there must be a reason for it. The reason is a [finite piece of information][^piece] about $u$: *the switches $0$ to $99$ stand so and so, therefore the lamp is on*. But then turn the switch $100$. The information is as true as before. So the lamp is still on.

[^piece]: ![piece]
  What is known about $u$ are finitely many places. Outside of them any place can be changed, and what follows from the known places still follows.

:::atom set.choice.overlook | If every set overlooks something
Say that a set $A$ of sequences of zeros and ones *overlooks almost all places at $u$* if there is a finite set $K$ of places such that every sequence that differs from $u$ in only finitely many places, none of them in $K$, belongs to $A$ exactly if $u$ does.

Suppose that for every sequence $A_0, A_1, A_2, \dots$ of sets of sequences there is one $u$ at which each $A_k$ overlooks almost all places. Then there is no lamp with endless switches.
:::

:::atom logic.symmetric.overlook | A universe in which this is so
Start with a countable model $M$ of the axioms with choice, add infinitely many new sequences, and keep the sets whose description is not affected by finitely many changes in all but finitely many of these sequences. In the result all axioms of set theory without the axiom of choice are true, and every sequence of sets of sequences overlooks almost all places at some $u$.
:::

So in this universe there is no lamp. The same happens to the hats. Infinitely many people stand in a line, each with a black or white hat, each sees all hats but their own, and all say a colour at the same moment. [With choice](/atom/set.size.hats) they have a plan by which only finitely many are wrong, whatever the hats are.

:::write hats proof | No plan
Suppose, as in the statement on sets that overlook something, that for every sequence $A_0, A_1, \dots$ of sets of sequences there is one $u$ at which each $A_k$ overlooks almost all places. Show that the people have no plan by which, for all hats, only finitely many of them are wrong.
+++ hint
Let $A_k$ be the set of all sequences of hats for which everybody from number $k$ on is right.
+++
Suppose that there is a plan, and let $A_k$ be the set of all sequences of hats for which everybody from number $k$ on is right. Take $u$ as supposed. If the hats are $u$, only finitely many people are wrong, so $u$ belongs to $A_k$ for some $k$. This $A_k$ overlooks all places outside a finite set $K$ at $u$. Take a person with a number $m \ge k$ outside $K$, and change only the hat of $m$. The new sequence belongs to $A_k$ too. So $m$ is right both times. But $m$ does not see their own hat, so $m$ says the same colour both times, and the hat has changed. This is a contradiction.
:::

::drills overlook

## What has been proved

We have worlds in which choice fails. What does this say about proofs? Whatever is proved from the axioms is true in every world in which the axioms are true. In such a world without choice there is no choice, so there cannot be a proof of it. One has to be careful with one point: to build the world one needs a model of the axioms to begin with, and the axioms do not prove that there is one, unless they contradict each other. But a proof uses only finitely many axioms, and for finitely many a model [can be found](/atom/logic.sets.reflection).

:::atom logic.symmetric.choice-unprovable | The axiom of choice cannot be proved
Suppose that the usual axioms of set theory without the axiom of choice do not contradict each other. Then one cannot prove from them

- the axiom of choice,
- that there is a lamp with endless switches, or a plan for the hats,
- that every vector space has a basis,
- that every family of sets of three has a choice function, even if one adds as an axiom that every family of pairs has one.

And with the axiom of choice there is no formula of which one could prove that it describes one single lamp.
:::

The third line needs one more thought. Andreas Blass showed in 1984 that [bases for all vector spaces](/atom/set.choice.bases) already give the whole axiom of choice. So where choice fails, some space has no basis.

:::recall guess
A proof that something cannot be chosen does not look at the ways to choose. It looks for what every description leaves alone, and shows that a choice would not be left alone.
:::

The axiom of choice cannot be refuted either. For this one makes the universe [as small as possible](/atom/logic.sets.constructible-zf) instead of adding something to it. Kurt Gödel did so in 1938. So the other axioms leave the matter open.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that something cannot be named, find a symmetry that moves it and leaves alone everything that has a name.
- A description is finite. Among infinitely many things that look alike there is always one of which it does not speak.
- Whether one can choose depends on numbers. Where things can only be exchanged in twos, a set with an odd number of elements has one that stays where it is.
- An impossible proof is shown by a world: all axioms hold there, and the claim does not.
:::

## Problems

::problem x.set.choice.additive-overlook

:::write mixed proof | Twos and threes
In an endless row there are both infinitely many pairs and infinitely many sets of three things. The things of each pair can be exchanged, and the things of each set of three can be turned in a circle, each by itself. The world $\mathcal S$ consists again of what is symmetric, all the way down: finitely many pairs and threes are enough for each set.

1. For which numbers $m \ge 1$ does every sequence in $\mathcal S$ of sets with $m$ elements have a choice function in $\mathcal S$?
2. In which world with one kind of sets in the row can one choose from every family of sets with four elements, but not from every family of sets with six?
+++ hint
For the first question, put pairs and threes together. Which numbers are sums of twos and threes?
+++ hint
For the second question, a prime number has to divide one of the two and not the other.
+++
1. Only for $m = 1$. Every $m \ge 2$ is a sum $2a + 3b$ with whole numbers $a, b \ge 0$: take $b = 0$ if $m$ is even and $b = 1$ if $m$ is odd. For each $n$ let $S_n$ be a union of $a$ pairs and $b$ threes from the row, always the next ones that have not been used. The sequence of the $S_n$ is left alone by all swaps and turns. Suppose that a function $t$ in $\mathcal S$ chooses $t(n) \in S_n$. Finitely many pairs and threes are enough for $t$. Take $n$ so large that $S_n$ contains none of these, and move only the pair or the three in which $t(n)$ lies. Then $t$ is left alone, but $t(n)$ is moved, a contradiction. For $m = 1$ take the only element.

2. In the world of the sets of three. By the theorem on prime numbers with $r = 3$ one can choose from every family of sets of four, because $4$ is not divisible by $3$. If one could choose from every family of sets of six, one could also choose from the threes in the row: replace each three $T$ by the set of all pairs $(x, i)$ with $x \in T$ and $i \in \{0, 1\}$. This set has six elements. Choose one, and forget the $i$.
:::
