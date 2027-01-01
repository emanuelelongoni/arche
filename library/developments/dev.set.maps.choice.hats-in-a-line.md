---
id: dev.set.maps.choice.hats-in-a-line
title: What does a choice function give?
status: draft
commission: the reading "choose" of the inquiry "maps" in docs/proposals/levels, lane logic of docs/commissions/first-readings/README.md (issue 1288)
checks: dev.set.maps.choice.hats-in-a-line/checks/
mathematics: dev.set.maps.choice.hats-in-a-line/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Infinitely many people stand in a line. They have the numbers $0, 1, 2, 3$ and so on. Everybody wears a hat, and it is black or white. [Each person sees the hats of all who stand ahead][^line], that is, of all with a larger number. They do not see their own hat, nor the hats behind them. At a sign all of them say a colour at the same moment, and each hopes to name the colour of their own hat.

[^line]: ![line]
  Person $2$ sees the hats $3, 4, 5, \dots$ and does not know the hats $0$, $1$ and $2$.

Nobody learns anything about their own hat. The colours may have been chosen by an enemy, who knows what the people have agreed upon. But they may agree upon a plan beforehand.

:::write guess line
Can they make a plan by which, whatever the hats are, only finitely many of them are wrong? Guess yes or no, and say why in one line.
:::

It seems hopeless. We shall come back to it when we know what it means to choose.

## Shoes and socks

From infinitely many pairs of shoes, take one shoe of each pair. Say "the left one", and you are done. Now do it with infinitely many pairs of socks.

With shoes there is a *rule*. It names one shoe in every pair at once, and nobody has to go from pair to pair. In a pair of socks nothing says which is which. One can still take one sock from the first pair, one from the second, and one from the third.

:::pause
You are given infinitely many sets, and each of them is a non-empty set of numbers from $\mathbb{N} = \lbrace 0, 1, 2, \dots \rbrace$. Are these shoes or socks?
+++
Shoes. Take the smallest number of each set. The rule "the smallest" works for all of them at once.
:::

What we look for is an element of [the product][^product] of a family of sets. It has a second name, because it is also a map: it sends each index to the element that is chosen.

[^product]: A family $(X_i)_{i \in I}$ gives one set $X_i$ to each index $i$. Its product $\prod_i X_i$ is the set of all families $(x_i)_{i \in I}$ with $x_i \in X_i$ for every $i$. [How is a map known by its parts?](/read/dev.set.maps.by-parts.known-in-pieces)

:::atom grp.order.axiom-of-choice | Choice functions
Let $(X_i)_{i \in I}$ be a family of sets. A *choice function* for it is a family $(x_i)_{i \in I}$ with $x_i \in X_i$ for every $i \in I$.

The *axiom of choice* says: every family of non-empty sets has a choice function.
:::

Before we speak about this axiom, let us see how far one gets without it.

If there are only finitely many sets, no rule is needed. Take an element of the first set. This is allowed, for "the set is not empty" *means* that there is an element, and one may go on with "let $x$ be one". Then take an element of the second set, and so on. After finitely many steps every set has had its turn.

:::atom grp.order.finite-choice | Finitely many choices
Let $I$ be a finite set, and let $(X_i)_{i \in I}$ be a family of non-empty sets. Without the axiom of choice one can prove that it has a choice function.
:::

The words "and so on" stand for a proof by induction. If there are no sets, the empty family is a choice function. And if we have chosen from $n - 1$ of the sets, one more element is enough for $n$.

:::pause
Why not go on? *Having chosen from $n$ sets, one can always choose from one more. So one can choose from $X_1, X_2, X_3, \dots$ for ever, and in the end one has chosen from all.* Where is the mistake?
+++
There is no end. The induction proves for every number $n$ that one can choose from the first $n$ sets. The sequence of *all* choices is not one of these cases.

The same argument would prove that $\mathbb{N}$ is finite. The set $\lbrace 0 \rbrace$ is finite, and a finite set stays finite if one adds one more number. So $\lbrace 0, 1, \dots, n \rbrace$ is finite for every $n$. That is all that follows.
:::

::drills rules

## An axiom

So for infinitely many sets there is a gap. If a rule is known, all is well. If none is known, can one prove that there is a choice function all the same?

The other axioms about sets allow one to form certain sets out of given ones: the union of a family, the set of all subsets of a set, the set of the elements that have a given property. In each case one can say exactly what the new set consists of. If no rule is known, these axioms do not hand us a choice function, and it has turned out that there is no way round. *The axiom of choice cannot be proved from the other axioms, and it cannot be refuted.* We quote [this fact][^history] and do not prove it.

[^history]: Kurt Gödel [showed in 1938](https://doi.org/10.1073/pnas.24.12.556) that the axiom cannot be refuted, and Paul Cohen [in 1963](https://doi.org/10.1073/pnas.50.6.1143) that it cannot be proved. Both take for granted that the other axioms do not contradict each other.

Most mathematicians accept the axiom. It says something that one would like to be true, and without it much of mathematics would be more troublesome. But it is a good habit to notice where it is used. It is used where *infinitely many choices are made, at once or one after the other, and no rule says how*.

## You have used it already

[When can a map be undone?](/read/dev.set.maps.composite.the-way-back) If $f : X \to Y$ is surjective, one finds a map $h : Y \to X$ with $f \circ h = \mathrm{id}_Y$. For each $y$ one chooses an $x$ with $f(x) = y$. This is a choice from the family of the fibres.

Something similar happens with [classes][^classes]. For the remainders on division by $3$ one speaks of the numbers $0$, $1$, $2$ and not of three infinite sets. One has taken an element from each class. Here there are only three classes, and there is a rule. For other relations there may be neither. But there is a word for the result.

[^classes]: An equivalence relation cuts a set $X$ into classes. The set of the classes is $X/{\sim}$, and the projection sends each element to its class. [What does a map forget?](/read/dev.set.maps.quotient.what-a-map-forgets)

:::atom grp.order.transversal | One from each class
Let $\sim$ be an equivalence relation on a set $X$. A *transversal* is a subset of $X$ that contains exactly one element of each class.
:::

Undoing a map, taking a representative, choosing from sets: these are not three problems but [one picture][^one].

[^one]: ![one]
  Read it as a family of sets, and the dark points are a choice. Read it as a map to the line below, and they are a way back. Read the columns as classes, and they are a transversal.

:::atom grp.order.choice-formulations | Three ways to say it
Without the axiom of choice one can prove that the following statements are equivalent.

- Every family of non-empty sets has a choice function.
- Every surjective map $f : X \to Y$ has a right inverse, that is, a map $h : Y \to X$ with $f \circ h = \mathrm{id}_Y$.
- Every equivalence relation has a transversal.
:::

*From the first to the second.* The fibres of a surjective map are a family of non-empty sets. A choice function for it gives to each $y$ an element of the fibre over $y$, and this is a right inverse.

*From the second to the third.* The projection $\pi : X \to X/{\sim}$ is surjective. Let $s$ be a right inverse. Then $s(C)$ lies in the class $C$ and in no other. So the set of all $s(C)$ contains exactly one element of each class.

*From the third to the first.* Let $(X_i)$ be a family of non-empty sets. Put them side by side: take the set of all pairs $(i, x)$ with $x \in X_i$, and relate two pairs if they have the same index. Since $X_i$ is not empty, the pairs with the index $i$ form a class, for every $i$. A transversal contains exactly one pair with this index, say $(i, x_i)$, and $(x_i)_{i \in I}$ is a choice function.

:::pause
Why did we put the sets side by side? We could have taken their union.
+++
The sets may have elements in common. Then "$x$ and $y$ lie in the same set" need not be an equivalence relation on the union, and an element that is chosen would not tell for which set it was chosen. The index keeps them apart.
:::

::drills forms

## Back to the hats

Write $0$ for a white hat and $1$ for a black one. The hats are then a sequence $u : \mathbb{N} \to \lbrace 0, 1 \rbrace$, where $u(n)$ is the hat of person $n$.

What does person $n$ know? Everything but the first $n + 1$ places of the sequence. And what do all people know *in common*? The larger the number, the less one sees. But each of them sees all places except finitely many. This suggests a relation. For two sequences let

$$u \sim v$$

mean that $u(n) \ne v(n)$ holds for only finitely many $n$. This is an equivalence relation. Only the third law needs a thought. Let $u \sim v$ and $v \sim w$. Where $u$ and $w$ differ, $u$ and $v$ differ or $v$ and $w$ do, and two finite sets together are finite.

Now *every person knows the class of $u$*. They fill the places that they do not see with anything, for example with zeros. The result differs from $u$ in finitely many places only, and so it lies in the class of $u$.

:::pause
The axiom of choice gives a transversal: one sequence from every class. How can the people use it?
+++
They agree upon one transversal beforehand. When the hats are on, everybody finds the class of $u$, and all find the same. This class contains exactly one sequence $t$ of the transversal. Person $n$ says the colour $t(n)$.

The sequences $t$ and $u$ lie in one class. So $t(n) \ne u(n)$ holds for only finitely many $n$, and [only finitely many people are wrong][^plan].
:::

[^plan]: ![plan]
  Above, the hats $u$. Below, the sequence $t$ of their class. Shaded: the places where they differ. Everybody can see which places ahead of them are of this kind. Nobody can tell whether their own is.

So with the axiom of choice the answer is yes, whatever the enemy does.

:::recall guess
This is what you guessed.
:::

This is hard to believe, and it helps to see what has *not* been achieved. No one can be sure to be right. Can the people at least limit the damage?

:::pause no
Is there a plan by which, whatever the hats are, at most ten people are wrong?
+++
No. Let any plan be given, and let the enemy know it. The hats from number $11$ on are white. Person $10$ sees only these, so the plan tells what person $10$ will say. The enemy gives them the other colour. Now all hats that person $9$ sees are fixed, and the plan tells what they will say. They get the other colour too. So the enemy goes back to person $0$, and eleven people are wrong.
:::

::live set-maps/enemy

How strange the plan is, one sees when one tries to *carry it out*. The people have to agree upon a transversal of this relation. Which one? [It is known][^noplan] that without the axiom of choice one cannot even prove that there is one. And with the axiom there is one, but there is no description of which one could prove that it describes one. The people have a plan, and they cannot tell each other what it is.

[^noplan]: Both facts are quoted and not proved here. And what does chance say? If the colours are found by tossing coins, one would expect half of the people to be wrong. But not every set of sequences has a probability. For infinitely many $n$, the set of those sequences for which person $n$ is right by this plan has none. This too is quoted and not proved here.

::drills hats

So what does a choice function give? One element from each set. If it comes from a rule, we know which. If it comes from the axiom, we know that it exists, and nothing else. Often this is all that a proof needs. With it one shows that [every vector space has a basis](/read/dev.lin.bases.existence.always-a-basis), and that [every non-empty set can be made into a group](/read/dev.grp.order.every-set-a-group.some-operation).

:::write whole-proof proof | Classes and choices, with nothing in front of you
Suppose that every equivalence relation has a transversal. Prove that every family $(X_i)_{i \in I}$ of non-empty sets has a choice function. Say where you use that the sets are not empty.
+++ hint
You need one set with one equivalence relation, whose classes are the sets $X_i$. But the sets $X_i$ may have elements in common.
+++
Let $Y$ be the set of all pairs $(i, x)$ with $i \in I$ and $x \in X_i$. Let $(i, x) \sim (j, y)$ mean $i = j$. This is an equivalence relation, because it says that two pairs have the same first entry.

By assumption there is a transversal $T$. Let $i \in I$. Since $X_i$ is not empty, there are pairs in $Y$ with the first entry $i$, and they form one class. So $T$ contains exactly one pair with the first entry $i$. Let $x_i$ be its second entry. Then $x_i \in X_i$, and $(x_i)_{i \in I}$ is a choice function.

If some $X_i$ were empty, no pair would have the first entry $i$. There would be no class for this index, and no $x_i$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When you read "for each $i$ choose", ask whether there are infinitely many $i$, and whether a rule could do it.
- Look for a rule first: the smallest, the left one, the one in the middle.
- What holds for every finite number of steps need not hold after infinitely many.
- Choosing from sets, undoing a map and taking representatives are one problem. If you meet one of them, try the words of the others.
- That something exists does not mean that anybody can show it to you.
:::

## Problems

::problem x.set.maps.pairs-of-socks

:::write one-after-the-other proof | If one may listen
Now the people speak one after the other, first person $0$, then person $1$, and so on. Everybody still sees all hats ahead, and hears what is said before their turn.

1. Let there be only ten people, with the numbers $0$ to $9$. Find a plan by which at most one of them is wrong, whatever the hats are.
2. Let there be infinitely many people again. Use the axiom of choice to find a plan by which at most one of them is wrong, whatever the hats are.
+++ hint
Person $0$ cannot be sure of their own colour. What single piece of news, black or white, would help all the others?
+++ hint
In the first part person $0$ can say whether the number of black hats ahead is even or odd. In the infinite line there may be infinitely many. What can one count instead?
+++
1. Person $0$ says "black" if the number of black hats ahead is odd, and "white" if it is even. Person $1$ sees all of these hats but their own. If person $0$ has said "black", the number is odd. If person $1$ sees an odd number of black hats, their own is white, and if they see an even number, it is black. In the same way they find their colour if person $0$ has said "white". Suppose that the persons $1$ to $n - 1$ have named their colours correctly. Then person $n$ knows the hats $1$ to $n - 1$ from listening and the hats from $n + 1$ on from looking. Only their own is missing, and the announcement tells whether it is black. So all from person $1$ on are right.

2. They agree upon a transversal for the relation "differ in only finitely many places". Everybody sees all hats but finitely many, so all know the class of $u$ and its sequence $t$ in the transversal. The number of places $n \ge 1$ with $u(n) \ne t(n)$ is finite. Person $0$ says "black" if this number is odd and "white" if it is even. Now suppose that the persons $1$ to $n - 1$ have named their colours correctly. Then person $n$ knows $u$ at all places $\ge 1$ except $n$, and so knows at how many of these places $u$ and $t$ differ. The announcement tells whether they also differ at $n$. Since person $n$ knows $t(n)$, they know $u(n)$. Again all from person $1$ on are right.
:::
