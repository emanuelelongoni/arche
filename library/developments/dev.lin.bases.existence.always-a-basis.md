---
id: dev.lin.bases.existence.always-a-basis
title: Why is there always a basis?
status: draft
commission: the reading "why-there-always-basis" of the inquiry "basis" in docs/proposals/levels (issue 1297)
checks: dev.lin.bases.existence.always-a-basis/checks/
mathematics: dev.lin.bases.existence.always-a-basis/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take all sequences of numbers. You want to build them from as few building blocks as possible. Begin with $e_0 = (1, 0, 0, \dots)$, $e_1 = (0, 1, 0, \dots)$, and so on. By finite combinations they reach every sequence that ends in zeros, and no other.

The sequence $1, 1, 1, \dots$ is missing. Add it to your blocks. Then $0, 1, 2, 3, \dots$ is still missing. Add it too. Then the squares are missing, and after them the powers of $2$. You may go on for ever, and even then you are not done: [however many sequences you add one after another, some are still missing][^uncountable].

[^uncountable]: We do not prove this here. No basis of this space can be written as a list $b_0, b_1, b_2, \dots$, not even as an infinite one.

Is there a set of building blocks at all that reaches every sequence, and each of them in only one way?

:::write guess line
If all sequences together have a basis, could somebody write it down? Guess, and give your reason in one line.
:::

## Keep what is new

Begin with something easy. Somebody gives you finitely many vectors $v_1, \dots, v_n$ that [span a space](/read/dev.lin.spaces.span.what-is-reached), and perhaps there are too many of them. Go through the list from the left. If a vector can already be reached from the ones before it, that is, if it is a combination of them, leave it out. If it is new, keep it. (From no vectors at all one reaches only $0$.)

For example, in the space of all triples of rational numbers take the list $(1, 0, 1)$, $(2, 0, 2)$, $(0, 1, 1)$, $(1, 1, 2)$, $(0, 0, 1)$. The second vector is twice the first. The fourth is the sum of the first and the third. So [the first, the third and the fifth are kept][^kept].

::live lin-bases/keep-new

[^kept]: ![kept]
  Read from the left. Dark: new, and kept. Hollow: reached already, and left out.

:::atom lin.bases.finite-selection | A basis selected from a finite list
Let $v_1, \dots, v_n$ span $V$. Keep $v_k$ if it is not a combination of $v_1, \dots, v_{k-1}$, and leave it out otherwise. Then the vectors that are kept form a [basis](/read/dev.lin.bases.basis.one-name) of $V$.
:::

*They span.* When a vector was left out, it was a combination of the ones before it. Replace it by this combination wherever it is used. Do this from the right end of the list to the left. In the end only kept vectors are used.

*They are independent.* Suppose there were a relation between them, that is, a combination that gives $0$, with some number different from $0$. Look at the last vector that has such a number. Divide by its number, and it is reached from the vectors before it. But then it would not have been kept.

What is at the beginning of the list has an advantage. If $u_1, \dots, u_m$ are independent, put them in front: $u_1, \dots, u_m, v_1, \dots, v_n$. None of the $u$'s is left out. So in a space that is spanned by finitely many vectors, every finite independent list can be *completed* to a basis.

::drills keep

## When the list has no end

For all sequences there is no finite list to go through. So let us ask what we are looking for. We have an independent set $J$ of vectors. (We now speak of sets, and [a set is a family][^sets] in which every vector occurs once.) When can it be enlarged?

[^sets]: The family $(v, v)$ is dependent, since $v - v = 0$. As a set it would be $\{v\}$, and this is independent if $v \neq 0$. In a set nothing is there twice.

:::atom lin.coords.adjoin | Adding a vector to an independent set
Let $J$ be independent, and let $v$ be a vector that is not in $J$. Then $J \cup \{v\}$ is independent if and only if $v$ cannot be reached from $J$.
:::

:::aloud
$J \cup \{v\}$ | J together with v
$J_0 \subseteq J_1$ | J nought is contained in J one
:::

For suppose there is a relation in $J \cup \{v\}$. If $v$ did not occur in it, it would be a relation in $J$. So $v$ occurs with a number $c \neq 0$. Divide by $c$, and $v$ is reached from $J$. Conversely, if $v$ is reached from $J$, then $J \cup \{v\}$ contains a vector that is a combination of others, and so it is dependent.

So as long as something is missing, one may go on. And an independent set that *cannot* be enlarged misses nothing.

:::atom lin.coords.maximal | Bases are the maximal independent sets
A set of vectors is a basis of $V$ if and only if it is independent, and no set of vectors that contains it and more is independent.
:::

For a basis reaches every vector, so nothing can be added to it. And if a set is independent and does not span, then some vector cannot be reached from it, and can be added.

From the other side it is the same. A basis is a set that spans $V$ and from which nothing can be left out. For if a vector of a spanning set is a combination of the others, it is not needed. Conversely no vector of a basis is a combination of the others, so none can be left out.

:::atom lin.coords.minimal | Bases are the minimal spanning sets
A set of vectors is a basis of $V$ if and only if it spans $V$, and no smaller part of it spans $V$.
:::

::drills enlarge

## Can one climb to the top?

Now we know what to look for: an independent set that cannot be enlarged. But is there one? One can enlarge a set again and again, without an end. What do we have when we have done infinitely many steps?

Let $J_0 \subseteq J_1 \subseteq J_2 \subseteq \dots$ be independent sets, each contained in the next. Put everything together that lies in one of them. Is this union independent?

:::pause no
Can a relation appear in the union that is in none of the sets?
+++
A relation uses only finitely many vectors. Each of them lies in some $J_n$. The largest of these finitely many sets contains them all. So the relation was there already, in an independent set, and such a set has none. So the union is independent.
:::

This is the heart of the matter. *Whatever goes wrong with independence goes wrong at finitely many vectors.* So nothing can go wrong for the first time at infinity.

:::atom lin.coords.gather | The union of a chain of independent sets
Let $C$ be a non-empty collection of independent sets, and of any two of them let one contain the other. Then the union of all of them is independent.
:::

A collection of sets, of any two of which one contains the other, is called a *chain*. It need not be a sequence. That is important, because one step after another is not enough for us, as we said at the beginning.

That there is a top is now the content of a principle about sets. It is called *Zorn's lemma*, and we use it without a proof. Let a non-empty collection of sets be given, such that the union of every non-empty chain in the collection belongs to the collection too. Then [the collection has a member that is contained in no larger one][^zorn].

[^zorn]: Zorn's lemma is equivalent to the axiom of choice: from every set of a collection of non-empty sets one can choose a member, all at once. Most mathematicians accept it. One cannot do without it here: [Andreas Blass proved in 1984](https://doi.org/10.1090/conm/031/763890) that the axiom of choice follows, if every vector space has a basis.

:::atom lin.coords.between | There is a basis between an independent and a spanning set
Let $J \subseteq A \subseteq V$, where $J$ is independent and $A$ spans $V$. Then there is a basis $B$ of $V$ with $J \subseteq B \subseteq A$.
:::

*Proof.* Take the collection of all independent sets that contain $J$ and are contained in $A$. It is not empty, since $J$ belongs to it. The union of a non-empty chain is independent, as we have seen, and it lies between $J$ and $A$. So by Zorn's lemma there is a set $B$ in the collection that cannot be enlarged inside $A$. Can every vector $a$ of $A$ be reached from $B$? If not, then $B \cup \{a\}$ would be independent and larger. So $B$ reaches all of $A$, and with it all of $V$.

::proofs parts

Take $J = \emptyset$ and $A = V$. Then the statement says: *every vector space has a basis*. In particular there is one for all sequences. Nobody has ever written one down. The proof tells us that it is there, and gives no way to find it. The step in which this happens is Zorn's lemma, and only this one.

::drills climb

## Why not from above?

A basis is also a smallest spanning set. So one could begin with all of $V$ and leave out more and more. If this has no end, take what is common to all the sets.

:::atom lin.bases.false-descending | Can one always leave out more?
Let a non-empty collection of sets be given that all span $V$, and of any two of them let one contain the other. Then what they have in common spans $V$ too.
:::

:::pause
This is false. Try it with the rational numbers, as a space over themselves, and with sets of whole numbers.
+++
Let $S_n = \{n, n + 1, n + 2, \dots\}$ for $n \ge 1$. Each $S_n$ spans, because one number different from $0$ is enough. But no number lies in all of them. What they have in common is the empty set, and it reaches only $0$.
:::

Where does the mirror image break? *To be dependent* means that there is one relation, with finitely many vectors, and in a growing chain these come together. *To span* means that every vector is some combination. In a shrinking chain the same vector may need a new combination again and again, and at the end it has none.

::drills above

## What a basis gives at once

We have left a question open. [Does every subspace have a complement?](/read/dev.lin.spaces.quotient.make-it-zero) Now the answer is short. Let $W$ be a subspace of $V$. Take a basis $J$ of $W$, and complete it to a basis $B$ of $V$. The vectors of $B$ that are not in $J$ span a subspace $C$. Each vector of $V$ has one name in $B$, and this name falls into a part in $W$ and a part in $C$. So $V = W \oplus C$.

But one had to choose, twice. That fits with what we know: there is a complement, and in general no best one.

And where did we need that the scalars form a field? Only for one step, which came back several times. We divided a relation by one of its numbers, and so reached one vector from the others. The union of a chain does not need it. But without this step an independent set that cannot be enlarged need not span. If one may multiply only by whole numbers, then [there may be no basis][^modules].

[^modules]: Take the hours of a clock, with whole numbers as scalars. There $12 \cdot x = 0$ for every hour $x$, so not even one hour alone is independent. Only the empty set is, and it reaches only $0$. So there is no basis. For which scalars there always is one is asked [here](/inquiry/ring-actions).

:::write whole-proof proof | From an independent set to a basis
Let $J$ be an independent set in a vector space $V$. Prove with Zorn's lemma that $J$ is contained in a basis of $V$. Say exactly where you use that a combination is a finite sum, and where you divide by a scalar.
+++ hint
Which collection of sets do you give to Zorn's lemma? What do you have to show about chains in it?
+++ hint
What would you do with a vector that the maximal set does not reach?
+++
Take the collection of all independent sets that contain $J$. It contains $J$, so it is not empty. Let $C$ be a non-empty chain in it. Its union contains $J$. It is independent: let a combination of vectors in the union give $0$. It uses finitely many vectors, *because a combination is a finite sum*. Each lies in a member of $C$, and the largest of these finitely many members contains all of them. This member is independent, so all numbers in the combination are $0$.

By Zorn's lemma there is a set $B$ in the collection that is contained in no larger one. Suppose that some $v$ in $V$ is not a combination of vectors in $B$. Then $v$ is not in $B$. In a combination of vectors in $B \cup \{v\}$ that gives $0$, the vector $v$ must have the number $0$, since otherwise we *divide by its number* and reach $v$ from $B$. So only vectors in $B$ are left, and since $B$ is independent, all numbers are $0$. So $B \cup \{v\}$ is independent and larger than $B$, which is impossible. So $B$ spans $V$ and is a basis.
:::

:::recall guess
This was your guess about the sequences:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From a finite list keep each vector that is new. What you keep is a basis of the space that the list spans.
- An independent set that cannot be enlarged spans. So to find a basis it is enough to find such a set.
- A relation needs only finitely many vectors. So independence survives the union of a chain, and Zorn's lemma gives an independent set that cannot be enlarged.
- To exist and to be found are two things. Every space has a basis, and for some spaces nobody has ever written one down.
- Every independent set can be completed, so every subspace has a complement.
:::

## Problems

::problem x.lin.bases.choose

:::write roads proof | Which roads are needed?
Some towns are joined by roads. Each road joins two different towns, and between two towns there is at most one road. Let $V$ be the space of all choices of a number $0$ or $1$ for each town, over the field with two elements. For a road between the towns $a$ and $b$ let its vector have a $1$ at $a$ and at $b$, and $0$ elsewhere.

(a) Let finitely many of the roads be given, and at least one. Show that their vectors have the sum $0$ exactly when at every town an even number of these roads ends.

(b) Show that the vectors of a finite set of roads are independent if and only if one cannot make a round trip on them, that is, a trip that returns to its beginning, uses at least one road, and uses no road twice.

(c) Now go through the list of all roads, and keep a road if its vector is not a combination of the vectors before it. Suppose that there are finitely many roads and that one can get from each town to each other. Show that this is still possible on the roads that are kept, and that they allow no round trip.
+++ hint
For (b): if an even number of the roads ends at every town, then whoever arrives at a town by one road can leave it by another.
+++ hint
For (c): let $M$ be the set of the towns that can be reached from $a$ on the kept roads. Take the vector of a road, and add up its entries at the towns of $M$. What do you get?
+++
(a) The entry of the sum at a town is the number of the roads that end there, counted in the field with two elements. It is $0$ exactly when this number is even.

(b) The roads of a round trip have the sum $0$, because at each town it arrives as often as it leaves. So their vectors are dependent. Conversely let the vectors be dependent. A relation over the field with two elements says that some of the roads, at least one, have the sum $0$. By (a) an even number of them ends at every town. Start along one of them. Whenever you arrive at a town, other than the first, you have used an odd number of the roads that end there, so one is left, and you can go on. There are only finitely many roads, so the trip ends, and it can end only where it began.

(c) By the choice, the kept vectors are independent, so by (b) no round trip is possible. For the first claim let $a$ and $b$ be two towns, and let $M$ be the set of the towns that can be reached from $a$ on the kept roads. Add up the entries of a vector at the towns of $M$. There are finitely many towns, since there are finitely many roads, and every town other than $a$ is an end of one of them. So this is a linear map $T$ from $V$ to the field. A kept road has both ends in $M$ or none, so $T$ sends its vector to $1 + 1 = 0$ or to $0$. So $T$ is $0$ on everything that the kept vectors reach, and this contains the vectors of *all* roads. So every road has both ends in $M$ or none. Since one can get from $a$ to $b$ on all roads, $b$ is in $M$.
:::
