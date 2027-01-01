---
id: dev.set.choice.dependent.town-without-dead-ends
title: If one can always take one more step, can one walk for ever?
status: draft
commission: the reading "one-step-after-another" of the inquiry "choice" in docs/proposals/levels
mathematics: dev.set.choice.dependent.town-without-dead-ends/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

A town has infinitely many squares, and all its streets are one-way. From every square at least one street leads on. There is no dead end, not anywhere.

You stand on some square and set out. Can you walk for ever? It seems so. Wherever you are, there is a next street, and after it another one.

Now write the walk down. Not its first hundred steps, but the walk itself, as [a map][^map] that gives a square for each of the numbers $0,1,2,\dots$, so that a street leads from each square to the next.

[^map]: The square with the number $0$ is the one on which you stand. You may come to a square more than once. Then it has several numbers.

:::write guess line | The walk itself
Is anything still missing for this? If you think so, say what. If you think not, say in one line how you get the map.
:::

## Walks of every length

One thing is certain. *For every number $n$ there is a walk with $n$ steps.* This is an induction. A walk with no step is there. And a walk with $n$ steps ends on some square, a street leads on from there, and with it the walk has $n+1$ steps. For a hundred steps one takes some street a hundred times. This does no harm, since a proof may choose [finitely often](/read/dev.set.maps.choice.hats-in-a-line).

And now one would like to say: let $n$ grow, and in the end you have a walk without an end. Look at a town in which this goes wrong.

:::pause no
On the square $a$ begin infinitely many lanes: [one with one step, one with two, one with three, and so on][^lanes]. Each lane ends in a dead end, and the lanes never meet. From $a$ there are walks of every length. Is there an endless one?
+++
No. Whoever leaves $a$ has chosen a lane, say the one with $n$ steps, and after $n$ steps there is nothing more. You may walk as far as you like. But *you have to say beforehand how far*.
:::

[^lanes]: ![lanes]
  The first five lanes. Every number $n\ge1$ is the length of one of them. No lane is endless.

So "walks of every length" and "an endless walk" are two things. The walks for different $n$ need not continue each other. The walk with a thousand steps may begin in a wholly different direction from the one with ten.

This town has dead ends, and ours has none. So it refutes only the *argument*, and not the claim. In a town without dead ends every walk can be continued. But our induction has not become any stronger by this. It still proves, for each $n$, that there is some walk with $n$ steps. To get an endless one, it must be settled, on each square to which the walk comes, which street to take. Where only one street leads on, nothing has to be decided. But there may be infinitely many squares with several streets, and then one decision after the other is not enough. One needs something that settles them all.

::drills lengths

## A rule for the next step

Suppose that on every square the streets that leave it have different numbers from $0,1,2,\dots$ Then there is no difficulty. Take on every square the street with the smallest number. Now the next square is a *function* of the square on which you stand, and a function that says what comes next [defines one sequence](/read/dev.set.numbers.recursion.postman), all of it, for all $n$.

:::pause
The squares of a town are the fractions. From $x$ a street leads to each larger fraction whose distance from $x$ is less than $1$. Write down an endless walk.
+++
For example $x_n=\frac n2$, if you begin at $0$. The rule is "add $\frac12$".

There is a rule for *every* town without dead ends whose squares are the fractions, whatever its streets are. The positive fractions [fit into a list](/read/dev.set.match.next-fraction.no-fraction-twice) $q_1,q_2,\dots$, and $0,q_1,-q_1,q_2,-q_2,\dots$ is a list of all fractions. On every square take, among the squares to which a street leads, the one that comes first in the list.
:::

So in a town without dead ends no axiom is needed if the squares fit into a list. One goes each time to the first square in the list to which a street leads. And what if the squares are any set at all, with any streets? Then there may be no rule at hand. That one can walk all the same is a demand on the world of sets, an axiom of its own.

:::atom set.choice.dependent | Countable choice and dependent choice
*Countable choice* says: every sequence $X_0,X_1,X_2,\ldots$ of non-empty sets has a choice function, that is, there is a sequence $x_0,x_1,x_2,\ldots$ with $x_n\in X_n$ for all $n$.

*Dependent choice* says: let $X$ be a non-empty set and $R$ a relation on $X$ such that for every $x\in X$ there is some $y\in X$ with $x\mathrel Ry$. Then there is a sequence $x_0,x_1,x_2,\ldots$ in $X$ with $x_n\mathrel Rx_{n+1}$ for all $n$.

One may think of $X$ as the squares of a town and of $x\mathrel Ry$ as a street that leads from $x$ to $y$. No square is a dead end. Then the axiom says that somebody can walk for ever.
:::

And where does the walk begin? Dependent choice does not say it. If you want to begin on your own square $a$, take as the town only those squares that can be reached from $a$. The walk begins on one of them, and a finite walk leads there from $a$. Put it in front.

The two axioms differ in one point. In the first, infinitely many people choose *at the same moment*, each from a set of their own, and nobody has to know what the others do. In the second, one person chooses after another, and the set from which they may choose is known only when the one before has chosen.

If you grant the full axiom of choice, you have both. For dependent choice let a choice function $c$ pick one element from *every* non-empty set of squares. With its help put [a signpost on every square][^posts]. On the square $x$ it points to the one that $c$ picks among all squares to which a street leads from $x$. Now follow the signposts. You walk for ever, and you decide nothing on the way.

[^posts]: ![posts]
  A piece of a town. Above, a signpost on every square. Below, one walk that leaves the picture, and nothing is said about the other squares.

But somebody has worked far too much. There is a signpost on every square, also on those to which you will never come. You wanted one walk.

:::pause no
Suppose that somebody grants only this: *in every town without dead ends one can put a signpost on every square.* Is this less than the full axiom of choice?
+++
No, it is the same. Let any family of non-empty sets be given. Build a town with one square for each set and one square for each element, all different. A street leads from each set to each of its elements, and from each element a street leads back to itself. There is no dead end. And the signpost on the square of a set points to one of its elements. So all choices are made.
:::

So one picture is enough to keep the two axioms apart. *The axiom of choice puts a signpost on every square. Dependent choice promises one endless walk.*

And dependent choice gives countable choice. This is a pretty trick, for we have to turn choices that know nothing of each other into a walk.

:::pause
Let $X_0,X_1,X_2,\dots$ be non-empty sets. Build a town in which an endless walk is a choice from all of them. What are the squares?
+++
[The squares are all finite lists][^town] $(x_0,\dots,x_{k-1})$ with $x_j\in X_j$, and among them the empty list. A street leads from each list to those that have one more entry at the end. There is no dead end, because no $X_k$ is empty.

An endless walk may begin in the middle, with some list. From there on each list continues the one before. So all of them are beginnings of one endless sequence $x_0,x_1,x_2,\dots$, and this is the choice.
:::

[^town]: ![town]
  The lists for $X_0=\lbrace a,b\rbrace$, $X_1=\lbrace c\rbrace$ and $X_2=\lbrace d,e\rbrace$. One walk is drawn darker. The last square that is drawn on it knows all choices before it.

:::atom set.choice.between | Two weaker axioms of choice
The following is proved without the axiom of choice.

(a) Let $X$ and $R$ be as in the axiom of dependent choice, and suppose that there is a choice function on the non-empty subsets of $X$. Then there is a sequence as this axiom demands. So the axiom of choice implies the axiom of dependent choice.

(b) The axiom of dependent choice implies the axiom of countable choice.
:::

The idea behind (b) is used again and again: *let the square remember the whole way.*

:::recall guess
That there is always a next street does not say which one is taken. So signposts were missing, or a rule that replaces them, or an axiom that promises the walk without them.
:::

::drills axioms

## All at once

A cheaper axiom is a better one, if it does the work. Here is a piece of work at which one can see how to save.

*With dependent choice there is in every infinite set $X$ a list $x_0,x_1,x_2,\dots$ of infinitely many different elements.* The usual proof takes an element $x_0$, then another one $x_1$, then one that is neither of the two, and so on. Each choice has to know all the earlier ones. This is dependent choice.

But it can be done with choices that know nothing of each other. Let many people choose at the same moment. The first chooses *one* element of $X$. The second chooses a list of *two* different elements, the third a list of *three*, and so on. Nobody asks what the others have taken. Then write all the lists one behind the other, and strike out everything that has occurred before.

Play the first four people, as clumsily as you like. Press an element to change it. How few different elements can you get?

::live choice/lists

The elements that remain are never fewer than the longest list, since that one alone has so many different ones. With all lists together at least $n$ elements remain, for *every* $n$. So they do not come to an end.

:::atom set.choice.list-inside | A list inside every infinite set
Assume the axiom of countable choice, and no other form of choice. Then for every infinite set $X$ there is an injective map $\mathbb N\to X$.
:::

:::pause
Where does this proof use that there *is* a list of $n$ different elements for the $n$-th person?
+++
At the one place where countable choice demands it: the sets from which one chooses must not be empty. For each $n$ this is shown by induction, and without any axiom of choice. A list of $n$ different elements does not contain the whole infinite set, so one more can be added.

So the old induction was not useless. It does not give the endless list. It gives the non-empty sets from which one then chooses, all at once.
:::

With this theorem we could [make room](/read/dev.set.size.square.blind-to-the-plane) in every infinite set, as one does in a hotel with infinitely many rooms. Something must be paid for it. That every infinite set contains such a list [cannot be proved][^ded] from the usual axioms without any axiom of choice.

[^ded]: This is quoted, and it holds if these axioms are free of contradictions. A set that contains such a list, or in other words has the size of a proper part of itself, is called *Dedekind-infinite*.

::drills lists

## Where one pays

From now on you will see these small payments everywhere.

- Let a set have points as near to $a$ as you like. "For each $n\ge1$ choose a point $x_n$ of the set at a distance less than $\frac1n$ from $a$." Here all choices can be made at once. This is countable choice.
- "Write a list of each of the countable sets $X_0,X_1,X_2,\dots$" This is how one shows that [all their elements fit into one list](/read/dev.set.match.next-fraction.no-fraction-twice). For each set some list has to be taken, and this can be done at once. It is countable choice again, and it is easily overlooked.
- "Take a ball, then a smaller one inside it that avoids a first set, then a smaller one inside that which avoids a second set, and so on." Let the sets be closed, and let none of them contain a ball. Then there is always a next ball that even with its rim lies in the one before and avoids the next set. Which balls are allowed depends on the ball before. Dependent choice is enough for this, and [Baire's theorem](/read/dev.top.most.baire.keep-some-room) is proved like this. (If each ball only had to lie in the one before, there would be a rule: keep the centre and halve the radius.)
- "If a partial order is not empty and has no maximal element, one can go up for ever." This too is dependent choice. The streets lead from each element to all larger ones.
- "Take the smallest number that does it." Here nothing is paid.

Neither of the two weaker axioms gives the next stronger one. [This is quoted][^quoted] and not proved here. So there are four steps on the stair: no choice, countable choice, dependent choice, and the full axiom.

[^quoted]: More exactly: if the usual axioms without choice are free of contradictions, they do not prove countable choice, they do not prove that countable choice gives dependent choice, and they do not prove that dependent choice gives the axiom of choice. Dependent choice was first stated by Paul Bernays in 1942.

An endless walk has infinitely many steps, one for each of the numbers $0,1,2,\dots$ Suppose that you have made them all. Is there a next one? [One can go on even then](/read/dev.set.choice.climb.four-numbers-at-most), and this is where the full axiom shows what it can do.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From walks of every finite length it does not follow that there is an endless walk. Induction gives only the former.
- If a rule names the next step, no axiom is needed. If no square is a dead end and the squares fit into a list, there is such a rule.
- Countable choice: infinitely many choices at once, one for each number. Dependent choice: each choice depends on the one before.
- The full axiom puts a signpost on every square of every town without dead ends. Dependent choice gives one endless walk.
- To get countable choice from dependent choice, let each square remember the whole way. In the other direction there is no such trick for every town. But sometimes one can do without dependent choice, as with the list inside an infinite set: choose whole lists at once in place of single elements.
- Every infinite set contains a list of different elements. Countable choice is enough for this.
:::

## Problems

:::write memory proof | From memory
Let $X$ be a set with a partial order $\le$, not empty, and suppose that $X$ has no maximal element. Prove with the axiom of dependent choice that there are $x_0<x_1<x_2<\cdots$ in $X$. Then say how the proof becomes simpler if the elements of $X$ fit into a list.
+++ hint
Which streets do you build?
+++
Let $x\mathrel Ry$ mean that $x<y$. No $x$ is maximal, so for every $x$ there is a larger element, that is, some $y$ with $x\mathrel Ry$. And $X$ is not empty. So by dependent choice there is a sequence with $x_n\mathrel Rx_{n+1}$ for all $n$, and this says that $x_0<x_1<x_2<\cdots$

If the elements of $X$ fit into a list, fix such a list. Let $x_0$ be its first element, and let $x_{n+1}$ be the first element in the list that is larger than $x_n$. This is a rule, and no axiom of choice is used.
:::

In the last problem the squares are the real numbers. A set of real numbers is *open* if around each of its points a whole interval lies in it, and *closed* if the numbers outside it form an open set. The real numbers fit into no list, and still there is often a rule. Use that a closed and bounded set $S$ of real numbers that is not empty has a least element. For it has a greatest lower bound $b$: the set of all $-x$ with $x$ in $S$ has [a least upper bound](/read/dev.ana.line.equivalent-forms.six-promises), and $b$ is its negative. If $b$ did not belong to $S$, a whole interval around $b$ would lie outside $S$, since $S$ is closed. Then there would be a larger lower bound.

::problem x.set.choice.streets
