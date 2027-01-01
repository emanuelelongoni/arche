---
id: dev.set.choice.spanning-tree.railway
title: Which theorems of other fields are choice in disguise?
status: draft
commission: the reading "which-theorems-other-fields-choice" of the inquiry "choice" in docs/proposals/levels
mathematics: dev.set.choice.spanning-tree.railway/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

A railway joins some towns with the capital. Each town has several stations. Every station has one line to its town and one line to the capital.

This is too expensive. Take lines away until *no round trip is left*, and take care that *every place can still be reached from every other*.

::live choice/railway

:::write guess line | What is left
Do it a few times, each time in another way. Now look at each town. What has happened there, whichever lines you took away?
:::

## Every town has chosen

A connected graph without cycles is called a [tree](/read/dev.comb.graphs.trees.hold-together). If it has all the vertices of a graph and some of its edges, it is a *spanning tree* of this graph. You have made one.

In a tree there is exactly one way from each place to each other place, since two ways would contain a round trip. So there is exactly one way from a town to the capital. It begins at the town, and its next stop can only be one of the stations of this town, for from the town there are no other lines. *This station is the one that the town has chosen.*

And now think of infinitely many towns. Let sets $X_i$ be given, one for each $i$ in some set $I$, and none of them empty. Make a town for each $i$, and for each element of $X_i$ a station in this town. Add a capital and the lines as above. The graph is connected, since no town is without a station. If it has a spanning tree, we can read off an element of every $X_i$: the first stop on the way from the town $i$ to the capital. This is a rule. Nobody has to choose anything.

So whoever says "every connected graph has a spanning tree", *and means infinite graphs too*, has granted the axiom of choice.

:::pause
Somebody wants to save the capital, and gives each town a little railway of its own: the town, its stations, a final stop, and the lines between them. What does a spanning tree cost for *one* of these railways? And for all of them?
+++
For one of them it costs nothing, even if the town has infinitely many stations. Take one station, and keep both of its lines. Of every other station keep the line to the town. This is *one* choice, and one choice needs no axiom.

For all of them it is one choice for each town, and this is the whole price. But now there are infinitely many graphs, and we wanted to learn something from a theorem about *one* graph. *The capital ties infinitely many small questions together into a single large one.* So one answer has to contain them all.
:::

Conversely the axiom of choice gives all spanning trees. Use [Zorn's lemma in its three steps](/read/dev.set.choice.one-function.two-heaps). Order the sets of edges that contain no cycle by inclusion. The empty set is one of them. The union of a chain is one again, *since a cycle has only finitely many edges, and these lie together in one member of the chain*. So there is a set of edges without a cycle that cannot be enlarged. If it did not join all places, some edge of the graph would lead from one of its pieces to another. This edge could be added without making a cycle.

:::atom set.choice.spanning-tree | Spanning trees and the axiom of choice
In this statement a graph may have infinitely many vertices. Walks, paths and cycles are still finite. The following two statements are equivalent, and this is proved without the axiom of choice.

(a) The axiom of choice.

(b) Every connected graph with at least one vertex has a spanning tree, that is, a connected graph without cycles that has the same vertices and some of the edges.
:::

:::recall guess
In each town exactly one station has kept both of its lines. All others have kept exactly one. You only wanted to save rails, and on the way you have made a choice from every set.
:::

::drills railway

## Proved with choice, or not without it?

In the usual proof about spanning trees Zorn's lemma occurs. Is this alone a proof that the theorem *needs* the axiom?

:::pause no
Somebody proves a theorem with Zorn's lemma. Does it follow that it cannot be proved without the axiom of choice?
+++
No. Perhaps the proof is only more lavish than necessary. For instance one shows with Zorn's lemma that in a finitely generated group every proper subgroup lies in a maximal one. But such a group has a list of all its elements. One goes through the list and takes in each element with which the subgroup remains proper. The union of all these subgroups is proper too. Otherwise the finitely many generators would all lie in one of them, and this one would be the whole group. And it is maximal: an element outside it was passed over, because with it one already got the whole group. All this follows a rule, and [no axiom of choice is used](/atom/grp.order.finitely-generated-maximal-subgroup-in-zf).
:::

There are two ways to show that a theorem does need some choice. The first is the one you have just seen. *Prove the axiom from the theorem.* For the axiom itself [cannot be had from the others][^cohen], and so neither can the theorem. A weaker axiom does as well, if it cannot be had from the others either. Dependent choice is one. The second is to build a world of sets in which all the other axioms hold and the theorem fails. This is the work of set theory, and we only quote its results.

[^cohen]: This was shown by Paul Cohen in 1963. It is quoted, and it holds if the other axioms are free of contradictions. The same is true of dependent choice.

For the first way one needs an idea each time. One looks for one object that is so built that *every* solution contains the choices. The railway is such an object. Here is another one.

## Endless sequences of squares

Recall [the town without dead ends](/read/dev.set.choice.dependent.town-without-dead-ends). From every square at least one street leads on, and the axiom of *dependent choice* says that there is an endless walk. Now we shall find this walk with a theorem of analysis.

[Baire's theorem](/read/dev.top.most.baire.keep-some-room) says: in a complete metric space countably many dense open sets have a dense intersection. So if the space is not empty, there is a point that lies in all of them. (If these words are new to you, read on. For the one space that we need we shall say them again with simpler ones.) Its proof takes a ball, in this a smaller one, in this again a smaller one. That is one choice after another, and dependent choice pays for it.

For the way back we need a space and countably many dense open sets.

:::pause
The first idea is to take as points all endless *walks* in the town. Why is this of no use?
+++
If there is no endless walk, this space is empty, and about the empty space Baire's theorem tells us nothing. That it has a point is just what we want to prove. We need a space of which we know *without any choice* that it has points.
:::

So we ask for less. Let the points of the space be *all* endless sequences $s=(s_0,s_1,s_2,\dots)$ of squares of the town. They need not be walks. They may jump as they like, or stand for ever on one square. So there are such sequences, and nothing has to be chosen for it. Two sequences are near each other if they agree for a long time at the beginning. Exactly: their distance is $2^{-k}$ if $k$ is the first place at which they differ. This space is complete, for in a Cauchy sequence [more and more places stand still][^cauchy].

[^cauchy]: If the distance of two sequences is less than $2^{-k}$, they agree at the places $0,\dots,k$. So in a Cauchy sequence of sequences the square at each place no longer changes from some moment on. These last squares form the limit.

In this space the words are easy. A set of sequences is *open* if for each sequence in it some finite beginning decides this already: all sequences with the same beginning lie in the set too. It is *dense* if every finite beginning can be continued to a sequence in the set. So for a town with at least one square Baire's theorem gives: *countably many demands that are open and dense can all be met by one sequence.*

For each $n$ let $U_n$ be the set of all sequences in which *at some place there stands a square to which a street leads from $s_n$*. It does not matter at which place.

- $U_n$ is open. If $s$ lies in it, two places show this: the place $n$ and a place $m$ with a street from $s_n$ to $s_m$. All sequences that agree with $s$ up to the later of the two lie in $U_n$ too.
- $U_n$ is dense. Let any sequence be given. Take a place after the place $n$, as far out as you like, and write there a square to which a street leads from $s_n$. There is one, because $s_n$ is no dead end. Perhaps it stood there already. The sequence that you have now lies in $U_n$, and it is as near to the old one as you like.

By Baire's theorem there is a sequence $s$ that lies in all $U_n$.

:::pause no
Must such a sequence $s$ be an endless walk?
+++
Not in every town. From $s_0$ a street leads to some square of the sequence, but perhaps not to $s_1$. Take a town with two squares and only the streets $0\to1$ and $1\to0$. The sequence $0,0,1,0,0,1,\dots$ lies in all $U_n$, and already its first step is no street. (The other direction holds: every endless walk lies in all $U_n$, because one can take the place $n+1$.)
:::

But [a walk is hidden in it][^hidden]. Begin with $s_0$. Somewhere in the sequence stands a square to which a street leads from there. Go to the first place of this kind. From that square a street leads again to some square of the sequence, and so on. "The first place" is a rule, so nothing more has to be chosen. *Baire's theorem has given us an endless walk.*

[^hidden]: ![hidden]
  A sequence that lies in all $U_n$, and the walk in it. The walk may also go back in the sequence. Only the streets count, and not the order of the places.

:::atom set.choice.baire | Baire's theorem is dependent choice
The following two statements are equivalent, and this is proved without the axiom of choice.

(a) The axiom of dependent choice.

(b) In every complete metric space the intersection of countably many dense open sets is dense.
:::

That Baire's theorem gives back dependent choice was noticed by Charles Blair, and only in 1977. It is a statement about *all* complete metric spaces. On the real line, and in each complete metric space in which a countable set is dense, one need not pay anything. There one fixes a list of the balls that have their centres in this set and rational radii. Each time one takes the first ball in the list that is small enough and lies, with its boundary, where it should.

::drills baire

## More disguises

The next examples come from other subjects. Take from them what you know. The best known one belongs to topology. If all products of compact spaces are compact, one can choose from every family of sets that are not empty.

:::atom top.compact.tychonoff-choice | Tychonoff's theorem and the axiom of choice
Assume only the axioms of set theory without the axiom of choice. If every product of compact spaces is compact, then the product of every family of nonempty sets is not empty.
:::

Here one adds one more point to every set, so that there is an element that everybody can name. So one can choose from finitely many of the sets and take the new point in all others. From these partial choices compactness makes a choice from all sets at once. [The whole story](/read/dev.top.compact.tychonoff.shoes-and-socks) begins with shoes and socks.

Two more are quoted here without proof. That every vector space over every field [has a basis](/read/dev.lin.bases.existence.always-a-basis) gives back the axiom of choice, by a theorem of Andreas Blass. And so does the theorem that every commutative ring with $1\ne0$ has a maximal ideal, by a theorem of Wilfrid Hodges.

It is worth a look at what these theorems have in common. Each of them says of *very many* objects that there is something, and none of them says what. Nobody is surprised that there is a price for it. What is surprising is that it is so often exactly the same.

Not always, though. Baire's theorem costs only dependent choice. And in the last problem you will meet a theorem about colours whose price is exactly this: to choose from all sets with *two* elements.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that a theorem needs the axiom of choice, build one object of which every solution contains all choices. The railway is the model, and its capital makes one question out of infinitely many.
- "Proved with Zorn's lemma" does not mean "not to be had without it".
- That every connected graph has a spanning tree is equivalent to the axiom of choice. So is Tychonoff's theorem.
- Baire's theorem for all complete metric spaces is equivalent to dependent choice. The space for the proof consists of all sequences of squares.
- For single connected graphs or complete metric spaces there is often a rule, for example if there is a list of the vertices, or of sufficiently many balls.
:::

## Problems

:::write memory proof | From memory
Suppose that every connected graph with at least one vertex has a spanning tree. Prove that every family $(X_i)_{i\in I}$ of non-empty sets has a choice function.
+++ hint
Towns, stations and one capital.
+++ hint
In a tree there is exactly one way between two vertices.
+++
Take as vertices one vertex $r$, one vertex $t_i$ for each $i\in I$, and one vertex $(i,x)$ for each $i\in I$ and $x\in X_i$, all of them different. Join each $(i,x)$ with $t_i$ and with $r$, and join nothing else.

The graph is connected. For each $(i,x)$ is joined with $r$, and each $t_i$ is joined with some $(i,x)$, because $X_i$ is not empty. By assumption there is a spanning tree.

In a tree there is exactly one path from $t_i$ to $r$. The vertex after $t_i$ on this path is a neighbour of $t_i$ in the graph, and so it is $(i,x_i)$ with some $x_i\in X_i$. This gives an element $x_i$ for every $i$, by a rule. So $(x_i)_{i\in I}$ is a choice function.
:::

The last problem goes back to the coins that decide about all pairs, and to [the rule for sets of four](/read/dev.set.choice.fair-rule.rock-paper-scissors). A graph without cycles of odd length can be coloured with two colours. [For one connected graph](/read/dev.comb.graphs.colouring.how-few-colours) this is easy. And for infinitely many at once?

::problem x.set.choice.two-colours
