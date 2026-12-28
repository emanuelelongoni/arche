---
id: dev.comb.corridors.long.the-second-round
title: How far is it to the second round trip?
status: draft
commission: docs/commissions/trust-2026-12/11-hard-questions.md
mathematics: dev.comb.corridors.long.the-second-round/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

In a country exactly three roads meet in every town. A traveller has found a round trip that visits every town once and comes home. Finding it was hard work. For some countries there is none at all, and [no rule is known](/atom/logic.complexity.hamilton-cycle) that decides this quickly for every map.

Now the traveller is bored with the trip and asks for another one. It may use the same first road, but it shall not be the same trip, nor the same trip backwards.

Such a trip always exists. One can even walk to it, along a path that leaves no choice. The way may be [very long](/atom/comb.corridors.long).

:::write guess line
A country has $604$ towns, and one round trip is known. How many small changes might it take to come to a second one, if each change is forced by the one before? Guess in one line.
:::

## Bend the end of the path

Take the last road out of the round trip. What is left is a path through all towns. It begins at a town $u$, goes first to a town $v$, and ends somewhere, at $w$. Keep the first road $uv$ from now on.

The town $w$ has three roads. One of them is the road on which the path arrives. Take another one, to a town $x$ that is not $u$, and [bend the path][^bend]: go along it as far as $x$, jump from there to $w$, and walk the rest backwards. This is again a path through all towns, and it begins with the same road. Only the end has moved.

[^bend]: ![bend]
  The road $wx$ comes in, and the road after $x$ goes out. The new end is the town that came after $x$.

Let us call each path through all towns that begins with $uv$ a *room*, and each such change a *door* between two rooms. A door can be used in both directions: from the new end the road to $x$ leads back.

::live comb-corridors/walk

::drills doors

## A corridor has two ends

How many doors does a room have? The end $w$ has two roads besides the one on which the path arrives. Each of them gives a door, except a road to $u$. So there are two doors, or one. There is only one exactly if $w$ is a neighbour of $u$, and then the road $wu$ closes the path to a round trip.

So the round trips over the road $uv$ are the rooms with one door. All others have two. A house in which no room has more than two doors has no crossings. It consists of corridors, and perhaps of corridors that run in a circle. Whoever begins at a dead end can only walk on.

:::pause
Could the walk go on for ever, or run into a circle?
+++
There are only finitely many rooms. So if the walk went on for ever, it would come to some room a second time. Look at the first time this happens. It would have to come in through a door that has not been used yet. But a room in the middle has used both of its doors, one to come in and one to go out, and the first room has used its only one.
:::

So the walk stops, and it can stop only at another dead end. That is a second round trip.

:::atom comb.corridors.second-cycle | A round trip never comes alone
Let $G$ be a graph in which every vertex has degree $3$, and let $uv$ be an edge. The walk that begins in a room with one door ends in another room with one door. So the number of Hamilton cycles that contain $uv$ is even.
:::

A Hamilton cycle is a round trip through all vertices. That the number is even was found by Cedric Smith, and William Tutte published it in 1946. The walk through the rooms is due to Andrew Thomason, in 1978.

:::write ends proof | Dead ends come in pairs
Prove that the number of round trips over the road $uv$ is even. Begin with the doors.
+++ hint
How many doors has a room, and which rooms have only one?
+++ hint
Where does the walk lead that begins at a round trip, and where does the walk lead that begins there?
+++
Let $w$ be the end of a room. Of its three neighbours one comes directly before it on the path. Each of the two others gives a door, except $u$. So a room has one door if $w$ is a neighbour of $u$, and two otherwise. The rooms with one door correspond to the round trips over $uv$: close the path by the road $wu$, or go around the trip from $u$ over $v$ and stop before the return.

Begin at a room with one door and walk on, never back through the door through which one has just come. No room occurs twice. For at the first repetition one would enter a room through a door that was not used before, but the first room has no other door, and each later one has used both. As there are finitely many rooms, the walk stops, at another room with one door.

Join each room with one door to the room at which its walk stops. The walk from there is the same walk backwards. So the rooms with one door form pairs.
:::

::drills pairs

## How long is it?

The proof is a method. It never asks for a decision, and it cannot fail. It looks like the best that one can wish for.

In the net with four towns the second round trip lies behind the first door. In the cube one needs two doors, whichever road one fixes. For the nets with $10$ and with $16$ towns above it took $10$ and $34$.

An upper bound is easy. From $v$ on the path has at most two ways to go at every town. So there are at most $2^{N-2}$ rooms for $N$ towns, and no corridor is longer. That is a huge number, and one would think that the walk passes only a tiny part of the rooms. Perhaps it always finishes after $N^2$ doors, or $N^3$? Small examples do not decide it. To refute it one needs nets in which the walk is long on purpose.

## A piece that looks like a town

Here is the idea. Take a town out of a net and put [a small net in its place][^piece], a *piece*, with three roads leading out of it, where the three roads of the town were. The piece in the margin has seven towns. If a path enters it on one road and leaves it on another, and visits all seven towns in between, it has no choice inside. For every pair of roads there is exactly one [way through][^crossings].

[^piece]: ![piece]
  Seven towns $A, \dots, F$ and $k$. The three roads that lead out begin at $A$, $B$ and $C$.

[^crossings]: ![crossings]
  The only ways from $A$ to $B$, from $A$ to $C$ and from $B$ to $C$ through all seven towns.

So from far away the piece behaves like a town. The round trips of the large net are those of the small one, with the way through the piece filled in. And the walk through the rooms is the old walk as well, as long as the end of the path is far from the piece.

What happens when the end comes near? In the old net the walk uses a road $wk$ from the end $w$ to the town, and the path is bent there. This was one door. In the new net the end now wanders through the piece for a while, and comes out where it came out before. It cannot come out elsewhere, since every path has only one way through.

:::atom comb.corridors.insert | A piece in the place of a vertex
Replace a vertex $k$ by a piece with exactly one way through between any two of its three roads. Then the round trips stay the same outside the piece, and so does the walk. Each door over a road $wk$ is replaced by $t_p$ doors, and each room with the end $k$ by a stay of $s_p$ doors in the piece. The numbers $t_p \ge 1$ and $s_p \ge 0$ depend only on the piece and on the road $p$ on which the path comes to it.
:::

For the piece with seven towns, and a path that comes to it at $A$, one can follow the end from room to room. It takes [ten doors](/atom/comb.corridors.long.proof) to pass the piece. Among these ten, two lead over a road to the inner town $k$, and both times the path comes to $k$ from the same side, from $D$. The walk passes the middle of the piece twice.

::drills price

## Nets within nets

Now put a copy of the piece in the place of its own middle $k$. The two doors at $k$ become two passages through the inner piece, ten doors each. The new piece has $13$ towns, and exactly one way through between any two roads, as before. So we can do it again, and again. Each time six towns are added, and each time the way through is at least twice as long.

::live comb-corridors/walk show=depth

The line under the net is the walk. It is high when the end of the path lies deep. The net with $16$ towns has two pieces, and the end comes into the inner one three times: twice in place of a door over a road to $k$, and once in place of a stay at $k$. With one more piece there are $9$ visits, and then $26$.

:::atom comb.corridors.long | Exponentially many doors
For each $n \ge 0$ there is a graph $G_n$ with $6n + 4$ vertices, all of degree $3$, and an edge that lies in exactly two of its Hamilton cycles, such that the walk from one of them to the other has at least $2^n$ steps.
:::

For $n = 100$ these are $604$ towns, and at least $2^{100}$ doors. That is more than $10^{30}$. A machine that goes through a million million doors in every second would walk for more than forty thousand million years.

:::recall guess
This was your guess. How many towns does it take until the promise $2^n$ exceeds it?
:::

The first nets with such a long walk were found by Adam Krawczyk in 1999, twenty-one years after the walk itself. They look different from the ones here.

## Certain, and out of reach

There are two sentences here that sound alike. "A second round trip exists" is proved, for every net with three roads at each town. "Here it is" is another matter. The proof even shows the way to it, step by step, and still the way can be useless.

It is the walk that is long. The trip need not be hidden. In the nets $G_n$ one can write it down at once: leave the outermost piece on the third of its roads in place of the second, and in each piece, from outside to inside, take the only way through. The walk does not know that the net was built of pieces.

For an arbitrary net nobody has published a method that is always fast, in the sense that its number of steps stays below a fixed power of the number of towns. In 2020 Argyrios Deligkas, George Mertzios, Paul Spirakis and Viktor Zamaraev described [one][^source] that needs at most a constant times $1.2311^N$ steps for $N$ towns. That is much better than trying everything, and still far too much for a large map. It has not been shown that a fast method is impossible.

[^source]: "Exact and Approximate Algorithms for Computing a Second Hamiltonian Cycle", MFCS 2020.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If every room has one door or two, whoever enters at a dead end leaves at a dead end.
- So one can prove that a thing exists by counting ends, without having seen it.
- A proof may contain a method, and the method may be hopeless.
- To make something long, build a piece that behaves like a point from outside, and put it into itself.
- What has to be proved about the piece must be strong enough that one can use it again inside.
:::

## Problems

:::write three proof | Never exactly two
Let $G$ be a graph in which every vertex has degree $3$. Prove that if $G$ has a Hamilton cycle, then it has at least three.
+++ hint
Take a second one through some edge of the first. Then choose another edge, more cleverly.
+++
Let $H_1$ be a Hamilton cycle and $e$ one of its edges. The number of Hamilton cycles that contain $e$ is even and not $0$. So there is a second one, $H_2$.

Both have as many edges as $G$ has vertices, and they are different. So $H_1$ has an edge $f$ that is not in $H_2$. Again there is a second Hamilton cycle $H_3 \ne H_1$ that contains $f$. It is not $H_2$, since $f$ is not in $H_2$. So there are three.

The nets $G_n$ have exactly three, so one cannot promise more.
:::

::problem x.comb.corridors.odd-degrees
