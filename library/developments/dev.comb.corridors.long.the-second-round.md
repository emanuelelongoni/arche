---
id: dev.comb.corridors.long.the-second-round
title: How far is it to the second round trip?
status: draft
commission: docs/commissions/trust-2026-12/11-hard-questions.md
mathematics: dev.comb.corridors.long.the-second-round/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

In a country exactly three roads meet in every town, and no two roads join the same two towns. A traveller has found a round trip that visits every town once and comes home. Finding it was hard work. Whether one can go along every *road* exactly once can be [seen at a glance](/read/dev.comb.graphs.eulerian.every-line-once). For the towns, if any number of roads may meet, [no rule is known](/atom/logic.complexity.hamilton-cycle) that decides it quickly on every map. And for some maps there is no round trip at all.

Now the traveller is bored with the trip and asks for another one. It may begin with the same road, but it must use some road that the old trip does not use. So the old trip backwards does not count.

::live comb-corridors/another

On these maps there is another one. That may be luck. Try to draw a country of this kind in which the traveller asks in vain. Nobody will ever draw one. A second trip always exists, and from the first one can walk to it in small steps, without ever having to choose.

The first trip was hard work, and the second seems to be a gift. How far does one have to walk?

:::write guess line
A country has $604$ towns, and one round trip is known. How many small changes might it take to come to a second one, if each change is forced by the one before? Guess in one line.
:::

## Bend the end of the path

Take the last road out of the round trip. What is left is a path through all towns. It begins at a town $u$, goes first to a town $v$, and ends somewhere, at $w$. Keep the first road $uv$ from now on.

The town $w$ has three roads. One of them is the road on which the path arrives. Take another one, to a town $x$ that is not $u$, and [bend the path][^bend]: go along it as far as $x$, jump from there to $w$, and walk the rest backwards. This is again a path through all towns, and it begins with the same road. It has a new end.

[^bend]: ![bend]
  The road $wx$ comes in, and the road after $x$ goes out. The new end is the town that came after $x$. Between the two changes there is a stick with a loop, and so one speaks of the *lollipop method*.

Let us call each path through all towns that begins with $uv$ a *room*, and each such change a *door* between two rooms. A door can be used in both directions: from the new end the road to $x$ leads back.

::live comb-corridors/walk

::drills doors

## A corridor has two ends

In each of these nets the walk comes to a second round trip, and there it stops. Why does it never end anywhere else?

How many doors does a room have? The end $w$ has two roads besides the one on which the path arrives. Each of them gives a door, except a road to $u$. So there are two doors, or one. There is only one exactly if $w$ is a neighbour of $u$, and then the road $wu$ closes the path to a round trip.

So the round trips over the road $uv$ are the rooms with one door. All others have two. A house in which no room has more than two doors has no crossings. It consists of corridors, and perhaps of corridors that run in a circle. Whoever begins at a dead end can only walk on.

:::pause
Could the walk go on for ever, or run into a circle?
:::

There are only finitely many rooms. So if the walk went on for ever, it would come to some room a second time. Look at the first time this happens. The walk would have to come in through a door that it has not used yet. But in a room on its way it has used both doors, one to come in and one to go out, and the room in which it began has only one. So there is no such door.

So the walk stops, and it can stop only at another dead end. That is a second round trip.

:::atom comb.corridors.second-cycle | A round trip never comes alone
Let $G$ be a graph in which every vertex has degree $3$, and let $uv$ be an edge. The walk that begins in a room with one door ends in another room with one door. So the number of Hamilton cycles that contain $uv$ is even.
:::

A round trip through all vertices is called a *Hamilton cycle*, and a graph in which all vertices have degree $3$ is called *cubic*. That the number is even was found by Cedric Smith, and William Tutte published it in 1946. The walk through the rooms is due to Andrew Thomason, in 1978.

:::note
*Count or walk.* In every finite graph [the number of vertices with odd degree is even](/read/dev.comb.graphs.maps.same-graph). Take the rooms as vertices and the doors as edges, and the pairs are there at once. But this count does not say where the second dead end is. The walk leads to it.
:::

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

How can one make a long walk? Large nets are hard to survey. So take a short walk in a small net, and make it longer without changing where it goes.

Take a town out of a net and put [a small net in its place][^piece], a *piece*, with three roads leading out of it, where the three roads of the town were. From far away nobody should notice it. A path passes a town in one way only, from one of its roads to another. So we need a piece that leaves no choice either: whoever enters it on one road, visits all its towns and leaves on another road must have exactly one way to do so.

[^piece]: ![piece]
  Seven towns $A, \dots, F$ and $k$. The three roads that lead out begin at $A$, $B$ and $C$.

:::pause
A path enters the piece with seven towns at $A$ and leaves it from $B$. In between it visits all the others. Which way does it take?
+++
From $A$ it cannot go to $B$, for then it would be out too early. So it goes to $D$, and in the same way it must come to $B$ from $E$. The road that leads out at $C$ is not used, so the path passes $C$ on the two other roads, from $D$ to $F$. Now it stands at $F$ and has to come to $E$, and only $k$ is missing. The way is $A, D, C, F, k, E, B$.
:::

There is only one way from $A$ to $B$, and in the same manner one finds that there is only one from $A$ to $C$, and only one from $B$ to $C$. Hence the round trips of the large net are those of the small one, with the way through the piece filled in. The walk through the rooms is the old walk, as long as the end of the path is far from the piece.

[^crossings]: ![crossings]
  The only ways from $A$ to $B$, from $A$ to $C$ and from $B$ to $C$ through all seven towns.

What happens when the end comes near? In the old net the path bends over a road $wk$ from its end $w$ to the town. In the new net this road leads into the piece. As soon as it is used, all three roads of the piece are in use. The end is now inside. It can only bend the path inside, and outside nothing changes, until one of the three roads falls out.

Which one? Not the road on which the path first comes in. If it were the road from $w$, everything outside would be as before, and inside there is only one way: we should be back in a room where we have been, and a walk through a corridor never comes back. So it is the third road, the same one that falls out in the old net. The end comes out where it came out before. Only the door has become longer.

And if the path of the old net ends at the town itself? Then in the new net it ends somewhere in the piece, and the end stays inside for some doors. If the old walk goes on from there, so does the new one.

:::atom comb.corridors.insert | A piece in the place of a vertex
Replace a vertex $k\ne u$ by a piece with exactly one way through between any two of its three roads. Then the round trips stay the same outside the piece, and so does each walk whose first and last room do not end at $k$. Each door over a road $wk$ is replaced by $t_p$ doors, and each room with the end $k$ by a stay of $s_p$ doors in the piece. The numbers $t_p \ge 1$ and $s_p \ge 0$ depend only on the piece and on the road $p$ on which the path comes to it.
:::

For the piece with seven towns and a path that comes to it at $A$ you have paid the price already. Put this piece, with [its three ways through][^crossings], in the place of one of four towns. This gives the net with $10$ towns. One door has become ten.

::drills price

## Nets within nets

Ten for one is a fixed price, and a fixed price does not make a walk very long. But the piece has a town $k$ in its middle. Nothing forbids us to put a piece there as well.

:::figure ten
The ten doors, seen at the piece, with $A$ at the top, $B$ on the right and $C$ on the left. The road that has just come in is red, and the large dot is the end of the path, if it lies in the piece.
:::

:::pause
Then some of the ten doors become longer. What must one look for in the ten doors, if one wants to know how many there are now?
+++
The doors over a road to $k$, for each of these is replaced by a passage through the inner piece. Its price depends on the road on which the path comes to $k$. And the rooms in which the path ends at $k$, for there the end stays in the inner piece for some doors. All other doors remain as they are.
:::

In the figure the middle is shaded at these places. The end jumps to $k$ twice, at the doors $5$ and $9$. Both times the path comes to $k$ from the same side, from $D$. ([The proof](/atom/comb.corridors.long.proof) lists all the rooms.) This is the whole secret of the piece: *on its way through, the walk pays for the middle twice.*

So put a copy of the piece in the place of $k$, turned so that $D$ is joined to its $A$. The doors $5$ and $9$ become two passages through the inner piece, ten doors each. Eight doors remain. After door $2$ the end stands at $k$, and there it now stays for $6$ doors. Together this is $8 + 2 \cdot 10 + 6 = 34$, the number for the net with $16$ towns.

The new piece has $13$ towns, and again exactly one way through between any two roads. For only three roads lead to its inner piece. So a path that comes from outside and goes out again passes the inner piece in one go, as it would pass a town. That was all we needed of the old one. So we can do it again, and again. Each time six towns are added, and each time a path that comes in at $A$ needs at least twice as many doors to pass the piece.

::live comb-corridors/walk show=depth

The line under the net is the walk. It is high when the end of the path lies deep. In the net with $16$ towns the end comes into the inner piece three times: at the two doors, and for the stay. With one more piece there are $9$ visits, and then $26$. The walks have $34$, $99$ and $275$ doors, and indeed $99 = 8 + 2 \cdot 34 + 23$ and $275 = 8 + 2 \cdot 99 + 69$, where $23$ and $69$ are the doors of the stay.

:::atom comb.corridors.long | Exponentially many doors
For each $n \ge 0$ there is a graph $G_n$ with $6n + 4$ vertices, all of degree $3$, and an edge that lies in exactly two of its Hamilton cycles, such that the walk from one of them to the other has at least $2^n$ steps.
:::

For $n = 100$ these are $604$ towns, and at least $2^{100}$ doors. That is more than $10^{30}$. A machine that goes through a million million doors in every second would walk for more than forty thousand million years.

::drills levels

:::recall guess
This was your guess. Even if you wrote a million, $124$ towns are enough to exceed it.
:::

No fixed power of the number of towns bounds the walk. Whether one takes $N^2$, $N^3$ or $N^{10}$ doors for $N$ towns, $2^n$ exceeds it as soon as $n$ is large, since $N$ is only $6n + 4$.

The first nets with such a long walk are due to Adam Krawczyk, in 1999, twenty-one years after the walk itself. Kathie Cameron mended small mistakes in them in 2001.

## The same trip, backwards

Somebody has walked through all the doors and has come to the second round trip. The traveller is soon bored again. At the beginning the old trip backwards did not count as another one. But one can begin a *walk* with it. The town $u$ stays the same, and now another road comes first and is kept.

Is this walk as long as the other one? Walk to the end, turn the trip that you have found, and walk again.

::live comb-corridors/walk show=turn

With $16$ towns the first walk has $34$ doors, and the walk from its end, backwards, has $7$. With $22$ towns there are $99$ and $10$, with $28$ towns $275$ and $13$. One way each new piece more than doubles the walk. The other way it costs three doors. Backwards is not always short: turn the trip at the end of this walk as well, and with $16$ towns the next walk has $24$ doors.

:::pause
In the net with $10$ towns the trip that was found is $u, A, D, C, F, k, E, B, w, z$. The figure of the ten doors begins with it, for it shows the same corridor from its other end. Backwards it is $u, z, w, B, E, k, F, C, D, A$. Here the roads that lead out at $A$, $B$ and $C$ go to $u$, $w$ and $z$. Write down the four doors. What does the end of the path do at $k$?
+++
In the piece the path is first $BEkFCDA$, then $BADCFkE$, then $BADCFEk$, then $BADkEFC$. With the fourth door the end leaves the piece over the road from $C$ to $z$. The end never jumps over a road to $k$. It only stands there once, after the second door.
:::

On this way the walk meets the middle only once. Put a piece in the place of $k$. After two doors the end is in the inner piece. There the path has come in at the same corner, $B$, and there is the same work to do, only from its end to its beginning. Then follows one more door, and the end stands at $C$. So each layer adds three doors to those of the layers inside it, and at last one door leads out. With $n$ pieces these are $3n + 1$ doors. On the long walk the end stays in the middle once as well. But there the path comes in at $C$, and the stay itself grows from layer to layer: $6$, $23$, $69$ doors. *What a middle costs depends on whether the end passes it or only stays there, and on the side from which the path comes.*

In the net with $604$ towns the walk over the one road has more than $10^{30}$ doors. Turn round the trip that it finds, and the walk over the other road has $301$.

So should one begin with every road at once, in both directions, and see who arrives first? From the trip that was found this is a good plan, since one of the walks has only $3n + 1$ doors. From the trip that was given at the beginning it helps much less. The shortest of all its walks has $9$ doors with $16$ towns, $19$ with $22$, $33$ with $28$, and $2101$ with $76$. These numbers come from trying all walks by computer. Whether they go on growing like this, they do not say.

## Certain, and out of reach

"A second round trip exists" is proved, for every net with three roads at each town. "Here it is" is another matter. *One can know that a thing is there, know the way to it, and still not live to arrive.*

It is the walk that is long. The trip need not be hidden. In the nets $G_n$ one can write it down at once: leave the outermost piece on the third of its roads in place of the second, and in each piece, from outside to inside, take the only way through. The walk does not know that the net was built of pieces.

For an arbitrary net nobody has published a method that is always fast, in the sense that its number of steps stays below a fixed power of the number of towns. In 2020 Argyrios Deligkas, George Mertzios, Paul Spirakis and Viktor Zamaraev described [one][^source] that needs at most a constant times $1.2311^N$ steps for $N$ towns. That is much better than trying everything, and still far too much for a large map. It has not been shown that a [fast method][^ppa] is impossible.

[^source]: "Exact and Approximate Algorithms for Computing a Second Hamiltonian Cycle", MFCS 2020.

[^ppa]: There are more searches in which something must exist because ends come in pairs. In 1994 Christos Papadimitriou gathered them in a class called *PPA*. Whether all of them can be done fast is not known.

## And with four roads?

Let now four roads meet in every town, and still no two between the same two towns. Paths can be bent as before. But the end $w$ has three roads besides the one on which the path arrives. So a room has three doors, or two if one of these roads leads to $u$.

The round trips are still special, but they are no longer dead ends. They are the rooms with two doors, and one can walk right through them. In the others one has to choose. There are still pairs, but of the wrong rooms: now it is the number of rooms that are *not* round trips that must be even.

For five roads in every town, and for every odd number, the idea can be saved, as the last problem shows. For four the proof is lost. Is the theorem lost as well? John Sheehan conjectured in 1975 that here, too, a round trip never comes alone. [Nobody has proved it][^sheehan], and nobody has found a country that refutes it. With $23$ roads in every town, or with any larger number, the same for all towns, there is always a second trip. Penny Haxell, Ben Seamone and Jacques Verstraëte proved this in 2007. A preprint of November 2026 announces it from $17$ roads on.

[^sheehan]: The state of things is described in Haiyang Liu, Xu Liu and Bo Ning, "Every $r$-regular Hamiltonian graph with $r \ge 17$ contains a second Hamilton cycle", [arXiv 2611.06985](https://arxiv.org/abs/2611.06985).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a finite house has no room with more than two doors, whoever enters at a dead end comes out at another dead end.
- So one can prove that a thing exists by counting ends, without having seen it.
- A proof may contain a method, and the method may be hopeless. In the same net it may be quick if one begins with another road.
- To make a walk long, build a piece that behaves like a point from outside, in which the walk passes one point twice, and put it into itself there.
- What one proves about the piece must be enough to use it again inside.
:::

## Problems

:::write triangle short | The smallest piece
Put a triangle with the corners $A$, $B$, $C$ in the place of a town. At each corner one road leads out. (a) Show that there is exactly one way through between any two of these roads. (b) A path comes in at $A$, passes the triangle, leaves it from $B$, and ends at the town $z$ to which the road from $C$ leads. How many doors does the walk need now to pass the triangle? (c) At which corners does the walk pass over a road to the corner from the end of the path, and how often? Compare with the piece of seven towns.
+++ hint
Write only what happens in the triangle. At the beginning it is $ACB\,\cdot$, with the end outside. The first door gives $AC\cdot B$.
+++
(a) Whoever goes from one corner to another and visits the third has to visit it in between.

(b) The dot stands for the part of the path outside. The rooms are $ACB\,\cdot$, then $AC\cdot B$, then $AB\cdot C$, then $ABC\,\cdot$. In the last one the path leaves the triangle from $C$, and its end is outside again. So these are three doors in place of one.

(c) The end jumps over a road to $C$, then to $A$, then to $B$, once to each. If a longer piece is put in the place of one corner, its price is paid only once on the way through. So this count promises no doubling. In the piece with seven towns the end jumps to $k$ twice, and both times the path comes to $k$ from the same side.
:::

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
