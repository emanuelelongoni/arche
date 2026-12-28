---
id: dev.comb.nets.group.follow-the-hole
title: What can sliding do to the tiles?
status: draft
commission: the reading "what-sliding-does" of the inquiry "sliding" in docs/proposals/levels
mathematics: dev.comb.nets.group.follow-the-hole/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Six places are joined in a ring. On five of them lies a tile, and the sixth is empty. A tile beside the empty place may slide into it. Nothing else is allowed: no tile is lifted, and none jumps.

::live comb-nets/ring

The tiles $a$ and $b$ shall change places, and all others shall be where they were.

:::pause no
Can it be done on the ring?
+++
No. Go round the ring from the empty place and read the tiles: $a, b, c, d, e$. When a tile slides, it moves into the gap beside it and overtakes nobody. So if one goes round and round, one always reads $a, b, c, d, e, a, b, c, \dots$ and only the place where one begins to read may change. In the wanted order one would read $b, a, c, d, e$.
:::

On a ring the tiles can only follow one another. So let us add something. [One more line][^lines] may be drawn between two places of the ring that have none yet.

[^lines]: ![lines]
  Up to turning and reflecting, there are only two ways to draw a new line. It cuts off a triangle, or it makes two squares.

::live comb-nets/ring show=line

:::write guess line
Which orders of the tiles can be reached after one more line has been drawn? Does it matter which line it is? Guess in one line.
:::

## Follow the hole

A move changes the places of one tile and of the empty place, which we call the *hole*. With many tiles on the way it is easy to lose one's bearings. But there is only one hole. So let us follow the hole and forget the tiles for a while. It goes along the lines from place to place, and wherever it may go next, some tile must move. *The walk of the hole decides everything.*

:::atom comb.nets.puzzle | Tiles on a net
A *net* is a finite connected graph with at least two vertices, its *places*. On each place but one lies a tile, and all tiles are different. A *move* shifts a tile along a line into the hole.

Let $v$ be a place, and let the hole go on a walk that begins and ends at $v$. The *permutation of the walk* sends the place $s$ to the place $t$ if the tile that lay on $s$ at the beginning lies on $t$ at the end. All permutations that arise in this way form the set $W_v$.
:::

Let us send the hole [once round the ring][^round]. Number the places $0, 1, \dots, 5$, with the hole on $0$, and let it go to $1$, to $2$ and so on. With its first step the tile from $1$ comes to $0$. Then the tile from $2$ comes to $1$, the tile from $3$ to $2$, and so on. At last the hole stands on $5$. It goes home to $0$, and the tile that has waited there comes to $5$. So every tile has moved one place on, against the direction of the hole, and the first one has jumped over the hole:

$$(5\;4\;3\;2\;1) .$$

[^round]: ![round]
  The hole goes round clockwise (dashed). Each tile moves one place the other way. The tile from $1$ passes over the place of the hole.

In the bracket each place is sent to the next one, and the last to the first. The same happens on every ring in every net, however many places it has. If the hole goes along $v, u_1, u_2, \dots, u_m$ and back to $v$, the permutation is $(u_m \, \dots \, u_2 \, u_1)$. The tiles beside this ring stay where they are.

::drills rounds

## Orders that can be reached

Two walks from $v$ to $v$ can be done one after the other, and a walk can be gone backwards. If the hole goes to a neighbour and at once back, nothing has happened. So $W_v$ is a [group][^group].

[^group]: Whatever is in it can be [combined and undone](/read/dev.grp.foundations.units-of-a-monoid.undo) without leaving it. In a product the permutation on the right is done first. So a walk that goes first along $\omega$ and then along $\omega^\prime$ has the permutation $\pi_{\omega^\prime}\pi_\omega$.

How does one get from this group to the question which positions can be reached? Let two positions have the hole at $v$, and let $\sigma$ carry each tile from its place in the first to its place in the second. To come from the one to the other means to find a walk with the permutation $\sigma$. So it is possible exactly if $\sigma$ lies in $W_v$. It does not matter which tiles lie where, only how they have to move.

:::pause
On the ring with five tiles, how many elements has $W_0$? Into how many classes do all positions fall, if two positions are in one class when one can be reached from the other?
+++
If one leaves out steps that are at once undone, the hole goes round the ring some number of times in one direction. One round is a cycle of length $5$, and five rounds bring every tile home. So $W_0$ has $5$ elements.

With the hole on $0$ there are $5! = 120$ orders of the tiles. From each one can reach $5$, itself included. So there are $120 : 5 = 24$ classes. Positions with the hole elsewhere give no new classes, for from each of them one can bring the hole to $0$.
:::

:::atom comb.nets.group | The group decides
Let a net have $n + 1$ places, and so $n$ tiles.

- $W_v$ is a group. Of two positions with the hole at $v$, one can be reached from the other exactly if the permutation that carries the first to the second lies in $W_v$.
- All positions together fall into $n! / |W_v|$ classes, such that one position can be reached from another exactly if both are in one class.
- For another place $w$ the group $W_w$ consists of the same permutations with other names for the places. In particular it has as many elements.
:::

Why is the last line true? Choose a walk $\alpha$ from $v$ to $w$. It brings the tiles from the places other than $v$ to the places other than $w$, and this gives the new names. A walk from $w$ to $w$ becomes one from $v$ to $v$ if one goes first along $\alpha$ and at the end back along $\alpha$. So it is enough to study one place for the hole.

::drills classes

## A line that cuts off a triangle

Join the places $0$ and $2$. Now there is a [small ring][^triangle] of three places, $0, 1, 2$, with only two tiles on it. Send the hole round it. The permutation is $(2\;1)$, which means that the tiles on $1$ and $2$ have changed places. Everything else is where it was.

[^triangle]: ![triangle]
  Three steps of the hole, $0, 1, 2, 0$. The two tiles have changed places.

So $a$ and $b$ can be exchanged, in three moves. And what about the others?

:::pause
Let the net be a ring with any number of places from four on, and one more line that cuts off a triangle. Show that *every* order of the tiles can be reached. You have two tools: the round on the triangle and the round on the whole ring.
+++
Let the hole stand at an end of the new line. If two tiles follow each other on the ring, turn the whole ring until they lie on the two places of the triangle. Exchange them there, and turn the ring back. Then these two have changed places, and nothing else has happened.

So any two tiles that follow each other can be exchanged. With such exchanges every order can be made. First bring the tile that shall be first to the front, step by step, then the second one behind it, and so on.
:::

One line has turned $24$ classes into a single one.

## A line that makes two squares

Now join $0$ and $3$ instead. The new line makes two squares. A round on the first one gives $(3\;2\;1)$, and one on the second one $(5\;4\;3)$. Each moves three tiles, and nowhere do two tiles simply change places. Is this bad luck, or is there a reason?

Regard the hole as a sixth tile. Then each move is an *exchange*, namely of a tile and the hole. An [exchange changes the sign][^sign] of a permutation. So we have to know whether the hole made an even or an odd number of steps. And this can be [seen from the colours][^colours].

[^sign]: A permutation that is a product of an even number of exchanges is called *even*, the others *odd*. No permutation is both. [This is a theorem](/read/dev.grp.permutations.sign.twenty-five-exchanges), and it is the reason why two neighbouring tiles in the well-known frame with fifteen tiles cannot be exchanged.

[^colours]: ![colours]
  Left: every line joins a full place and a hollow one. Right: with a triangle this cannot be done, since $0$, $1$ and $2$ would need three colours.

Paint the places $0, 2, 4$ dark and $1, 3, 5$ light. Then every line joins a dark place and a light one, the new line from $0$ to $3$ too. With each step the hole changes its colour. When it is home again, it has made an even number of steps. So every permutation in $W_0$ is even. But to exchange $a$ and $b$ and nothing else is odd. It cannot be done.

With the triangle no such colouring is possible, for its three places would have to have three different colours. And in fact, the round on the triangle has three steps.

:::atom comb.nets.group | When the sign forbids something
The permutation of a walk of the hole is even exactly if the number of its steps is even. So if the places can be painted with two colours such that every line joins two different colours, $W_v$ contains only even permutations. If they cannot, $W_v$ contains an odd one.
:::

For the second half one needs a theorem on graphs: [if two colours are not enough, there is a ring of odd length][^odd]. Send the hole to it, once round, and back on the same way. The number of steps is odd.

[^odd]: Paint a place dark. Paint its neighbours light, the new neighbours of these dark, and so on. If this fails, two neighbours have the same colour, and the two ways back from them close to a ring of odd length. [The theorem](/atom/comb.graphs.bipartite)

In the ring of six there are nine pairs of places without a line. Six of them cut off a triangle, and three join opposite places. After one of the six, everything can be reached. After one of the three, at most half of all orders.

::drills colours

:::recall guess
Did you expect that it matters which line is drawn?
:::

## One place too important

It seems that we know now what is needed: the net must not be a mere ring, and two colours must not be enough. Let us test this on a small net. Two triangles [have one corner in common][^gate]. There are five places and four tiles. It is no ring, and it even has two triangles.

[^gate]: ![gate]
  The hole stands on the common corner. The two tiles on the left never come to the right.

:::pause
How many of the $4! = 24$ orders can be reached, with the hole on the common corner at the end?
+++
Only $4$. Let the hole go to the left. The tile that it meets there comes to the common corner. Now the hole is on the left side, and the way to the right is blocked by this very tile. The hole can get out only if the tile on the corner slides back to the left. So no tile ever changes sides. One can exchange the two tiles on the left, and the two on the right, and this makes $2 \cdot 2 = 4$ orders. There are $24 : 4 = 6$ classes.
:::

:::atom comb.nets.false-connected | One odd ring is not enough
There is a net that is not a ring, in which two colours are not enough, and in which nevertheless not every position can be reached from every other one: two triangles with one common corner.
:::

A place like this is a [gate][^cut]. If one takes it away, the net falls apart. When the hole leaves the gate to one side, the first tile that it meets there comes to stand on the gate, and the hole can only come out again if this tile slides back. So whenever the hole stands on the gate, every tile is on its own side.

[^cut]: In a graph such a vertex is called a *cut vertex*. A connected graph with at least three vertices and without a cut vertex is called *2-connected*. In such a graph any two vertices lie on a common ring.

::drills gates

## Your own net

So far three things have stood in the way. The net is a single ring, and then the tiles can only follow one another. Two colours are enough, and then only even permutations are possible. Or there is a gate.

::live comb-nets/own-net

Are there other obstacles? This question is much harder. To show that something *cannot* be done, one good reason is enough. To show that everything else *can* be done, one has to find a way for every order, on every net. [That is another story](/read/dev.comb.nets.wilson.undo-in-the-wrong-order), and it ends with a surprise.

:::write whole-proof proof | From memory
A frame has two rows with three places each. Places that are side by side or one above the other are joined. Five tiles lie in it, and the place at the lower right is empty. Prove that two tiles cannot be exchanged while the hole and the three other tiles end where they were.
+++ hint
Regard the hole as a sixth tile. What is a move then?
+++ hint
Paint the frame like a chessboard.
+++
Regard the hole as a sixth tile. Then each move exchanges it with another tile, so after $m$ moves the six have undergone a product of $m$ exchanges.

Paint the places like a chessboard. Each line joins two different colours. So with every move the hole comes to the other colour. At the end it is where it was, so $m$ is even. But the wanted change is a single exchange. A permutation is not at the same time a product of an even number of exchanges and of an odd number. So the change is impossible.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If many things move at once, look for the one whose way decides all others. Here it is the hole.
- When moves can be combined and undone, ask for the group of all that they can do. The number of its elements tells how many classes there are.
- A sign forbids, and it costs nothing to look at it first: can the places be painted with two colours?
- If a condition seems to be enough, try it on the smallest example that has a weak point.
:::

## Problems

:::write two-squares proof | Two squares at a corner
Two squares have one corner in common. So there are seven places and six tiles. Into how many classes do the positions fall?
+++ hint
Put the hole on the common corner. What does a round on one of the squares do?
+++
Put the hole on the common corner. It is a gate, so no tile changes sides, and each side is a ring of four places with three tiles. On each side the hole can only go round, and a round is a cycle of three tiles. So on each side $3$ of the $6$ orders can be reached, and together $3 \cdot 3 = 9$. There are $6! = 720$ orders of the tiles. So there are $720 : 9 = 80$ classes.
:::

:::write four-places proof | How many moves?
Four places are joined in a ring, and one more line joins $0$ and $2$. On $1, 2, 3$ lie the tiles $a, b, c$, and the hole is on $0$. How can $a$ and $c$ be exchanged, so that $b$ and the hole are back at the end? Show that an odd number of moves is needed.
+++ hint
The hole stands on two triangles, $0, 1, 2$ and $0, 2, 3$. Each round exchanges two tiles.
+++ hint
$(1\;3) = (1\;2)(2\;3)(1\;2)$.
+++
A round on the triangle $0, 1, 2$ exchanges the tiles on $1$ and $2$, and one on $0, 2, 3$ those on $2$ and $3$. From $a, b, c$ on the places $1, 2, 3$ the first round makes $b, a, c$, the second one $b, c, a$, and the first one again $c, b, a$. Now $a$ and $c$ have changed places, after nine moves.

The number of moves is odd, because each move is an exchange of a tile with the hole, and all together must be a single exchange, which is odd.

It can be done with fewer. Send the hole along $0, 1, 2, 0$, then along $0, 3, 2, 0$, then along $0, 2, 1, 0$. Now the step from $2$ to $0$ at the end of the second round is undone at once by the third one. Leave both out, and seven moves remain: $0, 1, 2, 0, 3, 2, 1, 0$.
:::

::problem x.comb.nets.ring
