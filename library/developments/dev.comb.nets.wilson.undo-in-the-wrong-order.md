---
id: dev.comb.nets.wilson.undo-in-the-wrong-order
title: How can one move only three tiles?
status: draft
commission: the reading "only-three-tiles" of the inquiry "sliding" in docs/proposals/levels
mathematics: dev.comb.nets.wilson.undo-in-the-wrong-order/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

Two rings of six places have one line in common. That makes ten places. On nine of them lies a tile, and one is empty, the *hole*. A tile beside the hole may slide into it, and nothing else is allowed.

If the hole goes once round the left ring, the five other tiles of this ring move one place on. A round on the right ring moves five tiles too. You may do these rounds as often as you like, in any order and in both directions.

::live comb-nets/rounds

The places can be painted with two colours so that every line joins two different ones. So a walk that brings the hole home [makes an even permutation][^even] of the tiles, and nobody can exchange two tiles and leave the rest. The least that one can hope for is to move *three*. But each round moves five.

[^even]: Each move exchanges a tile with the hole, and the hole comes home only after an even number of moves. [What can sliding do to the tiles?](/read/dev.comb.nets.group.follow-the-hole)

:::write guess line
How could one use large rounds to make a small change? Guess in one line, or say what you have tried.
:::

## In the wrong order

Go round on the left, then on the right. How does one undo this? As with shoes and socks, in the opposite order: first the right round back, then the left one. Then everything is as it was, and nothing is gained.

Now do it wrong. *Left, right, left back, right back.* If the two rounds had nothing to do with each other, this too would undo everything. But they have [one place in common][^share], the lower end $y$ of the common line. Only a tile that passes through $y$ can notice that the order was wrong.

[^share]: ![share]
  The hole stands on $x$. The left round moves the tiles on $L$ and on $y$, the right one those on $R$ and on $y$.

:::pause
Follow a tile that lies on the left ring, but neither on $y$ nor on the place from which the left round would bring it to $y$. Where is it after the four rounds?
+++
At home. The left round moves it one place on, to a place of the left ring that is not $y$. The right round does not touch it there. The left round back brings it home. And the right round back does not touch it at home either.
:::

For a tile on the right ring it is the same, if it is neither on $y$ nor just before it. So at most three tiles are left that can have changed: the one on $y$, the one on the place $l$ just before $y$ on the left, and the one on the place $r$ just before $y$ on the right. Let us [follow them][^three]. The first three columns are left, right, left back, and the last one is right back.

[^three]: ![three]
  All others are at home. These three have gone round.

$$\begin{array}{c|cccc} y & y^\prime & y^\prime & y & r \\ l & y & y^{\prime\prime} & y^{\prime\prime} & y \\ r & r & y & l & l \end{array}$$

Here $y^\prime$ is the place after $y$ on the left ring, and $y^{\prime\prime}$ the one after $y$ on the right ring. So the tile from $y$ ends on $r$, the one from $r$ ends on $l$, and the one from $l$ on $y$. Three tiles have gone round, and nothing else has happened.

It did not matter how long the rings were. In fact it did not even matter that there were rings.

:::pause
Let $\sigma$ and $\tau$ be two permutations of any points. Suppose that exactly one point $y$ is moved by both. What does $\tau^{-1}\sigma^{-1}\tau\sigma$ do? The factor on the right is done first.
+++
It is a cycle of length $3$. The argument was only about which points are moved by $\sigma$ and which by $\tau$. If a point $s$ is moved by $\sigma$, and neither $s$ nor $\sigma(s)$ is $y$, then $\tau$ fixes both, and $s$ comes home. In the same way for $\tau$. The points $y$, $\sigma^{-1}(y)$ and $\tau^{-1}(y)$ are left. They are different, for the second is moved by $\sigma$ only and the third by $\tau$ only. The table shows that $y \mapsto \tau^{-1}(y) \mapsto \sigma^{-1}(y) \mapsto y$.
:::

A product of this form is called a [*commutator*][^commutator]. If $\sigma$ and $\tau$ commute, it is the identity. The less the two disturb each other, the less it moves. That is the whole art: *take two large moves that hardly meet, and undo them in the wrong order.*

[^commutator]: Whoever solves a twisted cube uses this trick all the time. The letters $\sigma^{-1}\tau^{-1}\sigma\tau$ and $\tau^{-1}\sigma^{-1}\tau\sigma$ are both in use. Each is a commutator, the second of the two inverses.

::drills wrong-order

## From three tiles to all even orders

One small round of three is a beginning. If we move the three tiles that we want to the right places first, do the small round, and move them back, then these three have gone round. But can any three tiles be brought to these places?

This much is clear: what we cannot do is to *break up* the places into groups that always stay together. Suppose that somebody divides the places other than $x$ into groups, so that every walk of the hole carries each group as a whole to a group. Call this a *faithful* division. Two divisions are always faithful, the one into single places and the one into a single group. If there is no other, and if all places can be reached from each other, one says that the group of the walks is [*primitive*][^primitive].

[^primitive]: The rotations of a square are not primitive on its corners: opposite corners stay opposite. The two pairs of opposite corners are a faithful division. [More about this](/atom/grp.linear.primitive-actions-and-blocks)

:::atom grp.permutation-groups.jordan | One short cycle is enough (Jordan)
Let $G$ be a group of permutations of a finite set that is primitive. If $G$ contains a cycle of length $3$, then $G$ contains all even permutations. If $G$ contains an exchange of two points, it contains all permutations.
:::

*The idea of the proof.* Call two places related if some cycle of length $3$ in $G$ moves both of them. One can show that this relation divides the places into groups. The division is faithful, for if $g$ carries the three places of a cycle to three others, then $G$ contains the cycle on these too: go back with $g$, go round, and return. So there is only one group, and any two places are related. From this it is a small step to all cycles of length $3$, and [these generate all even permutations](/atom/grp.permutations.three-cycles-generate-an).

So we have to see that our walks allow no faithful division but the two. Let two places $x$ and $y$ be joined by [three ways][^ways] that do not meet on the way. This is the picture of any two rings that have a line or a longer piece in common.

[^ways]: ![ways]
  Two ends and three ways. Any two of the ways form a ring. A place on one way, such as $z$, is not touched by the round on the two others.

:::pause
The hole is on $x$. Suppose that in a faithful division $y$ is in one group with another place $z$. Then $z$ lies on one of the three ways. Look at the round on the two *other* ways. What does it do with this group?
+++
It does not move $z$. So the group of $z$ is carried to a group that contains $z$, and this is the same group again. But $y$ is moved, to a place that must then be in the group as well. If one goes round again and again, $y$ visits all places on the two other ways. So all of these are in the group.

At most one of the three ways is a mere line, because two places are joined by one line at most. So on one of the two other ways there is a place $z^\prime$, and it is in the group. Now the same argument with $z^\prime$ shows that the places on the way of $z$ are in the group too. So the group contains everything.
:::

And each place can be carried to $y$ by a round. So if $y$ is alone in its group, every place is alone. The group of the walks is primitive. With the cycle of three and Jordan's theorem we have an answer for the two rings. *All even orders of the nine tiles can be reached*, and these are $9! / 2 = 181\,440$.

## If the rings have more in common

Our trick needed two rounds that share a single place. If one of the three ways is a mere line, one can always choose it as the common one. But what if there is at least one place on each of the ways?

::live comb-nets/rounds show=way

Now the two rounds share all the places on the common way. The tiles on it move in both. But there they move in the same direction and by the same distance, and so they hardly notice the wrong order either. This time four tiles are left over, and they form [two exchanges][^two].

[^two]: ![two]
  Left, right, left back, right back, with three places on the common way. The two last tiles before $y$ on the outer ways have changed places, and so have the two first ones on the common way.

:::atom comb.nets.theta | Three ways between two places
Let two places $x$ and $y$ be joined by three ways that meet nowhere else, with $a \le b \le c$ places on them, not counting $x$ and $y$. Let $b \ge 1$, and let the hole be on $x$.

- The group of the walks is primitive.
- If $(a, b, c)$ is not $(1, 2, 2)$, it contains all even permutations of the other places.
:::

Two exchanges are even, but they are not a cycle of three. How does one get from the one to the other? By a second trick, as simple as the first. Do the four rounds somewhere else as well, and multiply.

Somewhere else means: first go round on the right $j$ times, then do the four rounds, then go back $j$ times on the right. This is again a pair of exchanges, but [with other places][^shift]. The tile that is exchanged on the left way is not touched by the right rounds, so this place is the same for all $j$. Call it $z$. So the first pair of exchanges is $(z\;e)$ and $(f\;g)$, and the second one is $(z\;e^\prime)$ and $(f^\prime\;g^\prime)$.

[^shift]: ![shift]
  The right ring as a clock. Turning by $j$ carries the places $e, f, g$ on it to $e^\prime, f^\prime, g^\prime$. The place $z$ stands beside it and does not move.

:::pause
Suppose that $e, f, g, e^\prime, f^\prime, g^\prime$ are six different places. What is the product of both pairs? And what is its square?
+++
Nothing but $z$ occurs twice. So the exchanges $(f\;g)$ and $(f^\prime\;g^\prime)$ do not disturb anything, and $(z\;e)(z\;e^\prime)$ is a cycle of the three places $z, e, e^\prime$. The product consists of a cycle of three and two exchanges.

Do it twice. The exchanges are undone, and the cycle of three has gone two steps, which is one step in the other direction. So the square is a cycle of three.
:::

On the net with $1$, $3$ and $3$ places, with three on the common way, $j = 2$ works. *Right, right, then all four, then right back, right back, then all four, and all this once more.* These are twenty-four rounds, and three tiles have moved.

It works whenever there is room for a suitable $j$. There is, for example, if the two ways on the right ring have seven places or more together. For a few small nets there is no room, and one has to look for a product by hand. This [succeeds in every case but one](/atom/comb.nets.theta.proof). The exception has $1$, $2$ and $2$ places on its ways.

::drills shifted

## The net grows

Now to an arbitrary net. We know three things that can stand in the way. If the net is a mere ring, the tiles can only follow one another. If there is a *gate*, a place without which the net falls apart, no tile gets through it. And if two colours are enough, an odd permutation is impossible. Let the net be no ring, and let it have no gate. Is a sign then the only obstacle?

Such a net can be [built up from a ring][^ears] by adding one *ear* after another: a way that begins at one place of the net, ends at another one, and meets it nowhere in between.

[^ears]: ![ears]
  A ring, with a first ear (green) and a second one (dashed). With the first ear there are two ends and three ways. [The theorem on ears](/atom/comb.minors.ears)

After the first ear we have two ends and three ways. So we know what can be done there. Now add an ear to a net $H$ on which all even orders can be reached, and put the hole on one end $u$ of the ear. The new places carry new tiles. We have to stir them into the rest.

One round is enough for this. The hole goes along the ear to its other end $u^\prime$, and home through $H$. All tiles of the ear move in this round, and some of $H$. After a few such rounds each place of the ear has been at $u^\prime$, which lies in $H$. So any place can be carried to any other.

:::pause
Suppose that $H$ has at least three places besides $u$, and that every even permutation of them can be reached. Show that a faithful division for the larger net in which $u^\prime$ is not alone has only one group.
+++
If there is a place of the ear in the group of $u^\prime$, then every walk inside $H$ leaves this place alone, and so it carries the group to itself. Some walk inside $H$ moves $u^\prime$. So in any case the group contains two places of $H$.

The even permutations of three or more places are primitive. So there is no faithful division of the places of $H$ but the two, and all of them are in the group.

The way through $H$ can be chosen so that after $u^\prime$ it visits another place $w$ of $H$ before it comes to $u$. Then the long round carries $w$ to $u^\prime$. Both are in the group, so the round carries the group to itself. It moves all places of the ear, one after the other, and so they are in the group as well.
:::

If $u^\prime$ is alone in its group, then every place is, since each can be carried to $u^\prime$. So the group of the walks on the larger net is primitive again, and it still contains a cycle of three. By Jordan's theorem all even orders can be reached there too. Then comes the next ear, and so on, until the net is complete.

One danger remains: that the first ear makes just the exceptional net. But if this is not already the whole net, one can [begin with other ways](/atom/comb.nets.wilson.proof), and avoid it.

:::atom comb.nets.wilson | What can be reached by sliding (R. M. Wilson, 1974)
Let a net be neither a ring nor the net with $1$, $2$ and $2$ places on three ways, and let it have no gate. Let the hole be at the same place at the beginning and at the end.

- If two colours are not enough for the places, every order of the tiles can be reached.
- If two colours are enough, exactly the even permutations of the tiles can be reached.
:::

:::note
*No gate.* A connected graph with at least three vertices that no single vertex separates is called *2-connected*. The frame with sixteen places and fifteen tiles is one of these nets, and two colours are enough for it. So there exactly one half of all orders can be reached.
:::

::drills which-nets

:::recall guess
Was this among your ideas?
:::

:::write whole-proof proof | Three points, from memory
Let $\sigma$ and $\tau$ be permutations of a finite set such that exactly one point $y$ is moved by both. Prove that $\tau^{-1}\sigma^{-1}\tau\sigma$ is a cycle of length $3$. (The factor on the right is done first.)
+++ hint
If $\sigma$ moves $s$, then it moves $\sigma(s)$ too. Why?
+++ hint
Which points $s$ moved by $\sigma$ are fixed by $\tau$, together with $\sigma(s)$?
+++
If $\sigma$ moves $s$, it moves $\sigma(s)$ and $\sigma^{-1}(s)$ as well, because otherwise two points would have the same image. The same holds for $\tau$. Let $\kappa = \tau^{-1}\sigma^{-1}\tau\sigma$.

A point that neither of them moves is fixed by $\kappa$. Let $s \ne y$ be moved by $\sigma$. Then $\tau$ fixes $s$. If $\sigma(s) \ne y$, then $\tau$ fixes $\sigma(s)$ too, and $\kappa(s) = \tau^{-1}\sigma^{-1}\sigma(s) = \tau^{-1}(s) = s$. Let $t \ne y$ be moved by $\tau$. Then $\sigma$ fixes $t$. If $\tau(t) \ne y$, then $\sigma$ fixes $\tau(t)$, and $\kappa(t) = \tau^{-1}\tau(t) = t$.

There remain $y$, $l = \sigma^{-1}(y)$ and $r = \tau^{-1}(y)$. They are different, because $l$ is moved by $\sigma$ only and $r$ by $\tau$ only. The point $\sigma(y)$ is moved by $\sigma$ and is not $y$, so $\tau$ fixes it. Hence $\kappa(y) = \tau^{-1}\sigma^{-1}\sigma(y) = \tau^{-1}(y) = r$. Next, $\sigma$ fixes $r$, and $\tau$ sends it to $y$, so $\kappa(r) = \tau^{-1}\sigma^{-1}(y) = \tau^{-1}(l) = l$. At last $\kappa(l) = \tau^{-1}\sigma^{-1}\tau(y)$. The point $\tau(y)$ is moved by $\tau$ and is not $y$, so $\sigma^{-1}$ fixes it, and $\kappa(l) = y$. So $\kappa = (y\;r\;l)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To make a small change out of large ones, take two that hardly meet, and undo them in the wrong order.
- If you can do something in one place, move the place there, do it, and move back.
- If a product consists of parts that do not disturb each other, a power of it can delete some of them.
- To show that a group is as large as it can be, show that nothing stays together, and find one short cycle.
- A thing that is built step by step can be studied step by step: what does one more ear do?
:::

## Problems

:::write bow proof | Two rings at a corner
Two rings have only one place in common, and the hole stands on it. What does *left, right, left back, right back* do there? Why does the argument with the cycle of three not apply?
+++ hint
Which tiles does each round move?
+++
Nothing. The left round moves only tiles on the left, and the right one only tiles on the right. The hole stands on the common place, so there is no tile. So no tile is moved by both, and the two rounds can be done in any order.

For the cycle of three there had to be a *tile* that takes part in both rounds. Here the common place is a gate.
:::

:::write four-by-four proof | A recipe for the frame
In the frame with four rows of four places the hole is at the lower right. Describe a walk of the hole after which exactly three tiles have gone round, and prove that it does what you say. You may choose which three tiles.
+++ hint
Look for two rings that both pass through the place of the hole and have only one line in common.
+++ hint
The hole stands in a corner. From there only two lines lead away. So go a step first.
+++
Number the rows and columns from $1$ to $4$. The hole is at row $4$, column $4$. Let it go one step to the left, to $x$ in row $4$, column $3$. Above $x$ lies $y$, in row $3$, column $3$. The small square to the left of the line $xy$ and the one to the right of it have only this line in common.

Let the first round go up from $x$ to $y$ and home round the left square, and the second one up to $y$ and home round the right square. Each moves the three tiles on its square. The place $y$ is the only one that occurs in both. So *first, second, first back, second back* gives a cycle of three tiles: those on $y$ and on the places from which the rounds would bring a tile to $y$, which are in row $3$, columns $2$ and $4$. 

The step at the beginning has moved the tile from $x$ to the corner. This tile takes part in the second round. But it is neither on $y$ nor on the place just before $y$, so after the four rounds it is on the corner again. Now the hole goes back to the corner, and this tile comes home to $x$. So exactly three tiles have gone round.
:::
