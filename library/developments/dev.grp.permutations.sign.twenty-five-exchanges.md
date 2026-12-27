---
id: dev.grp.permutations.sign.twenty-five-exchanges
title: What is the sign of a permutation?
status: draft
commission: the reading "what-sign" of the inquiry "cycles" in docs/proposals/levels (issue 1572)
checks: dev.grp.permutations.sign.twenty-five-exchanges/checks/
mathematics: dev.grp.permutations.sign.twenty-five-exchanges/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Eight books stand in a row. You take two of them and exchange their places. You do this again and again, each time with any two books you like. After exactly $25$ exchanges, can all books stand where they stood at the beginning?

Most people soon say no. After all, an exchange is undone only by doing it once more. So the exchanges must fall into pairs, and $25$ is odd.

The answer is right, but the reason is wrong. With three books, do these four exchanges: first the places $1$ and $3$, then $1$ and $2$, then $2$ and $3$, then $1$ and $2$. [Everything is back][^four]. But "$1$ and $3$" was done only once, and so was "$2$ and $3$".

[^four]: ![four]
  Four exchanges, from top to bottom, and each book is back. The first and the third were never repeated.

So nothing has to be undone by its own repetition. Why then should $25$ be impossible?

:::write guess line
What could one watch, during all these exchanges, that would show that an odd number of them never leads back? Guess in one line.
:::

## Everything is made of exchanges

An *exchange* of two points $a$ and $b$ is the cycle $(a\,b)$. Its usual name is *transposition*. Each rearrangement of the books is a permutation, and it can be made by exchanges. [Take its cycles][^recall] one by one:

$$(1\,2\,3) = (1\,3)(1\,2) .$$

:::aloud
$(1\,2\,3) = (1\,3)(1\,2)$ | one, two, three is one, three, times one, two
:::

[^recall]: Every permutation of finitely many points is a [product of disjoint cycles](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles), in one way only up to the order of the cycles. In a product the factor on the right acts first. When we count cycles, a point that stays where it is counts as a cycle of length $1$.

Follow the points. $1$ goes to $2$, and the other factor leaves $2$ alone. $2$ goes to $1$ and then to $3$. And $3$ waits until the last step, which sends it to $1$. A longer cycle goes in the same way: in the first product below the points $a_2, \dots, a_{k-1}$ come to $a_1$ one after the other and go on, and $a_k$ comes last and stays, and in the second product $a_k$ is handed down, step by step, to $a_1$.

:::atom grp.permutations.cycle-as-transpositions | A cycle as a product of exchanges
For different points $a_1, \dots, a_k$ with $k \ge 2$,

$$\begin{aligned} (a_1\,&a_2\,\cdots\,a_k) \\ &= (a_1\,a_k)\cdots(a_1\,a_3)(a_1\,a_2) \\ &= (a_1\,a_2)(a_2\,a_3)\cdots(a_{k-1}\,a_k) . \end{aligned}$$

These are $k - 1$ exchanges. So a permutation of $n$ points with $c$ cycles, fixed points counted, is a product of $n - c$ exchanges.
:::

The last sentence only adds up: each cycle costs one exchange less than it has points. The identity costs nothing. It is the product of no exchanges at all.

Is $n - c$ then *the* number of exchanges of a permutation? No: $(1\,3) = (1\,2)(2\,3)(1\,2)$. One exchange, or three. [The number is not determined](/atom/grp.permutations.false-number-of-transpositions-is-determined). We hope that at least this is determined: whether it is *even* or *odd*.

::drills exchanges

## Something about exchanges must be used

For some other steps the hope is false. Let the only allowed step be $(1\,2\,3)$, which moves three books round. Do it three times, and everything is back. Three is odd. So the proof has to use something that is true of exchanges and not of every step.

What does one exchange do to the books? Let $\sigma$ send each place to the number of the book that stands there. Now exchange the books in the places $a$ and $b$. Then $a$ goes to where $b$ went before, and $b$ to where $a$ went. All other places go where they went. This is the permutation $\sigma\,(a\,b)$, where $(a\,b)$ acts first. So each new exchange is written on the right.

Draw an arrow from each point to its image. Then each cycle is a circle of arrows, and a point that stays is a circle by itself. The exchange changes only two arrows: [they exchange their ends][^cut].

[^cut]: ![cut]
  Dark: the points $a$ and $b$ and the two arrows that change. Read from left to right, one circle is cut into two. Read from right to left, two circles are joined.

*If $a$ and $b$ lie on one circle:* start at $a$. The arrow now leads to the point after $b$, and from there one goes on as before, round to $a$. The circle closes without having met $b$. And $b$ lies on a second circle, with the points that came after $a$. One circle has become two.

*If $a$ and $b$ lie on different circles:* start at $a$. The arrow leads to the point after $b$, one goes round the circle of $b$ until one comes to $b$, and from there to the point after $a$, and round to $a$. Two circles have become one.

:::atom grp.permutations.transposition-merges-or-splits | An exchange cuts or joins
Let $\sigma$ be a permutation of finitely many points, and $a \ne b$. If $a$ and $b$ lie on the same cycle of $\sigma$, then $\sigma\,(a\,b)$ has one cycle more than $\sigma$. If they lie on different cycles, it has one cycle fewer. Fixed points are counted as cycles.
:::

So here is something to watch. **Each exchange changes the number of cycles by exactly one.**

::drills circles

::live grp-permutations/exchanges

## Even stays even

At the beginning every book is in its place. The permutation is the identity, with $n$ cycles. Then come $m$ exchanges, and each of them changes the number of cycles by one, up or down. An odd number changes into an even one, and an even one into an odd one. So the number $c$ of cycles at the end and the number $n$ at the beginning are both even or both odd if $m$ is even, and one is even and one odd if $m$ is odd. In short:

$$m \;\text{ is even exactly when }\; n - c \;\text{ is even.}$$

And $n - c$ does not know how the permutation was made. For the eight books, after $25$ exchanges the number of cycles is odd. But in the first order there are $8$ cycles. So the answer is no.

:::atom grp.permutations.sign | Even and odd
If a permutation of finitely many points is written as a product of exchanges in two ways, then the numbers of factors are both even or both odd. In particular a product of an odd number of exchanges is never the identity.
:::

:::atom grp.permutations.even-and-odd | The sign
A permutation is called *even* if it is a product of an even number of exchanges, and *odd* if it is a product of an odd number. Its *sign* $\operatorname{sgn}(\sigma)$ is $1$ if $\sigma$ is even and $-1$ if it is odd.
:::

We have just seen how to find it. If $\sigma$ is a permutation of $n$ points with $c$ cycles, then

$$\operatorname{sgn}(\sigma) = (-1)^{n - c} .$$

:::aloud
$\operatorname{sgn}(\sigma)$ | the sign of sigma
$(-1)^{n-c}$ | minus one, to the n minus c
:::

A single cycle of length $k$ is a product of $k - 1$ exchanges. So here the words are against us: a cycle of *even* length is an *odd* permutation. And the sign does not depend on how the points are numbered, for the number of cycles does not.

The proof has given more than we asked for. Beginning with $n$ cycles, one needs at least $n - c$ exchanges to come down to $c$, since each step takes away at most one. And we know how to do it with $n - c$.

:::atom grp.permutations.minimal-transposition-length | The least number of exchanges
A permutation of $n$ points with $c$ cycles, fixed points counted, is a product of $n - c$ exchanges and not of fewer.
:::

Write a product of $m$ exchanges and a product of $m^\prime$ exchanges one after the other. Then there are $m + m^\prime$. So the sign respects products:

$$\operatorname{sgn}(\sigma\tau) = \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau) .$$

It is a [homomorphism][^hom] from the group $S_n$ of all permutations of $n$ points to the group $\lbrace 1, -1 \rbrace$.

[^hom]: A map between groups that respects products. The elements that it sends to the identity form its *kernel*, and [a kernel is always a normal subgroup](/read/dev.grp.homs.kernel.which-subgroups).

::drills signs

:::recall guess
Was it something like this that you wanted to watch? There is more than one good answer. We come to a second one now.
:::

## Another thing to watch

Somebody gives you a row such as $3\;1\;4\;2$ and asks for the sign. The row says that $\sigma$ sends $1$ to $3$, $2$ to $1$, $3$ to $4$ and $4$ to $2$. One could find the cycles. But one can also look at the row itself, and ask which [pairs stand in the wrong order][^crossings]: a larger number before a smaller one. Here they are $3, 1$ and $3, 2$ and $4, 2$. Such a pair is called an [inversion](/atom/grp.permutations.inversions).

[^crossings]: ![crossings]
  Join each place above to its number below. Two lines cross exactly when their numbers stand in the wrong order. Three crossings.

If one exchanges two *neighbours* in the row, only their own pair is changed. If it was in the wrong order, it is now in the right one, or the other way round. So the number of inversions changes by exactly one.

:::pause
And if one exchanges two numbers that are not neighbours? Show that this can be done by an *odd* number of exchanges of neighbours.
+++
Let the two numbers stand $d$ places apart. Move the left one to the right, step by step, until it has passed the other: this takes $d$ exchanges of neighbours. The other one now stands one place to the left of where it was. It needs $d - 1$ more steps to come to the place of the first. Together these are $2d - 1$, an odd number. The numbers in between have been passed twice, and are where they were.
:::

An odd number of changes by one, up or down, add up to an odd number. So *every* exchange changes the number of inversions by an odd number. The row $1\;2\;\dots\;n$, with which we began, has none. After $m$ exchanges the number of inversions is even exactly when $m$ is even. This is the same theorem again, and it gives a second formula.

:::atom grp.permutations.sign-formulas | Two ways to find the sign
For a permutation $\sigma$ of $\lbrace 1, \dots, n \rbrace$ with $c$ cycles, fixed points counted, and $i$ inversions,

$$\operatorname{sgn}(\sigma) = (-1)^{n - c} = (-1)^i .$$
:::

Was this another proof? The number that we watched was another one. The idea was the same: *find a number that depends only on the arrangement, not on how it was made, and that every allowed step changes by an odd amount.* Then whether this number is even or odd tells whether there were evenly many steps.

There is a third way, which watches a sign and not a number. [Let the permutations move the variables][^difference] in the product of all differences $x_j - x_i$ with $i < j$. The result is always this product or its negative, and one can show that every exchange turns it into its negative.

::proofs three-proofs

[^difference]: For three variables it is $(x_2 - x_1)(x_3 - x_1)(x_3 - x_2)$. Exchange $x_1$ and $x_2$: the first factor changes its sign, and the other two change places. Here is [the general case](/atom/grp.permutations.sign.proof-act-on-the-difference-product), and here is [how the proofs compare](/atom/grp.permutations.sign.proof-act-on-the-difference-product.comparison).

::drills counters

::live grp-permutations/exchanges show=crossings

## Fifteen tiles

In a frame of four by four cells lie $15$ tiles, and one cell is empty. A move shifts a neighbouring tile into the empty cell. All tiles lie in order, and the empty cell is at the lower right, except that [the tiles $14$ and $15$ have changed places][^board]. Can you put this right?

[^board]: ![board]
  The tiles $14$ and $15$ have changed places. The colours are for the question below.

Regard the empty cell as a sixteenth thing. Then each move is an exchange: of a tile with the empty cell. So we have to know whether the number of moves is even or odd. For this one must watch something else, the *place* of the empty cell.

:::pause no
Colour the cells like a chessboard. The empty cell shall be at the lower right at the end, as at the beginning. Can the number of moves have been odd?
+++
No. Each move takes the empty cell to a neighbouring cell, which has the other colour. At the end it is on the colour where it began. So the number of moves was even.

So the moves together are an even permutation of the sixteen things. But to exchange $14$ and $15$ and nothing else is a single exchange, which is odd. It cannot be done.
:::

The sign can only forbid. It does not say that whatever it allows can be done. For this puzzle [everything that it allows can be done](/atom/comb.games.fifteen): every even rearrangement of the tiles, with the empty cell in its old place, can be reached. But this is another theorem, and it needs another proof.

::live grp-permutations/fifteen

::drills fifteen

## One half of all

Which permutations have the sign $1$? They are the kernel of $\operatorname{sgn}$, so they form a normal subgroup of $S_n$. It is called the *alternating group* $A_n$.

:::pause
Let $n \ge 2$. Show that there are as many even permutations as odd ones. *Hint:* multiply by $(1\,2)$.
+++
If $\sigma$ is even, $(1\,2)\sigma$ is odd, and if $\sigma$ is odd, $(1\,2)\sigma$ is even. Doing it twice brings $\sigma$ back. So this puts the even and the odd permutations into pairs.
:::

:::atom grp.permutations.alternating-group | The alternating group
For $n \ge 2$ the even permutations form a normal subgroup $A_n$ of $S_n$ with $n!/2$ elements. The odd ones form the only other coset of $A_n$: they are the products $(1\,2)\sigma$ with $\sigma$ in $A_n$.
:::

For $n \le 1$ there is nothing to exchange, and all permutations are even.

The sign keeps only one bit of a permutation, one of two values, and forgets all the rest. It is remarkable [how often this bit is what one needs][^volume].

[^volume]: A volume that is counted with a sign becomes its negative when two edges of the box are exchanged. That this never leads to a contradiction, whichever way one exchanges, is the theorem of this page. The signs in the [formula for the determinant](/read/dev.lin.det.unique.twenty-seven-terms) are the signs of permutations.

## Is there another sign?

Perhaps somebody will invent a finer rule. It could give some exchanges the value $-1$ and others $1$, and still respect products. Let $f$ be any homomorphism from $S_n$ to $\lbrace 1, -1 \rbrace$.

Any two exchanges [differ only by the names of their points][^conjugate]: if $\tau$ and $\rho$ are exchanges, there is a $\sigma$ with $\rho = \sigma\tau\sigma^{-1}$. So

$$f(\rho) = f(\sigma)f(\tau)f(\sigma)^{-1} = f(\tau) ,$$

because numbers may be multiplied in any order. So $f$ has the same value for all exchanges. If it is $1$, then $f$ is $1$ everywhere, since every permutation is a product of exchanges. If it is $-1$, then $f$ is the sign.

In this we used of the numbers $1$ and $-1$ only that they commute, and that $f(\tau)^2 = f(\tau^2) = f(e) = 1$.

[^conjugate]: Two permutations of the same points are [conjugate exactly when they have equally many cycles of each length](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names). Here one can write down $\sigma$ at once: it sends the two points of $\tau$ to those of $\rho$.

:::atom grp.permutations.sign-is-unique | There is only one sign
Let $n \ge 2$. The only homomorphism from $S_n$ onto $\lbrace 1, -1 \rbrace$ is the sign. More generally, let $f$ be a homomorphism from $S_n$ to a commutative group $A$. Then all exchanges have the same value $a$, with $a^2 = 1$, and $f(\sigma)$ is $a$ for odd $\sigma$ and the identity $1$ of $A$ for even $\sigma$.
:::

So whoever wants to give each permutation a number other than $0$, and to respect products, finds the sign, or gives the number $1$ to all. We did not choose the sign. It was there.

::drills half

:::write whole-proof proof | No way back, from memory
Prove that a product of an odd number of exchanges of finitely many points is never the identity. You may choose what to watch.
+++ hint
How many cycles has $\sigma\,(a\,b)$, compared with $\sigma$? Or: how many pairs stand in the wrong order?
+++
Let there be $n$ points, and count the cycles of a permutation, fixed points included. The permutation $\sigma\,(a\,b)$ sends $a$ to $\sigma(b)$ and $b$ to $\sigma(a)$, and every other point where $\sigma$ sends it. So cycles that contain neither $a$ nor $b$ do not change.

If $a$ and $b$ lie on one cycle of $\sigma$, write it as $(a\,x_1 \dots x_r\,b\,y_1 \dots y_s)$, with $r, s \ge 0$. In $\sigma\,(a\,b)$ it becomes $(a\,y_1 \dots y_s)$ and $(b\,x_1 \dots x_r)$. If they lie on two cycles $(a\,x_1 \dots x_r)$ and $(b\,y_1 \dots y_s)$, these become $(a\,y_1 \dots y_s\,b\,x_1 \dots x_r)$. So the number of cycles changes by exactly one.

Now let $\tau_1\tau_2 \cdots \tau_m$ be a product of exchanges. Begin with the identity, which has $n$ cycles, and multiply on the right by $\tau_1$, then by $\tau_2$, and so on. Each time the number of cycles changes from even to odd or from odd to even. If $m$ is odd, the last number is not even when $n$ is even, and not odd when $n$ is odd. So it is not $n$, and the product is not the identity.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When something seems impossible, look for a quantity that depends only on the position reached, and that every allowed step changes in a predictable way.
- A right answer can have a wrong reason. Test the reason on a small case, even if you believe the answer.
- When a number is not determined, ask what about it is determined. Here it is whether the number is even or odd.
- Ask where the proof uses the kind of step. If it seems to use nothing, try it with other steps, for which the claim is false.
- What is forbidden by a sign is impossible. What is not forbidden still has to be done.
:::

## Problems

:::write neighbours proof | Only neighbours
Now you may only exchange two books that stand side by side. Show that the least number of such exchanges that brings a row into the order $1, 2, \dots, n$ is its number of inversions. Which row needs the most?
+++ hint
If a row is not in order, there are two neighbours in the wrong order. Why?
+++
Each exchange of neighbours changes the number of inversions by one, and at the end there are none. So at least as many exchanges are needed as there are inversions.

As many are enough. If no two neighbours stood in the wrong order, each number would be smaller than the next, and the row would be in order. So as long as the row is not in order, two neighbours stand in the wrong order. Exchange them, and there is one inversion less. So after as many exchanges as there were inversions, the row is in order.

There are $\tfrac{n(n-1)}2$ pairs, and all of them are in the wrong order only in the row $n, \dots, 2, 1$. So this row needs the most.
:::

:::write shuffle-sign proof | The sign of a perfect shuffle
A deck of $2k$ cards is cut into halves, and the halves are interleaved so that the top card stays on top. The cards from the upper half come to the places $0, 2, 4, \dots$ and those from the lower half to $1, 3, 5, \dots$, in their old order. Is this permutation of the places even or odd? You need not know its cycles. Then compare: with $54$ cards the shuffle has one cycle of length $52$ and two fixed points.
+++ hint
Count the pairs of cards that change their order. Two cards from the same half do not.
+++
Number the cards of each half from $0$ to $k - 1$. Card $i$ of the upper half comes to the place $2i$, and card $j$ of the lower half to $2j + 1$. They have changed their order if $2i > 2j + 1$, that is, if $i > j$. There are $\tfrac{k(k-1)}2$ such pairs. So the shuffle is even exactly when $\tfrac{k(k-1)}2$ is even, that is, when $k$ or $k - 1$ is divisible by $4$.

With $54$ cards $k = 27$, and $27 \cdot 13 = 351$ is odd. And a cycle of length $52$ is odd too. With $52$ cards $k = 26$, and $13 \cdot 25 = 325$, so this shuffle is odd as well.
:::

:::write tetrahedron proof | Turns and mirrors
Every permutation of the four corners of a regular tetrahedron comes from exactly one symmetry of it. Some symmetries can be made with a wooden tetrahedron in your hands: the *turns*. The others, such as reflections in a plane, turn a right hand into a left hand. Doing two of these others one after the other gives a turn, and doing a turn and one of the others gives one of the others. How many of the $24$ symmetries are turns? And which permutations of the corners belong to them? Do not go through the list.
+++ hint
Give each symmetry the value $1$ if it is a turn and $-1$ if not. What do you know about this map?
+++ hint
Which symmetry exchanges the corners $A$ and $B$, and leaves $C$ and $D$ in their places?
+++
Give a turn the value $1$ and the other symmetries the value $-1$. By what was said, this respects products. (Two turns are a turn.) So it is a homomorphism from $S_4$ to $\lbrace 1, -1 \rbrace$.

To exchange $A$ and $B$ and keep $C$ and $D$, reflect in the plane through $C$, $D$ and the middle of $AB$. This is not a turn, so the value $-1$ occurs. Now there is only one homomorphism from $S_4$ onto $\lbrace 1, -1 \rbrace$, the sign. So the turns are exactly the symmetries that permute the corners evenly, and there are $24/2 = 12$ of them.
:::
