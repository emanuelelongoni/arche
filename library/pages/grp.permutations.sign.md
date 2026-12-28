---
id: grp.permutations.sign
status: draft
reading:
  - id: dev.grp.permutations.sign.twenty-five-exchanges
    says: Why a row of books cannot come back to its order after an odd number of exchanges, and what follows for the puzzle with fifteen tiles.
  - id: dev.lin.det.sign.two-squares
    says: Why an area should have a sign, and what this has to do with exchanges.
says: |-
  Let $\sigma$ be a permutation of $n$ things. It can be written as a product of exchanges of two things. For $n \ge 2$ there are many ways to do so, since one can always add the same exchange twice. But the number of exchanges is either even in all these ways or odd in all of them. Put $\operatorname{sgn}(\sigma) = 1$ in the first case and $\operatorname{sgn}(\sigma) = -1$ in the second. Then

  $$\operatorname{sgn}(\sigma\tau) = \operatorname{sgn}(\sigma) \cdot \operatorname{sgn}(\tau)$$

  for all permutations $\sigma$ and $\tau$ of these things.
needs: 'Permutations are multiplied like maps: in $\sigma\tau$ the factor $\tau$ acts first. Every permutation is a product of exchanges, where the empty product is the permutation $e$ that moves nothing. The permutations with sign $1$ are called *even*, the others *odd*.'
techniques:
  - atom: tech.find-an-invariant-of-the-moves
    name: Find what no move changes
    says: 'If each move is an even permutation, no sequence of moves leads to an odd one.'
  - atom: tech.track-a-parity-invariant
    name: Watch only whether a number is even
    says: 'The number of crossings changes in ways that are hard to follow. Whether it is even or odd changes in a simple way.'
neighbours:
  same:
    items:
      - atom: grp.permutations.sign-formulas
        name: Three ways to compute the sign
        says: 'From the pairs in the wrong order, from the lengths of the cycles, and from the number of cycles.'
      - atom: grp.permutations.sign-is-unique
        name: There is no other sign
        says: 'For $n \ge 2$ the sign is the only homomorphism from the permutations of $n$ things onto $\lbrace 1, -1 \rbrace$.'
  stronger:
    items:
      - atom: grp.permutations.minimal-transposition-length
        name: The smallest number of exchanges
        says: 'It is $n$ minus the number of cycles. So one knows not only whether the number is even, but how small it can be.'
      - atom: grp.permutations.finitary-sign
        name: Permutations of an infinite set that move only finitely many things
        says: 'They have a sign too: look only at a finite set that contains everything that is moved.'
  weaker:
    items:
      - atom: grp.permutations.sign-of-a-cycle
        name: The sign of a single cycle
        says: 'A cycle of length $l$ is a product of $l - 1$ exchanges. So a cycle of *even* length is an *odd* permutation.'
  elsewhere:
    items:
      - atom: lin.exterior.determinant
        name: The determinant
        how: the same sign
        says: 'If two columns are exchanged, the determinant changes its sign. For a matrix that only permutes the basis vectors it is the sign of the permutation.'
      - atom: comb.games.fifteen
        name: The puzzle with fifteen tiles
        how: a use
        says: 'Half of the arrangements cannot be reached, because each move does two things. It exchanges a tile with the empty place, which changes the sign, and it carries the empty place to a cell of the other colour, if the cells are coloured like a chessboard. So when the empty place is back in its cell, the number of moves was even, and so is the permutation of the tiles.'
  confused:
    items:
      - atom: grp.permutations.false-number-of-transpositions-is-determined
        name: The number of exchanges is determined
        says: 'False for $n \ge 2$: the number can vary. But it is always even or always odd.'
      - atom: grp.permutations.false-sign-is-parity-of-cycle-count
        name: The sign is $(-1)^c$, where $c$ is the number of cycles
        says: 'False in general. It is $(-1)^{n - c}$. For even $n$ the two agree, for odd $n$ they are opposite.'
      - atom: grp.permutations.false-parity-for-any-generating-set
        name: The same for other building blocks in place of exchanges
        says: 'False in general. A cycle of three things is also the square of another one, so it is a product of one such cycle and of two.'
  next:
    items:
      - atom: grp.permutations.alternating-group
        name: The even permutations
        says: 'They form a normal subgroup. For $n \ge 2$ it contains half of all permutations.'
---

## Strings that cross

:::note
![strings]
*Twice the same ends.* In both pictures the points above are joined to the same points below. On the left there are three crossings, on the right seven.
:::

Draw five points in a row, and five more in a row below. Join each point above to one below by a string, so that each point below gets one string. All strings run downwards. They may bend, but two strings meet only finitely often. Where they meet they really cross, and never three meet in one point.

Two people join the points as in the picture on the left, but each draws the strings differently. Then they count the crossings.

:::write counts short | Two counts
One of them counts three crossings. Which of the numbers $1$, $4$, $5$ and $7$ can the other one get?
+++ hint
Look at two strings only. How often can they cross, if you know which one ends further to the left?
+++
$5$ and $7$. Two strings that begin in one order and end in the other cross an odd number of times. Two strings that end in the order in which they began cross an even number of times, perhaps never. Which pairs are of the first kind depends only on the ends. So whether the number of all crossings is even or odd depends only on the ends.

In the picture three pairs are of the first kind. So there are at least three crossings, and $1$ is impossible. The number is always odd, so $4$ is impossible. And $5$ and $7$ are easy to get: let two neighbouring strings cross twice more, and once more twice.
:::

The same is true for any other ends. The strings show a permutation: the point $i$ above is joined to the point $\sigma(i)$ below. What we have found is that $\sigma$ alone decides whether the number of crossings is even or odd.

:::note
![stacked]
*One picture above another.* First $\tau$, then $\sigma$. The crossings of the whole are those of the two parts together.
:::

Now put a picture of $\sigma$ below a picture of $\tau$. Together they are a picture of $\sigma\tau$. Nothing has to be counted again, since the numbers of crossings add up. So *even* and *odd* behave as they do for sums of numbers, and this is the rule $\operatorname{sgn}(\sigma\tau) = \operatorname{sgn}(\sigma)\operatorname{sgn}(\tau)$.

The same sign can be read from a permutation in many forms.

| How $\sigma$ is given | What one looks at |
| --- | --- |
| by strings | is the number of crossings even or odd? |
| as a row $\sigma(1), \sigma(2), \dots, \sigma(n)$ | how many pairs stand in the wrong order? |
| as a product of exchanges | how many factors are there? |
| by its cycles | how large is $n$ minus the number of cycles? |
| by the matrix that sends $e_i$ to $e_{\sigma(i)}$ | is its determinant, a whole number, $1$ or $-1$? |

## How to find the sign

:::note
![sevenseats]
*Seven things, three cycles.* $7 - 3 = 4$ is even, so this permutation is even.
:::

A quick way is by cycles. A cycle of length $l$ is a product of $l - 1$ exchanges: to move four things round, three exchanges are enough. So a cycle of length $l$ has the sign $(-1)^{l-1}$. Add the numbers $l - 1$ over all cycles, and count each thing that stays where it is as a cycle of length one. The sum is $n$ minus the number of cycles.

Be careful with the words. A cycle of length $4$ is an *odd* permutation, and a cycle of length $5$ is an *even* one.

If a row of numbers is given, one can also count the pairs that stand in the wrong order. In the row $3, 1, 5, 2, 4$ these are $3$ and $1$, $3$ and $2$, $5$ and $2$, $5$ and $4$. There are four, so the permutation is even.

::drills count

## What it forbids

This is the main use. Suppose that each move of a game is an even permutation. Then whatever one does, only even permutations arise. An odd one cannot be reached, and nobody has to try.

:::write turn-three short | Three at a time
Six people sit in a row. In each move three of them, whichever you like, change places in a circle: the first goes to the seat of the second, the second to that of the third, and the third to that of the first. Can one get to an arrangement in which just two people have exchanged their seats?
+++
No. Each move is a cycle of length three, a product of two exchanges. So it is even, and so is every product of such moves. A single exchange is odd.
:::

The argument works in one direction only. If a permutation is even, the sign does not say that it can be reached.

::drills impossible

## Three proofs

All three show the same: *if a permutation is a product of $m$ exchanges and also of $m'$ exchanges, then $m$ and $m'$ are both even or both odd.* From this the rule for products follows at once. If $\sigma$ is a product of $m$ exchanges and $\tau$ one of $k$, then $\sigma\tau$ is a product of $m + k$.

### Count the pairs that change their order

This is the proof with strings, but without a picture. Say that $\sigma$ *reverses* the pair $\lbrace i, j \rbrace$ if $i < j$ and $\sigma(i) > \sigma(j)$. Let $r(\sigma)$ be the number of pairs that $\sigma$ reverses.

:::claim pairs | The numbers of reversed pairs
The numbers $r(\sigma\tau)$ and $r(\sigma) + r(\tau)$ are both even or both odd.
+++
Take a pair $\lbrace i, j \rbrace$. First $\tau$ sends it to the pair $\lbrace \tau(i), \tau(j) \rbrace$ and reverses it or not. Then $\sigma$ reverses this new pair or not. The product $\sigma\tau$ reverses $\lbrace i, j \rbrace$ if just one of the two happens. If both happen, the order is as it was.

If $\lbrace i, j \rbrace$ runs through all pairs, so does $\lbrace \tau(i), \tau(j) \rbrace$. So $r(\sigma) + r(\tau)$ counts how often a pair is reversed in the first or in the second step. The pairs that are reversed twice are counted here with $2$, and in $r(\sigma\tau)$ with $0$. So
$$r(\sigma\tau) = r(\sigma) + r(\tau) - 2d,$$
where $d$ is the number of pairs that are reversed twice.
:::

Which pairs does the exchange of $a$ and $b$ reverse, for $a < b$? The pair $\lbrace a, b \rbrace$ itself, and for each $c$ between them the two pairs $\lbrace a, c \rbrace$ and $\lbrace c, b \rbrace$. This is an odd number. So if $\sigma$ is a product of $m$ exchanges, $r(\sigma)$ is even or odd just as $m$ is. But $r(\sigma)$ does not know how $\sigma$ was written.

### Count the cycles

:::note
![cutjoin]
*Cut or joined.* On the left $a$ and $b$ lie in one cycle. After exchanging them first, there are two cycles. Exchanging them once more joins the two again.
:::

Let $c(\sigma)$ be the number of cycles of $\sigma$, where each thing that stays in its place is a cycle too. What happens to it if one exchanges two things $a$ and $b$ first, and then does $\sigma$?

:::claim one-more-or-less | One cycle more or one less
Let $t$ be the exchange of two different things $a$ and $b$. Then $c(\sigma t) = c(\sigma) + 1$ if $a$ and $b$ lie in the same cycle of $\sigma$, and $c(\sigma t) = c(\sigma) - 1$ if they do not.
+++
Only $a$ and $b$ are now sent elsewhere: $\sigma t$ sends $a$ to $\sigma(b)$ and $b$ to $\sigma(a)$. All other things go where $\sigma$ sends them.

Let $a$ and $b$ lie in one cycle of $\sigma$. Begin at $\sigma(b)$ and follow $\sigma t$. One goes along the old cycle until one comes to $a$, and from there back to $\sigma(b)$. The rest, from $\sigma(a)$ to $b$, closes in the same way. So one cycle has become two.

Let $a$ and $b$ lie in different cycles. Begin at $\sigma(b)$ and follow $\sigma t$. One goes along the cycle of $b$ until one comes to $b$, then to $\sigma(a)$, along the cycle of $a$ to $a$, and from there to $\sigma(b)$. So two cycles have become one.
:::

Begin with $e$, which has $n$ cycles, and multiply by $m$ exchanges one after the other. The number of cycles changes $m$ times by $1$, up or down. So $n - c(\sigma)$ is even or odd just as $m$ is. Again $c(\sigma)$ does not know how $\sigma$ was written.

### Let the permutations act on a product

Take the polynomial
$$\Delta = \prod_{i < j} (x_j - x_i)$$
in $n$ variables with whole numbers as coefficients, one factor for each pair. Let $\sigma$ replace each $x_i$ by $x_{\sigma(i)}$. The factors are only permuted among each other, but for each pair that $\sigma$ reverses the factor gets a minus sign. So $\Delta$ becomes $(-1)^{r(\sigma)} \Delta$. An exchange reverses an odd number of pairs, so it turns $\Delta$ into $-\Delta$. So a product of $m$ exchanges turns $\Delta$ into $(-1)^m \Delta$. This depends only on the product, and $\Delta$ and $-\Delta$ are different. So $(-1)^m$ depends only on the product too.

So this is the first proof once more. The polynomial does the counting: it keeps for each pair only a sign, and two signs $-1$ cancel by themselves.

|  | Pairs | Cycles | The product $\Delta$ |
| --- | --- | --- | --- |
| What does an exchange change? | an odd number of pairs | the number of cycles, by $1$ | the sign of $\Delta$ |
| Must the things stand in a row? | yes, one needs an order | no | yes, for the factors $x_j - x_i$ |
| What else does one learn? | how many exchanges of *neighbours* are needed: $r(\sigma)$ | how many exchanges are needed: $n - c(\sigma)$ | there is a polynomial that is multiplied by the sign |

The table shows something strange. The first proof uses an order of the things, and the result does not depend on it. The second proof explains why: cycles do not know any order.

The last line of the table says how many exchanges are needed. For neighbours look at the row $\sigma(1), \dots, \sigma(n)$. If two neighbours in it are exchanged, only this one pair changes its order, so $r$ changes by $1$. Hence at least $r(\sigma)$ such exchanges are needed. [They are also enough](/atom/grp.permutations.adjacent-length-is-inversions): as long as the row is not in order, some two neighbours stand in the wrong order, and exchanging them makes $r$ smaller by $1$. If any two things may be exchanged, the number of cycles changes by $1$ each time, and it has to grow from $c(\sigma)$ to $n$. So at least $n - c(\sigma)$ exchanges are needed, and [these are enough](/atom/grp.permutations.minimal-transposition-length), since a cycle of length $l$ is a product of $l - 1$.

::proofs sign-three

:::write from-memory proof | From memory
Choose the proof that you like best and write it down without looking back. Begin with what is counted, and say what one exchange does to it.
+++
*With cycles.* Let $c(\sigma)$ be the number of cycles, things that stay included. If two things $a$ and $b$ are exchanged before $\sigma$, the cycle that contains both is cut into two, or the two cycles that contain them are joined to one. So $c$ changes by exactly $1$. The permutation $e$ has $n$ cycles. After $m$ exchanges the number of cycles is $n$ changed $m$ times by $1$. So $m$ and $n - c(\sigma)$ are both even or both odd. The second number depends only on $\sigma$. So all numbers $m$ with which $\sigma$ can be written are even, or all are odd.
:::

::drills multiply

## Is there another sign?

Could one attach other numbers $1$ and $-1$ to the permutations, so that products go to products? One can give the number $1$ to all of them. For $n \ge 2$ the sign is the only other way.

For let $f$ be a homomorphism from the permutations of $n$ things to $\lbrace 1, -1 \rbrace$. If $t$ and $t'$ are two exchanges, then $t' = g t g^{-1}$ for some permutation $g$, one that sends the two things of $t$ to the two things of $t'$. So $f(t') = f(g) f(t) f(g)^{-1} = f(t)$. So all exchanges have the same value. If it is $1$, everything has the value $1$, since the exchanges generate all permutations. If it is $-1$, a product of $m$ exchanges has the value $(-1)^m$, and $f$ is the sign.

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write reversals proof | Turning a block round
Books stand in a row. In one move you may take $k$ neighbouring books and put them back in the opposite order.

(a) For which $k$ is such a move an even permutation?

(b) Let $k = 4$. Show that one cannot exchange two books and leave all others where they are.

(c) Let $k = 3$. Now each move is odd. Can one exchange two *neighbouring* books and leave all others where they are?
+++ hint
How many pairs does a move reverse?
+++ hint
For (c) the sign does not help. Follow a single book. From which places to which places can it go?
+++
(a) A move reverses all pairs inside the block and no others. There are $k(k-1)/2$ of them. This number is even if $k$ or $k - 1$ is divisible by $4$, and odd otherwise.

(b) For $k = 4$ each move reverses $6$ pairs, so it is even. So every product of moves is even. The exchange of two books is odd.

(c) No. A move with $k = 3$ exchanges the books in the places $i$ and $i + 2$ and leaves the one between them. So a book in an odd place always stays in odd places. If two neighbours were exchanged, a book would go from an odd place to an even one. So the sign is not the only thing that can forbid an arrangement.
:::

::problem x.grp.permutations.sign.10

::problem x.grp.permutations.sign.21
