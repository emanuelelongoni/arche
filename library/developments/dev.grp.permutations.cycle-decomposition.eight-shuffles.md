---
id: dev.grp.permutations.cycle-decomposition.eight-shuffles
title: How is a permutation cut into cycles?
status: draft
commission: the reading "how-permutation-cut-into-cycles" of the inquiry "cycles" in docs/proposals/levels (issue 1572)
checks: dev.grp.permutations.cycle-decomposition.eight-shuffles/checks/
mathematics: dev.grp.permutations.cycle-decomposition.eight-shuffles/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Cut a deck of $52$ cards into exact halves and interleave them, one card from each half in turn, so that the top card stays on top. This is a perfect shuffle, and it leaves nothing to chance. Do it again and again. After eight shuffles every card is back where it was.

Now put in the two jokers. With $54$ cards the deck is back after $52$ shuffles, and not before.

Two more cards, and so many more shuffles. How could one know this without shuffling?

:::write guess line
With $8$ cards, after how many perfect shuffles is the deck back for the first time? And with $10$ cards? Guess, and say what you think decides it.
:::

## Follow one card

A whole deck is too much to watch. So take $8$ cards, and [watch a single one][^deck]. Number the places from $0$ at the top to $7$ at the bottom. A shuffle moves the card in place $i$ to the place $\sigma(i)$:

| from place | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ |
|---|---|---|---|---|---|---|---|---|
| to place | $0$ | $2$ | $4$ | $6$ | $1$ | $3$ | $5$ | $7$ |

[^deck]: ![deck]
  One perfect shuffle of eight cards. The upper half, with dark dots, goes to the places $0, 2, 4, 6$.

The card that begins in place $1$ goes to $2$, then to $4$, and then to $1$. After three shuffles it is back. The card in place $3$ goes to $6$, to $5$, and to $3$. It too needs three. The cards in the places $2, 4, 5, 6$ travel on the same two circles. And the first and the last card never move. So [the whole deck is back after three shuffles][^eight].

[^eight]: ![eight]
  The same shuffle, drawn as journeys. Two circles, and with open dots two places that nobody leaves.

The table did not show when the deck is back. Asking one card at a time where it goes did.

## Every journey is a circle

The shuffle is a permutation: a map $\sigma$ from a set $X$ to itself that can be [undone][^undone]. Let $X$ be any finite set, let $\sigma$ be a permutation of it, and follow a point $x$:

$$x, \quad \sigma(x), \quad \sigma^2(x), \quad \sigma^3(x), \quad \dots$$

We call this the *journey* of $x$. Two journeys count as the same if they visit the same points.

:::aloud
$\sigma(x)$ | sigma of x
$\sigma^2(x)$ | sigma squared of x
$\sigma^{k-1}(x)$ | sigma to the k minus one, of x
:::

[^undone]: Every point is the image of exactly one point. We write $\sigma\tau$ for first $\tau$, then $\sigma$, as [with all maps](/read/dev.grp.foundations.units-of-a-monoid.undo). So $\sigma^3$ means: do $\sigma$ three times. The permutations of $X$ form a group. Its identity $e$ leaves every point alone.

There are only finitely many places, so sooner or later the journey comes to a point where it has been before.

:::pause no
Could the first point that it meets again be a point in the middle of the journey, and not $x$?
+++
Then two arrows would lead to that point: the one by which the journey came there first, and [the one by which it comes back][^tail]. But $\sigma$ can be undone, so only one arrow leads to each point. The only point of the journey without an arrow leading to it is the start. So the journey closes at $x$.
:::

[^tail]: ![tail]
  This cannot happen. Two arrows end in the light dot.

You have seen this before. The powers of an element of a finite group [come back to the identity in the same way][^powers]. Here we follow a single point.

[^powers]: See [when the powers of an element come back](/read/dev.grp.foundations.order-of-power.come-back). If $g$ has the order $k$, then $g^m = e$ exactly when $k$ divides $m$. The proof divides $m$ by $k$ and looks at the remainder, and it works here as well.

:::atom grp.permutations.orbits-of-a-permutation | Journeys
Let $\sigma$ be a permutation of a finite set, $x$ a point, and $k$ the least positive number with $\sigma^k(x) = x$. Then the points $x, \sigma(x), \dots, \sigma^{k-1}(x)$ are different, and the journey of $x$ visits no others. Moreover $\sigma^m(x) = x$ exactly when $k$ divides $m$.
:::

And two journeys that share a point visit the same points. For whoever stands on a circle and walks on comes to all of it. So [each point lies on exactly one circle][^classes].

[^classes]: One can also say: "$y$ lies on the journey of $x$" is an equivalence relation, and the journeys are its classes. That [every such relation cuts a set into classes](/read/dev.set.maps.quotient.what-a-map-forgets) you may know.

## A name for each circle

The permutation that sends $1$ to $2$, $2$ to $4$ and $4$ to $1$, and leaves all other points alone, is written $(1\,2\,4)$.

:::aloud
$(1\,2\,4)$ | the cycle one, two, four
$\sigma = (1\,2\,4)(3\,6\,5)$ | sigma is one, two, four, times three, six, five
:::

:::atom grp.permutations.cycle | Cycles
Let $a_1, \dots, a_k$ be different points, $k \ge 2$. The *cycle* $(a_1\,a_2\,\dots\,a_k)$ sends each of these points to the next one in the list and $a_k$ to $a_1$. It leaves every other point alone. Its *length* is $k$. Two cycles are *disjoint* if no point occurs in both.
:::

A circle has no beginning, so $(1\,2\,4)$, $(2\,4\,1)$ and $(4\,1\,2)$ are three names of one cycle. But $(1\,4\,2)$ is another one: it runs round the same points in the opposite direction.

The shuffle is the product of its two circles, $\sigma = (1\,2\,4)(3\,6\,5)$. Which of them is done first does not matter, for neither touches a point that the other moves.

:::atom grp.permutations.cycle-decomposition | The cut into cycles
Every permutation of a finite set is a product of cycles any two of which are disjoint. There is only one way to do this, apart from the order in which the cycles are written.
:::

*There is a way.* Take one cycle for each journey with more than one point. Every point $y$ that moves is moved by exactly one of these cycles, the one of its own journey, and this one sends it to $\sigma(y)$. The other cycles leave both $y$ and $\sigma(y)$ alone. A point that $\sigma$ leaves alone is in none of the cycles, so the product leaves it alone too. So the product does with every point what $\sigma$ does.

*There is only one.* Suppose that somebody else has written $\sigma$ as a product of disjoint cycles.

:::pause
Let $d$ be one of their cycles, and $y$ a point of it. Why is the list of $d$, begun at $y$, the journey of $y$ under $\sigma$?
+++
The other cycles leave the points of $d$ alone. So on these points $\sigma$ does what $d$ does. It sends $y$ to the next point in the list, this one to the next, and so on round the circle. So the list is the journey. And a point that $\sigma$ moves must occur in one of their cycles, or else nothing would move it. So they have the same cycles as we.
:::

The product of no cycles at all is the identity. A point that stays where it is does not appear in the product. But it is a journey too, with one place. When we *count* cycles, we count each such point as a cycle of length $1$. So the shuffle of $8$ cards has four cycles, and their lengths $3, 3, 1, 1$ add up to $8$. We call the list of the lengths, the largest first, the *shape* of the permutation. Its usual name is [cycle type](/atom/grp.permutations.cycle-type).

::drills cutting

::live grp-permutations/own

:::note
*What a cut is good for.* If every point must be coloured like the point to which $\sigma$ sends it, you can choose freely for each cycle, but only once for each.
:::

Here is a first use. Colour each of the $8$ places black or white, so that a shuffle carries black places to black and white to white. Then a whole journey must have one colour. There are four journeys, so there are $2^4 = 16$ such patterns. [Counting necklaces](/read/dev.grp.actions.orbit-counting.colourings) rests on this remark.

## When is everything back?

After $m$ steps the point $x$ is back exactly when the length of its cycle divides $m$. So $\sigma^m$ is the identity exactly when *every* length divides $m$. The least positive $m$ of this kind is the order of $\sigma$.

With $10$ cards one shuffle is $(1\,2\,4\,8\,7\,5)(3\,6)$. The lengths are $6$, $2$, $1$ and $1$, and the deck is back after $6$ shuffles.

:::pause no
Is the order always the length of the longest cycle, as it was with $8$ and with $10$ cards?
+++
No. $(1\,2)(3\,4\,5)$ has the order $6$. After three steps the points $3, 4, 5$ are back, but $1$ and $2$ have been exchanged three times. [The two circles are back together][^together] only after $6$ steps. So on five points there is a permutation that needs six steps.
:::

[^together]: ![together]
  Six steps of $(1\,2)(3\,4\,5)$. Dark dots mark the times at which a circle is back.

:::atom grp.permutations.order-from-cycle-type | The order of a permutation
Let $\sigma$ be a product of disjoint cycles of the lengths $k_1, \dots, k_r$. Then $\sigma^m = e$ exactly when every $k_i$ divides $m$. So the order of $\sigma$ is the least common multiple of $k_1, \dots, k_r$.
:::

:::write overlap short | Two cycles that share a point
$(1\,2)$ and $(2\,3)$ both have length $2$. But $(1\,2)(2\,3)$ does not have order $2$. Calculate it as one map, find its order, and say which step in the reasoning about the order fails.
+++ hint
$(2\,3)$ acts first. Where does $1$ go? Where does $2$ go?
+++
$1$ stays, and then goes to $2$. $2$ goes to $3$ and stays there. $3$ goes to $2$ and then to $1$. So $(1\,2)(2\,3) = (1\,2\,3)$, of order $3$. The two cycles share the point $2$, so they are not journeys of the product. The step that fails is the first one: that a point is back after $m$ steps exactly when the length of its cycle divides $m$. This holds for the cycles of the product, and $(1\,2)$ and $(2\,3)$ are not among them. After two steps the point $1$ is at $3$.
:::

So before you read off an order, make the cycles disjoint.

::live grp-permutations/own show=order

::drills orders

## Taking longer steps

What if we count two shuffles as one step? On a circle with $k$ places one then goes two places at a time. We know this [from the clock][^clock]: in steps of three hours one visits only four of the twelve hours.

[^clock]: In steps of $m$ hours one visits $12/\gcd(12, m)$ hours. The clock is one cycle of length $12$, and going on by $m$ hours is its $m$th power.

:::atom grp.permutations.power-of-a-cycle | Powers of a cycle
Let $c$ be a cycle of length $k$, let $m \ge 1$, and let $d$ be the greatest common divisor of $k$ and $m$. Then $c^m$ jumps $m$ places at a time, and [the circle falls apart][^six] into $d$ circles with $k/d$ places each.
:::

For after $j$ of the long steps a point has gone $mj$ places. It is back exactly when $k$ divides $mj$, that is, when $k/d$ divides $j$. So each of the new circles has $k/d$ places, and there must be $d$ of them.

[^six]: ![six]
  A cycle of length $6$, and the same points in steps of two. The dark and the light triangle are the two new cycles.

For a permutation with several cycles this happens to each cycle by itself, since disjoint cycles do not disturb each other.

::drills longer-steps

::live grp-permutations/own show=steps

## Fifty-two and fifty-four

We come back to the large decks. One could write down the journeys of all $52$ cards. But look again at the table for $8$ cards. The upper half goes from $i$ to $2i$. The lower half goes from $i$ to $2i - 7$. So *a shuffle doubles the place*, and takes away $7$ if the result is $7$ or more. The last card, in place $7$, goes to $14 - 7 = 7$ and stays. For all the others the new place is the remainder of $2i$ on division by $7$.

With $52$ cards the same is true with $51$ in place of $7$. After $m$ shuffles the card from place $i$, with $i < 51$, is in the place that is the remainder of $2^m i$ on division by $51$. Follow place $1$:

$$1, \; 2, \; 4, \; 8, \; 16, \; 32, \; 13, \; 26, \; 1 .$$

[It is back after eight shuffles][^ring], because $2^8 = 256 = 5 \cdot 51 + 1$. And then every card is back. For $2^8 i$ and $i$ differ by $255\,i$, a multiple of $51$. So the card in place $1$ decides for the whole deck.

[^ring]: ![ring]
  The journey of the second card from the top, in a deck of $52$. After $32$ comes $13$, which is $64$ less $51$.

:::pause
With $54$ cards one calculates with $53$, a prime number. Again all cards are back as soon as the card in place $1$ is. Show that the places $1$ to $52$ all have journeys of *the same* length. What does this say about that length?
+++
Let $1 \le j \le 52$. The card from place $j$ is back after $m$ shuffles exactly when $53$ divides $2^m j - j = (2^m - 1)j$. Since $53$ is prime and does not divide $j$, this means exactly that $53$ divides $2^m - 1$. The condition does not contain $j$. So all $52$ places lie on journeys of one length. These journeys do not overlap, so the length divides $52$.
:::

So for $54$ cards the number of shuffles is $1$, $2$, $4$, $13$, $26$ or $52$. If it were not $52$, it would divide $4$ or $26$. Now $2^4$ leaves the remainder $16$. For $26$, note that $2^6 = 64$ leaves $11$, so $2^{12}$ leaves the remainder of $121$, which is $15$, and $2^{13}$ leaves $30$, and $2^{26}$ leaves the remainder of $900$, which is $52$. Neither is $1$. So it takes $52$ shuffles, and the second card has then been in every place but the first and the last.

::live grp-permutations/deck

:::recall guess
You guessed for $8$ and for $10$ cards. What would you now say decides the number?
:::

[We needed that there are finitely many points][^infinite] twice: every journey comes back, and there are only finitely many cycles to multiply.

[^infinite]: On an infinite set a journey may never close: under $n \mapsto n + 1$ on all integers, negative ones included, no number comes back. This permutation [is not a product of finitely many cycles](/atom/grp.permutations.false-infinite-decomposition).

:::write whole-proof proof | The cut, with nothing in front of you
Let $\sigma$ be a permutation of a finite set. Prove that $\sigma$ is a product of cycles any two of which are disjoint, and that these cycles are determined by $\sigma$.
+++ hint
Follow a point. Why must it come back to where it began, and not to a later point of its journey?
+++ hint
For the second part, take any product of disjoint cycles that is equal to $\sigma$. What does $\sigma$ do with a point of one of these cycles?
+++
Let $x$ be a point. Among $x, \sigma(x), \sigma^2(x), \dots$ two are equal, since the set is finite. If $\sigma^i(x) = \sigma^j(x)$ with $i < j$, undo $\sigma$ $i$ times, and $x = \sigma^{j-i}(x)$. Let $m \ge 1$ be least with $\sigma^m(x) = x$. The points $x, \dots, \sigma^{m-1}(x)$ are different, for by the same argument an equality among them would give a smaller $m$. They form the journey of $x$. Beginning at another point of it, one passes through the same points. So two journeys with a common point are equal, and every point lies on exactly one.

For each journey with at least two points take the cycle that lists it. These cycles are disjoint. A point $y$ that $\sigma$ moves lies on one of them, which sends it to $\sigma(y)$, and the others fix $y$ and $\sigma(y)$. A point that $\sigma$ fixes is in none. So the product is $\sigma$.

Now let $\sigma$ be any product of disjoint cycles, and $d$ one of them. The others fix the points of $d$, so $\sigma$ does on these points what $d$ does. So $d$ lists a journey of $\sigma$ with at least two points. Each such journey occurs, because its points are moved by $\sigma$ and so by some factor, and it occurs once, because the factors are disjoint. So the factors are the cycles above.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a whole is too much to watch, follow one point until it comes back.
- A permutation of finitely many points *is* its cycles. Write it in this form first, and then ask your question.
- Things that are periodic with different periods are back together at the common multiples of the periods.
- Look whether cycles overlap before you believe what their lengths say.
- When you repeat a step several times at once, a circle can fall apart. It stays whole exactly when its length and the number of steps have no common divisor except $1$.
:::

## Problems

:::write half-a-step proof | Half a step
Is there a permutation of four points which, done twice, gives $(1\,2)(3\,4)$? And is there one which, done twice, gives $(1\,2)$?
+++ hint
What becomes of the cycles of a permutation when it is done twice? Go through the possible lengths $1, 2, 3, 4$.
+++
$(1\,3\,2\,4)$ done twice sends $1$ to $2$, $2$ to $1$, $3$ to $4$ and $4$ to $3$. So the first answer is yes.

Done twice, a cycle of length $1$ or $3$ gives one cycle of the same length, a cycle of length $2$ gives two fixed points, and a cycle of length $4$ gives two cycles of length $2$. So the number of cycles of length $2$ in the result is $0$ or $2$, and never $1$. The second answer is no. In general one can read off from the shape [which permutations are squares](/atom/grp.permutations.squares-in-sn), that is, some permutation done twice.
:::

:::write fewest-points proof | As few points as possible
What is the least number of points on which there is a permutation of order $12$? Then find a rule for the least number of points for any order $m > 1$. *Hint:* write $m$ as a product of powers of different primes.
+++ hint
Each of these prime powers must divide the length of some cycle. Can it pay to put two of them into the same cycle?
+++
Let $m = q_1 \cdots q_s$ with powers $q_i > 1$ of different primes. Disjoint cycles of the lengths $q_1, \dots, q_s$ have the order $m$, and they need $q_1 + \dots + q_s$ points.

Fewer are not enough. If the least common multiple of the lengths is $m$, then each $q_i$ divides one of the lengths. If several of them divide the same length, so does their product, because no two of them have a common divisor except $1$. And a product of numbers that are at least $2$ is at least as large as their sum: $ab - a - b = (a - 1)(b - 1) - 1 \ge 0$. So the sum of the lengths is at least $q_1 + \dots + q_s$.

For $12 = 4 \cdot 3$ this gives $7$ points.
:::

:::write periods proof | The digits of a fraction
$\tfrac17 = 0.142857\,142857\dots$ repeats after $6$ digits. For $\tfrac1{13} = 0.076923\dots$ and $\tfrac2{13} = 0.153846\dots$ the period is $6$ as well, but the block of digits is another one, even if one begins it at another place. Divide by hand, and watch the remainders. What has this to do with cycles? Let $p$ be a prime other than $2$ and $5$. Show that all the fractions $\tfrac1p, \dots, \tfrac{p-1}p$ have periods of the same length, and that this length divides $p - 1$.
+++ hint
In a long division one brings down a zero and divides again. If $r$ is the remainder now, what is the next one?
+++
After the remainder $r$ comes the remainder of $10r$ on division by $p$. Since $p$ divides neither $10$ nor $r$, it does not divide $10r$, so this is again one of $1, \dots, p - 1$. And it is a permutation of these remainders: if $p$ divides $10r - 10s$, it divides $r - s$, so different remainders have different successors. The division of $a$ by $p$ follows the journey of $a$, and each remainder decides the next digit. So the digits repeat when the remainder $a$ comes back. They do not repeat earlier: if the digits of $\tfrac ap$ had a shorter period $m$, then $10^m \cdot \tfrac ap$ and $\tfrac ap$ would have the same digits after the point, so $p$ would divide $10^m a - a$, and the remainder would be back after $m$ steps.

As with $54$ cards, $p$ divides $(10^m - 1)a$ exactly when it divides $10^m - 1$, and this does not depend on $a$. So all journeys have the same length, and it divides $p - 1$.

For $p = 7$ there is one journey, $1, 3, 2, 6, 4, 5$. For $p = 13$ there are two, $1, 10, 9, 12, 3, 4$ and $2, 7, 5, 11, 6, 8$. So, apart from the digit at which one begins, there are two different rows of digits.
:::
