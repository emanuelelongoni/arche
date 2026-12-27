---
id: dev.grp.permutations.average-number-of-cycles.hundred-boxes
title: How many cycles has a permutation on average?
status: draft
commission: the reading "how-many-cycles-has-permutation" of the inquiry "cycles" in docs/proposals/levels (issue 1572)
checks: dev.grp.permutations.average-number-of-cycles.hundred-boxes/checks/
mathematics: dev.grp.permutations.average-number-of-cycles.hundred-boxes/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A hundred people play together against chance. In the next room stand a hundred closed boxes, numbered from $1$ to $100$. Each of their names lies in one of the boxes, one in each box, and all arrangements are equally likely. One after another they go in. Each may open fifty boxes, one at a time, and must leave the room as they found it, without a word to the others. They win if *every one* of them finds their own name.

If each opens fifty boxes at random, each has the chance $\tfrac12$. The choices do not influence each other, so the chances are multiplied, and all together have $\left(\tfrac12\right)^{100}$. After the point stand thirty zeros before the first other digit.

Before it begins they may agree on a plan. There is one with which they win in [more than three games out of ten][^best].

[^best]: And there is none that is better. E. Curtin and M. Warshauer proved this in "The locker puzzle", *The Mathematical Intelligencer* 28 (2006).

:::write guess line
Nobody can tell the others anything. All that a person learns is what lies in the boxes that they have opened. How could they use this? Guess in one line.
:::

## Let the boxes lead you

They agree on numbers for themselves, from $1$ to $100$. Now a name in a box is a number too. And the plan is this: *open the box with your own number. Then open the box whose number you have just found. Go on like this.*

Try it with eight people, each of whom may open four boxes.

$$\begin{array}{l|cccccccc} \text{box} & 1 & 2 & 3 & 4 & 5 & 6 & 7 & 8 \\ \hline \text{name} & 4 & 1 & 8 & 6 & 5 & 2 & 3 & 7 \end{array}$$

Person $1$ opens box $1$ and finds $4$, opens box $4$ and finds $6$, opens box $6$ and finds $2$, opens box $2$ and finds $1$. That was the fourth box, just in time.

:::pause
Do the others find their names too? What decides it?
+++
Send each box to the name that lies in it. This is [a permutation][^boxes], here $(1\,4\,6\,2)(3\,8\,7)(5)$. Each person walks along their own cycle. They begin at their own number, and they find it when the cycle closes. So each needs exactly as many boxes as their cycle has points: the persons $1, 4, 6, 2$ need four boxes, $3, 8, 7$ need three, and $5$ needs one. All find their names.
:::

[^boxes]: ![boxes]
  The arrows lead from a box to the name in it, which is the number of the next box.

So with a hundred people the plan wins exactly when *no cycle is longer than fifty*. How often is this so? For this we must know how the cycles of all permutations are made.

::drills plan

## The cycle of one person

Look at one person only, say person $1$, and at all $n!$ permutations of $n$ points. The cycle through $1$ can have any length from $1$ to $n$. Which length is the most frequent one?

:::pause
For $n = 3$ there are six permutations. Sort them by the length of the cycle through $1$.
+++
Length $1$: the identity and $(2\,3)$. Length $2$: $(1\,2)$ and $(1\,3)$. Length $3$: $(1\,2\,3)$ and $(1\,3\,2)$. Two each.
:::

None is more frequent than another, and this is always so. Let us build a permutation in which $1$ lies on a cycle of length $k$. Choose the point after $1$: there are $n - 1$ to choose from. For the next one there are $n - 2$, and so on, until the cycle has its $k$ points. (For $k = 1$ there is nothing to choose.) Then the other $n - k$ points are permuted in any way, which can be done in $(n - k)!$ ways. Together these are

$$\begin{aligned} (n-1)(n-2)\cdots(n-k+1)&\cdot(n-k)! \\ &= (n-1)! \end{aligned}$$

permutations. The $k$ has gone.

:::atom grp.permutations.cycle-of-a-point-has-uniform-length | All lengths are equally frequent
Let $a$ be one of $n$ points and $1 \le k \le n$. In exactly $(n-1)!$ of the $n!$ permutations the cycle through $a$ has length $k$.
:::

So the number of boxes that a person would have to open, following the plan, is $1$, $2$, and so on up to $100$, each with the same chance $\tfrac1{100}$.

:::pause
Then what is the chance that *this one person* finds their name within fifty boxes?
+++
$\tfrac{50}{100} = \tfrac12$. This is no better than opening fifty boxes at random!

So the plan helps no single person. But it gathers the bad luck of many *into the same games*, so that in other games nobody has any. In a lost game more than half of the people fail, because they all walk along the same long cycle.
:::

::drills one-point

## The long cycles

How often is there a cycle of length $51$, or $52$, and so on? First count all cycles of length $k$ in all $n!$ permutations together. (A cycle that occurs in several permutations is counted once for each of them.)

Make a list of all pairs of a permutation and a point that lies on one of its cycles of length $k$. [Count it in two ways][^twice]. Each of the $n$ points occurs with $(n-1)!$ permutations. So the list has $n \cdot (n-1)! = n!$ entries. But each cycle of length $k$ has been entered $k$ times, once for each of its points. So there are $\tfrac{n!}k$ such cycles.

[^twice]: The same list, sorted by points and then by cycles. See [What does one learn by counting the same thing twice?](/read/dev.comb.tally.double-count.two-ways)

:::atom grp.permutations.average-number-of-cycles | The average number of cycles
Let $1 \le k \le n$. All permutations of $n$ points together have $\tfrac{n!}k$ cycles of length $k$, where a fixed point counts as a cycle of length $1$. So a permutation has on average $\tfrac1k$ cycles of length $k$, and on average

$$1 + \frac12 + \frac13 + \dots + \frac1n$$

cycles in all.
:::

One would like to say: so the chance that there is a cycle of length $k$ is $\tfrac1k$. Careful. A permutation can have several cycles of length $k$, and then it is counted several times.

:::pause
On average a permutation has one fixed point. Is there a fixed point in every permutation of three points? How many of the six have at least one?
+++
$(1\,2\,3)$ and $(1\,3\,2)$ have none, the three exchanges have one, and the identity has three. The average is $\tfrac{0 + 0 + 1 + 1 + 1 + 3}6 = 1$. But only $4$ of the $6$ have a fixed point.
:::

*An average number is a chance only where there can be at most one.* Then each permutation has one such cycle or none, and the average is the share of those that have one. And this is our case! Two cycles that are both longer than $50$ do not fit into $100$ points. So a permutation of $100$ points has a cycle of length $51$ with the chance $\tfrac1{51}$, one of length $52$ with the chance $\tfrac1{52}$, and so on, and no two of these happen together. The game is lost with the chance

$$\frac1{51} + \frac1{52} + \dots + \frac1{100} = 0.6881\ldots ,$$

and it is won with the chance $0.3118\ldots$

:::recall guess
Here is what you guessed at the beginning. What could each person learn from the boxes, and what was it good for?
:::

And with a million people, each of whom opens half of the million boxes? If they choose at random, the chance is so small that one would need more than three hundred thousand zeros to write it down. With the plan it is another matter. With $2m$ people the game is lost with the chance $\tfrac1{m+1} + \dots + \tfrac1{2m}$. This sum grows with $m$, but it always stays [below the natural logarithm of $2$][^log], which is $0.6931\ldots$ So for every even number of people, if each may open half of the boxes, they win with a chance of more than $0.3$.

[^log]: ![under]
  The bars have the areas $\tfrac1{m+1}, \dots, \tfrac1{2m}$, here for $m = 4$. They lie under the curve $\tfrac1x$ between $m$ and $2m$, and the area there is $\log 2$ for every $m$. From $m$ to $m + 1$ the sum gains $\tfrac1{2m+1} + \tfrac1{2m+2} - \tfrac1{m+1} = \tfrac1{2m+1} - \tfrac1{2m+2}$.

::drills average

::live grp-permutations/boxes

## Round tables

On average a permutation of $100$ points has $1 + \tfrac12 + \dots + \tfrac1{100}$ cycles. This is [a little more than five][^slow]. Where do these terms come from? One can watch them come in, one by one.

[^slow]: The sum grows beyond every bound, but slowly. For a million points it lies between $14$ and $15$. See [How can one see whether an infinite sum has a value?](/read/dev.ana.series.blocks.over-the-edge)

People come into a room, one after another, and sit down at round tables. The first sits down alone. [Everyone who comes later][^tables] either begins a new table or squeezes in directly to the left of somebody who sits there already. So the person with the number $m$ has $m$ possibilities.

[^tables]: ![tables]
  Two tables with three people (filled), who face their table. Number $4$ comes in and has four possibilities (hollow): to the left of $1$, of $2$ or of $3$, or a new table.

:::pause
What have these tables to do with permutations of $1, \dots, n$? And how many permutations are made in this way?
+++
Send each person to the one on their left. (Whoever sits alone goes to themselves.) The tables are the cycles of a permutation. There are $1 \cdot 2 \cdots n = n!$ ways to sit down. Different ways give different permutations, because one can run the film backwards: the last to come was $n$. Let $n$ leave, and close the gap, and so on. So each of the $n!$ permutations is made in exactly one way.
:::

So let everybody choose among their possibilities with equal chances, whatever the others have done. Then each of the $n!$ ways has the chance $\tfrac11 \cdot \tfrac12 \cdots \tfrac1n$, and all permutations are equally likely. The person $m$ begins a new table with the chance $\tfrac1m$. So on average $\tfrac1m$ tables are added when $m$ comes, and [averages may be added][^add]. At the end there are $1 + \tfrac12 + \dots + \tfrac1n$ tables on average.

[^add]: The average of a sum is the sum of the averages. One adds the same array of numbers by rows and by columns.

This is a second proof of the formula for the average number of cycles. The first one sorted the cycles by their *length*, and this one sorts them by their *smallest point*, the person who began the table. In both the terms are $\tfrac11, \tfrac12, \dots, \tfrac1n$, but they stand for different things.

::proofs length-smallest

::drills tables

::live grp-permutations/tables

:::write whole-proof proof | The game, from memory
$2m$ people play with $2m$ boxes, all $(2m)!$ arrangements are equally likely, and each may open $m$ boxes. Explain the plan, and show that they win with the chance $1 - \left(\tfrac1{m+1} + \dots + \tfrac1{2m}\right)$.
+++ hint
How many boxes does a person need? In how many permutations is a given point on a cycle of length $k$?
+++ hint
How many cycles longer than $m$ can there be at the same time?
+++
Everybody has a number, and each person begins at the box with their own number and always goes on to the box whose number they have found. Send each box to the number in it. This is a permutation $\sigma$ of $2m$ points. A person opens the boxes along their cycle, and finds their own number exactly when the cycle closes. So they need as many boxes as the cycle is long, and all succeed exactly when no cycle of $\sigma$ is longer than $m$.

Let $m < k \le 2m$. For a given point there are $(2m-1)(2m-2)\cdots(2m-k+1)$ ways to choose the rest of its cycle of length $k$, in order, and $(2m-k)!$ ways to permute the other points. Together these are $(2m-1)!$ permutations. With all $2m$ points we have $(2m)!$ pairs of a permutation and a point on a cycle of length $k$. Each cycle of length $k$ is counted $k$ times. So there are $\tfrac{(2m)!}k$ such cycles in all permutations together.

Since $k > m$, two such cycles do not fit into $2m$ points. So $\tfrac{(2m)!}k$ is also the number of *permutations* with a cycle of length $k$. For the same reason no permutation is counted for two different lengths $k > m$. So the share of the permutations with a cycle longer than $m$ is $\tfrac1{m+1} + \dots + \tfrac1{2m}$, and in all others everybody finds their name.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If people and boxes have the same numbers, an arrangement of the names in the boxes is a permutation, and its cycles are ways through the boxes.
- In a random permutation the cycle of a given point has each possible length with the same chance.
- To count things that have $k$ points each, count the pairs of a thing and a point on it, and divide by $k$.
- An average number of things is the chance that there is one only if there can be at most one.
- A plan can leave the chance of each single person as it is, and still change what happens to all together.
:::

## Problems

:::write helper proof | A friend goes in first
A friend was there when the hundred agreed on their plan and on their numbers. Before the game the friend may look into all hundred boxes, and may exchange the contents of *two* of them. After that the friend may tell nobody anything. Show that now the hundred can always win.
+++ hint
You know what one exchange can do to a cycle.
+++ hint
At most one cycle is longer than $50$.
+++
Let $\sigma$ send each box to the name in it. If no cycle of $\sigma$ is longer than $50$, the friend does nothing. Otherwise there is exactly one cycle that is longer, of length $l$ with $50 < l \le 100$. To exchange the contents of the boxes $a$ and $b$ is to go from $\sigma$ to $\sigma\,(a\,b)$. If $a$ and $b$ lie on one cycle, this [cuts it into two](/read/dev.grp.permutations.sign.twenty-five-exchanges). The friend chooses $b$ on the long cycle fifty steps after $a$. Then the two parts have $50$ and $l - 50$ points, and $l - 50 \le 50$. The other cycles do not change. So now no cycle is longer than $50$, and the plan wins.
:::

:::write enemy proof | Somebody who knows the plan
The boxes are not filled at random. Somebody who has heard of the plan has put the names in so that there is one cycle of length $100$. What can the hundred do to win again with the chance $0.3118\ldots$, whatever arrangement was chosen? They may still agree on something in secret before the game.
+++ hint
Who said that person $1$ has to begin with the box $1$?
+++
They choose in secret a permutation $\tau$ at random, all $100!$ equally likely, and use it as new numbers for the boxes: whoever would open box $x$ opens box $\tau(x)$. So person $p$ opens box $\tau(p)$, finds $q$, opens box $\tau(q)$, and so on. If $\sigma$ sends each box to the name in it, then the person goes from $p$ to $\sigma(\tau(p))$, and so on. So they walk along the cycles of $\sigma\tau$, and not of $\sigma$.

Now $\sigma$ is fixed and $\tau$ is random. Each permutation $\rho$ is $\sigma\tau$ for exactly one $\tau$, namely $\tau = \sigma^{-1}\rho$. So $\sigma\tau$ is equally likely to be any permutation, and the count of this page holds for it.
:::

:::write even-ones proof | Only the even ones
Take only the even permutations of $n \ge 2$ points. How many cycles of length $k$ do they have on average? [One might think][^half] that it is $\tfrac1k$ again. Show that this is true for $k \le n - 2$, and find out what happens for $k = n - 1$ and $k = n$.
+++ hint
Build a permutation with $1$ on a cycle of length $k$, as before. In how many ways can the other $n - k$ points be permuted so that the whole is even?
+++ hint
Among the permutations of at least two points, one half is even. What if there are fewer than two points left?
+++
Choose the cycle of a given point in one of $(n-1)\cdots(n-k+1)$ ways. A cycle of length $k$ is even if $k$ is odd, and odd if $k$ is even. So the other $n - k$ points must be permuted evenly in the first case and oddly in the second.

If $n - k \ge 2$, exactly one half of the $(n-k)!$ permutations is right, in both cases. So there are $\tfrac{(n-1)!}2$ even permutations in which the given point lies on a cycle of length $k$, one half of the old number. There are also half as many permutations. So the average is $\tfrac1k$, as before.

If $k = n - 1$ or $k = n$, at most one point is left, and it can only be permuted evenly. If $k$ is odd, all the permutations that we counted before are even. So we have the old number among half as many permutations, and the average is $\tfrac2k$. If $k$ is even, none of them is even, and the average is $0$.

For $n = 3$ the average number of cycles is $1 + 0 + \tfrac23 = \tfrac53$, and not $1 + \tfrac12 + \tfrac13 = \tfrac{11}6$.
:::

[^half]: Half of all permutations are even, for $n \ge 2$. But [a half need not behave like the whole](/atom/grp.permutations.false-average-number-of-cycles-in-an).
