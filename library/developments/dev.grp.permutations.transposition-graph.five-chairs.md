---
id: dev.grp.permutations.transposition-graph.five-chairs
title: Which few permutations give all of them?
status: draft
commission: the reading "what-generates-symmetric-group" of the inquiry "cycles" in docs/proposals/levels (issue 1572)
checks: dev.grp.permutations.transposition-graph.five-chairs/checks/
mathematics: dev.grp.permutations.transposition-graph.five-chairs/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Five chairs stand round a table, numbered from $1$ to $5$. On each sits a person. Only [two moves][^table] are allowed. The two persons on the chairs $1$ and $2$ exchange their places. Or everybody moves on by one chair.

[^table]: ![table]
  The two moves. The numbers belong to the chairs, not to the persons. On the hollow chairs nobody moves.

There are $5! = 120$ ways to seat the five. Can all of them be reached?

They can, and we shall see how. But first take one chair away, and let the persons on the chairs $1$ and $3$ exchange instead. Four people can sit in $24$ ways. Begin with $A, B, C, D$ on the chairs $1, 2, 3, 4$ and try. You will find $8$ seatings and no more.

::live grp-permutations/chairs

:::write guess line
Four chairs, and the moves "chairs $1$ and $3$ exchange" and "all move on by one". What do the eight seatings have in common? Guess in one line.
:::

## Go there, do it, come back

Take the five chairs. How can the persons on the chairs $2$ and $3$ exchange? No move says so. But they can all move back by one chair, then the persons on the chairs $1$ and $2$ exchange, and then all move on again. (We shall say for short that two *chairs* exchange.)

[Write][^write] $s = (1\,2)$ for the exchange and $r = (1\,2\,3\,4\,5)$ for moving on. To move back is $r^{-1}$. It is also $r^4$, so we need no new move for it. What we have done is

$$r\,s\,r^{-1} = (2\,3) .$$

:::aloud
$r\,s\,r^{-1}$ | r s r inverse
$r^{-1}$ | r inverse
:::

[^write]: A move sends each chair to the chair on which its person sits afterwards. In a product the factor on the right acts first.

This is an old friend. [Conjugating by $r$ renames the points][^rename]: the exchange of $1$ and $2$ becomes the exchange of $r(1)$ and $r(2)$. Go on in the same way:

$$r^2 s\,r^{-2} = (3\,4), \qquad r^3 s\,r^{-3} = (4\,5) .$$

[^rename]: One finds $\sigma\tau\sigma^{-1}$ by replacing each entry in the cycles of $\tau$ by its image under $\sigma$. See [When are two permutations conjugate?](/read/dev.grp.permutations.conjugacy-is-cycle-type.other-names)

So the chairs $1$ and $2$, $2$ and $3$, $3$ and $4$, $4$ and $5$ can exchange. Is this enough for every seating?

:::pause
Somebody hands you a list that says who shall sit where. You may exchange the persons on the chairs $1$ and $2$, on $2$ and $3$, on $3$ and $4$, on $4$ and $5$. How do you do it?
+++
Look for the person who belongs on chair $5$, and bring them there, neighbour by neighbour. From now on leave chair $5$ alone. Then bring the right person to chair $4$ in the same way, then to chair $3$ and to chair $2$. The one who is left sits on chair $1$, where they belong.
:::

This is *sorting*: put one thing right, and then never touch it again. It works for any number of chairs.

:::atom grp.permutations.standard-transpositions-generate-sn | Exchanges of neighbours are enough
Let $n \ge 2$. Every permutation of $1, \dots, n$ is a product of exchanges of neighbours, $(1\,2), (2\,3), \dots, (n{-}1\;\,n)$.
:::

And the exchanges of neighbours can be made from two moves. For $n$ chairs let $r = (1\,2\,\cdots\,n)$. Then $r^{k-1} s\,r^{-(k-1)} = (k\;\,k{+}1)$ for $k = 1, \dots, n - 1$. One says that [these two moves *generate*][^generate] the group $S_n$ of all permutations.

[^generate]: What some elements generate is everything that can be written as a product of them and their inverses. Here the inverses are not needed: in a finite group the inverse of an element is one of its powers. See [What does a set of elements generate?](/read/dev.grp.foundations.generated-subgroup.what-you-can-reach)

:::atom grp.permutations.generators-of-sn | Two permutations are enough
For $n \ge 2$ the exchange $(1\,2)$ and the cycle $(1\,2\,\cdots\,n)$ generate $S_n$.
:::

A table with a hundred chairs has a number of seatings with $158$ digits. Two moves reach them all.

:::pause no
Could one single move be enough, if it is chosen well? Take $n \ge 3$.
+++
No. With one move $m$ one reaches only its powers, and any two powers of $m$ commute. But $(1\,2)$ and $(2\,3)$ do not commute: $(1\,2)(2\,3)$ sends $3$ to $1$, and $(2\,3)(1\,2)$ sends $3$ to $2$.
:::

::drills sorting

## Draw what is allowed

Now nobody moves on. Only exchanges are allowed, and somebody has made a list of the pairs of chairs that may exchange. Is the list long enough?

Draw a point for each chair, and [a line for each pair on the list][^drawing].

[^drawing]: ![drawing]
  Two lists with three pairs of chairs each.

Suppose there are lines from $a$ to $b$ and from $b$ to $c$, and none from $a$ to $c$. Then $a$ and $c$ can exchange all the same. Go there, do it, come back:

$$(b\,c)\,(a\,b)\,(b\,c) = (a\,c) .$$

So two lines with a common end give the exchange of their far ends. Do this again and again along a path that meets no point twice, and the two ends of the path can exchange.

:::pause
Now look at the two lists in the margin. How many seatings of the four chairs does each one reach?
+++
In the left drawing one can go from every point to every other along the lines. So any two chairs can exchange, and since every permutation is a product of exchanges, all $24$ seatings are reached.

In the right drawing no line leads to chair $4$. Its person never moves. The other three can sit in all $3! = 6$ ways.
:::

A drawing in which one can get from every point to every other is called [*connected*](/read/dev.comb.graphs.connected.every-point). If it is not, it falls into pieces, and nobody ever leaves their piece. Within each piece everything is possible, and what happens in one piece does not disturb the others. So the numbers multiply.

:::atom grp.permutations.transposition-graph | Exchanges and their drawing
Let $T$ be a set of exchanges of the points $1, \dots, n$, with $n \ge 2$. Draw a line from $a$ to $b$ for each $(a\,b)$ in $T$.

1. $T$ generates the group of all permutations that map each piece of the drawing onto itself. If the pieces have $k_1, \dots, k_m$ points, it has $k_1! \cdots k_m!$ elements.
2. $T$ generates $S_n$ exactly when the drawing is connected.
3. If $T$ generates $S_n$, it has at least $n - 1$ elements.
:::

The last part is a matter of counting pieces. Without lines there are $n$ pieces. A new line joins two pieces into one, or it lies inside a piece and changes nothing. So $n - 1$ lines at least are needed to come down to one piece.

But from $n = 4$ on, [not every list of $n - 1$ exchanges][^any] is enough. A line inside a piece is wasted, and the triangle in the second drawing above has one. A connected drawing without a wasted line is called a [tree](/read/dev.comb.graphs.trees.hold-together). So the shortest lists that give everything are the trees on the $n$ points.

[^any]: It is [a tempting mistake](/atom/grp.permutations.false-any-n-minus-one-transpositions), because the number is right.

::drills drawing

::live grp-permutations/lines

## Back to the four chairs

Back to the round table with four chairs. The persons on the chairs $1$ and $3$ exchange, or all move on. Why only eight seatings?

:::recall guess
Here is what you guessed. Compare it with what comes now.
:::

[The chairs $1$ and $3$ stand opposite each other][^opposite], and so do $2$ and $4$. If two people who sit opposite each other exchange, they still sit opposite each other. If all move on, whoever sat opposite still sits opposite. So *who sits opposite whom never changes.*

[^opposite]: ![opposite]
  Before and after all move on. $A$ still sits opposite $C$ (filled), and $B$ opposite $D$ (hollow).

:::pause
At the beginning $A$ sits opposite $C$. Show that this is so in exactly $8$ seatings, and that all of them are reached.
+++
$A$ can sit on any of the $4$ chairs. Then the chair of $C$ is determined. $B$ and $D$ take the two others, in $2$ ways. Together these are $8$.

So at most $8$ seatings can be reached. And all $8$ are: moving on brings $A$ to any chair, and then, if need be, $B$ and $D$ exchange. (That is the exchange of the chairs $1$ and $3$ or of $2$ and $4$, and $(2\,4) = r\,(1\,3)\,r^{-1}$, where now $r = (1\,2\,3\,4)$.)
:::

[These eight permutations of the chairs](/atom/grp.permutations.eg-generators-square) are the symmetries of a square with the corners $1, 2, 3, 4$.

And five chairs, where $1$ and $3$ exchange? Nobody sits opposite anybody. Perhaps there is another pattern, or perhaps there is none.

:::pause
Everybody moves on by *two* chairs. Follow the person from chair $1$ on [their way round][^star]. What do you see?
+++
The way is $1, 3, 5, 2, 4$ and back to $1$. It meets all five chairs, and on it $1$ and $3$ are *neighbours*. So number the chairs again, in the order of this way. Then we have the exchange of the first two and a cycle through all, in their order. This is the case that we know. So all $120$ seatings are reached.
:::

[^star]: ![star]
  Steps of two chairs from chair $1$, with five chairs and with four. The hollow chairs are not met.

With four chairs the steps of two meet only $1$ and $3$, and this was the trouble. In general let the persons on the chairs $a$ and $b$ exchange. Steps of $b - a$ chairs meet all $n$ chairs exactly when $b - a$ and $n$ have [no common divisor except $1$][^gcd]. Then number the chairs again along this way, beginning with $a$. The exchange is that of the first two, and $r^{b-a}$ is the cycle through all of them in order. So everything is reached.

[^gcd]: The way comes back after $k$ steps when $n$ divides $k(b - a)$. If $d$ is the greatest common divisor of $b - a$ and $n$, this happens first for $k = n/d$.

If they have a common divisor $d > 1$, there is a pattern again. Look at two persons whose chairs differ by a multiple of $d$. This stays so for ever.

:::pause
Why? Check both moves.
+++
Moving on adds $1$ to both chairs, or takes away $n - 1$ from the last. Since $d$ divides $n$, the difference of two chairs changes by a multiple of $d$ or not at all. The exchange of $a$ and $b$ moves a person by $b - a$ chairs, forwards or backwards, or not at all. This is a multiple of $d$. So whether one of the two persons moves, or both, or neither, the difference of their chairs changes by a multiple of $d$ or not at all.
:::

And the exchange of the chairs $1$ and $2$ would destroy the pattern: the persons on the chairs $1$ and $1 + d$ come to $2$ and $1 + d$, and $d - 1$ is not a multiple of $d$. So it is not reached.

:::atom grp.permutations.transposition-and-n-cycle | One exchange and one round
Let $n \ge 2$ and $1 \le a < b \le n$. The exchange $(a\,b)$ and the cycle $(1\,2\,\cdots\,n)$ generate $S_n$ exactly when $b - a$ and $n$ have no common divisor except $1$.

In particular, if $p$ is a prime number, any exchange of two among $p$ points and any cycle through all $p$ points generate $S_p$.
:::

So with a prime number of chairs [one cannot choose badly][^prime].

[^prime]: This is used far away from tables. For some equations of degree $5$ with rational coefficients one looks at the permutations of the five solutions that respect all rational relations between them. If there are among them one exchange and one cycle through all five, then all permutations are among them, and from this it follows that no formula with the four operations and roots gives the solutions.

::drills table

::live grp-permutations/chairs show=all

## Rounds of three

Last, a move that is no exchange: three people go round, $a$ to $b$, $b$ to $c$, $c$ to $a$. Allow this for any three chairs, and nothing else. Now not everything can be reached. Such a round is $(a\,b\,c) = (a\,c)(a\,b)$, a product of two exchanges. So it is [even][^even], and all products of rounds are even.

[^even]: A permutation is even if it is a product of an even number of exchanges. No permutation is [both even and odd](/read/dev.grp.permutations.sign.twenty-five-exchanges). For $n \ge 2$ half of all permutations are even.

Is every even permutation reached? It is a product of an even number of exchanges. Take them two by two. If the two have one point in common, they are a round:

$$(a\,b)(a\,c) = (a\,c\,b) .$$

If they are the same exchange, nothing happens, and we leave them out. There remains one case.

:::pause
$(a\,b)(c\,d)$ with four different points. Put something between the two that changes nothing, and that has a point in common with both.
+++
$$\begin{aligned} (a\,b)(c\,d) &= (a\,b)(a\,c)\cdot(a\,c)(c\,d) \\ &= (a\,c\,b)(a\,c\,d) . \end{aligned}$$

In the middle stands $(a\,c)$ twice, which is nothing. And now each pair has one point in common.
:::

:::atom grp.permutations.an-generated-by-3-cycles | Rounds of three give the even ones
Every even permutation of $n \ge 3$ points is a product of cycles of length $3$.
:::

So with $n \ge 3$ points a permutation can be made from rounds of three exactly when it is even.

::drills threes

:::write whole-proof proof | From memory
Let $T$ be a set of exchanges of $n \ge 2$ points. Show that $T$ generates $S_n$ exactly when the drawing with a line for each exchange is connected. You may use that every permutation is a product of exchanges.
+++ hint
For one direction: what does $(b\,c)(a\,b)(b\,c)$ do? For the other: who can leave their piece?
+++
*Let the drawing be connected.* Let $x$ and $y$ be two different points. There is a path $x = v_0, v_1, \dots, v_m = y$ along the lines that meets no point twice. We show that $(v_0\,v_j)$ can be made from $T$, for $j = 1, \dots, m$. For $j = 1$ it is in $T$. If $(v_0\,v_j)$ can be made and $j < m$, then so can

$$(v_j\,v_{j+1})\,(v_0\,v_j)\,(v_j\,v_{j+1}) = (v_0\,v_{j+1}) .$$

So $(x\,y)$ can be made. Every permutation is a product of such exchanges. So $T$ generates $S_n$.

*Let the drawing not be connected.* Let $x$ and $y$ be points in different pieces. Each exchange in $T$ maps every piece onto itself. So do all products and inverses of them. But $(x\,y)$ takes $x$ out of its piece. So $T$ does not generate $S_n$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To do something in another place: go there, do it, come back.
- To show that everything can be reached, sort. Put one thing right, and never touch it again.
- To show that something cannot be reached, look for a pattern that every move keeps.
- With exchanges, the drawing decides. The right number of them is not enough.
- With one exchange and one round of all $n$ chairs, the greatest common divisor of $n$ and the distance of the two chairs decides.
:::

## Problems

:::write ann-and-ben proof | Ann and Ben
Five people sit round the table. All may move on by one chair. Or Ann and Ben exchange their places, *wherever they sit*. How many seatings can be reached? Why is this so different from the chairs $1$ and $2$?
+++ hint
Does it matter whether first Ann and Ben exchange and then all move on, or the other way round?
+++
It does not matter. In both cases Ann ends one chair after the place where Ben sat, Ben one chair after the place where Ann sat, and everybody else one chair further. So we can do all exchanges first. Two of them cancel, so there is one or none. Then all move on by $0$, $1$, $2$, $3$ or $4$ chairs. This gives at most $2 \cdot 5 = 10$ seatings. They are all different: from the chairs of Ann and of a third person one can see how far all moved, and whether Ann and Ben exchanged.

With the chairs, "go there, do it, come back" gave new exchanges, because the chairs $1$ and $2$ had other people on them. Ann and Ben are the same wherever they go. Going there changes nothing.
:::

:::write any-order proof | In any order
Take [a tree on $n \ge 2$ points][^tree], and write down its $n - 1$ exchanges, each one once, in any order you like. Show that the product is always one single cycle through all $n$ points.
+++ hint
You know what an exchange does to the number of cycles: it joins two cycles if its points lie on different ones, and it cuts a cycle if they lie on the same one.
+++ hint
Draw the lines of the tree one at a time, in the order of the factors. Compare the pieces of the drawing with the cycles of the product so far.
+++
Draw the lines one by one, in the order in which the exchanges are multiplied, from left to right. *At each moment the cycles of the product so far are exactly the pieces of the drawing so far.* At the beginning every point is a piece and a cycle by itself. Now comes the line from $a$ to $b$. There are only $n - 1$ lines, and they must bring $n$ pieces down to one. So each line has to join two different pieces, in whatever order they come. So $a$ and $b$ lie in different pieces, and so on different cycles. The line joins the two pieces, and the exchange [joins the two cycles](/read/dev.grp.permutations.sign.twenty-five-exchanges) and leaves the others as they are. So the sentence stays true.

At the end the drawing is in one piece. So the product is one cycle through all points.
:::

[^tree]: ![tree]
  A tree on six points. Its five exchanges can be ordered in $120$ ways.

:::write rounds-in-a-row proof | Rounds of neighbours
People stand in a row of $n \ge 3$ places. Three people who stand side by side may go round, in either direction. No other move is allowed. Show that every even rearrangement can be made.
+++ hint
Sort. How far can one round carry a person to the right?
+++ hint
At the end only two people are left who may stand wrong. Is what is still missing even or odd?
+++
Look for the person who belongs on the last place. One round of three places can carry the person on its left place to the middle or to the right one, and the person on its middle place to the right one. So this person comes to the last place. From now on leave the last place alone, and do the same with the $n - 1$ places before it. Go on as long as at least three places are left.

Now the places $3, \dots, n$ are right, and the persons on the first two places are right or have to exchange. The whole rearrangement is even, and so are the rounds. So what is still missing is even. An exchange is odd. So nothing is missing.

The same fact is the last step in the proof that in [the sliding puzzle with fifteen tiles](/atom/comb.games.fifteen.proof) every even arrangement with the empty place in its old corner can be reached.
:::
