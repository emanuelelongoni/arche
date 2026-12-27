---
id: dev.comb.tally.rules.same-number
title: When have two collections the same number of elements?
status: draft
commission: the reading "when-same-number" of the inquiry "counting-means" in docs/proposals/levels
checks: dev.comb.tally.rules.same-number/checks/
mathematics: dev.comb.tally.rules.same-number/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A thousand players enter a tournament. In each game two of them play, there is no draw, and the loser goes home. The tournament is over when one player is left. How many games are played?

One can add up the rounds:

$$\begin{aligned} 500 + 250 &+ 125 + 62 + 31 \\ &+ 16 + 8 + 4 + 2 + 1 = 999 . \end{aligned}$$

In the fourth and the fifth round somebody has to wait. And yet the sum is just one less than the number of players. This is too tidy to be an accident. So let us look at something other than the games: [at the losers][^bracket]. Every game has one loser. Nobody loses two games, for the loser of a game goes home. And everybody but the winner has lost a game, or they would still be there. So there are as many games as losers, and there are $999$ losers.

[^bracket]: ![bracket]
  Six players and five games. Each game carries the number of its loser. Who is missing?

Nothing had to be added. And we have learned more than we asked. It does not matter who plays whom, or how many wait: every such tournament has $999$ games.

::drills other-things

## What is a count?

A theatre is sold out. No seat is empty, nobody stands, and nobody shares a seat. Then there are as many people as seats, and we know this without knowing either number. People and seats are [*matched*][^maps].

[^maps]: A *map* $f : X \to Y$ gives each element $x$ of $X$ one value $f(x)$ in $Y$. It is *injective* if different elements have different values, so that nothing is hit twice. It is *surjective* if every element of $Y$ is a value, so that nothing is left out. If it is both, it is *bijective*: a matching, which can be read in both directions. A *part* of $X$ is a subset. It may be all of $X$.

Somebody who counts the books on a shelf does the same. They touch each book once and say the numbers in their order: one, two, three. The books are matched with the numbers from $1$ to some $n$.

:::atom comb.tally.number | Finite sets and their counts
Let $n \ge 0$ be a whole number. A *count* of a set $X$ up to $n$ is a bijective map from $\lbrace 1, \dots, n \rbrace$ to $X$. For $n = 0$ there are no numbers to match, so only the empty set has a count up to $0$. A set is *finite* if it has a count, and *infinite* if it has none.
:::

A shelf can be counted [in many ways][^counts], from the left, from the right, or beginning in the middle. We say "the number of books" as if they all ended at the same $n$.

[^counts]: ![counts]
  Two counts of the same three things. No count is the right one, but any two differ by exactly one rearrangement of the numbers. The points of a plane are like this too: no zero is given, but [every difference is](/read/dev.grp.actions.torsor.points-without-origin).

::drills which-match

:::write guess line
You count the books from left to right, and somebody else counts them from right to left. Why must you both end at the same number? Answer in one line, before you read on.
:::

## Is there anything to prove?

We have known since childhood that it does not matter where one begins. It seems hardly worth a question. So let us ask it about a longer shelf.

Take the whole numbers $0, 1, 2, 3, \dots$ on one side and the numbers $1, 2, 3, \dots$ on the other. Send each number to itself. Then $0$ is left over, and the first collection seems to be larger. Now match $0$ with $1$, $1$ with $2$, and each $n$ with $n + 1$. [Nothing is left over on either side][^shift].

[^shift]: ![shift]
  The same two collections, compared in two ways. Only the second is a matching.

So here it *does* depend on how one goes about it whether something is left over. Why can this not happen with books? Whatever the reason is, it must use that the shelf comes to an end.

Suppose that $m$ things lie in $n$ places, each in a place of its own. We want to see that $m \le n$. Take away the last thing, together with its place. Now $m - 1$ things lie in $n - 1$ places, again each in its own. Go on like this until no thing is left. Each thing took one place with it, so there were at least as many places as things.

That is the whole idea. There is one rough spot. The places are numbered, and the place that we took away may stand in the middle of the row. What remains is then not the row $1, \dots, n - 1$. The remedy is to [exchange first, and then to take away][^exchange]. Let $f : \lbrace 1, \dots, m \rbrace \to \lbrace 1, \dots, n \rbrace$ be injective, with $m \ge 1$. The thing $m$ has a place, so $n \ge 1$. Exchange the contents of the places $f(m)$ and $n$, and leave the others as they are. (If $f(m) = n$, nothing moves.) After the exchange the thing $m$ lies in the place $n$, and still no two things share a place. So the things $1, \dots, m - 1$ lie in the places $1, \dots, n - 1$, and we can go on. This is a proof by induction on $m$.

[^exchange]: ![exchange]
  Three things in four places. The last thing lies in the place $3$. Exchange $3$ and $4$, and then the last thing and the last place can go.

:::atom comb.tally.well-defined | A count always ends at the same number
Let $m, n \ge 0$ be whole numbers.

If there is an injective map $\lbrace 1, \dots, m \rbrace \to \lbrace 1, \dots, n \rbrace$, then $m \le n$. If there is a surjective one, then $m \ge n$.

So if a set has a count up to $m$ and a count up to $n$, then $m = n$.
:::

The first sentence is what we have just seen. For the second, let every place be taken, perhaps by several things. Choose for each place one thing that lies there. Different places get different things, so this is an injective map in the other direction, and $n \le m$. For the last sentence let $c$ and $d$ be the two counts. Take a number up to $m$, go with $c$ to an element of the set, and go back with $d$ to a number up to $n$. This map is injective and surjective, so $m \le n$ and $m \ge n$.

Now we may speak of *the* number of elements of a finite set $X$. We write it $|X|$. And two finite sets have the same number of elements exactly when they can be matched: a matching carries a count of one to a count of the other, and two counts up to the same $n$ give a matching.

:::aloud
$|X|$ | the number of elements of X
$A \cup B$ | A union B
:::

:::recall guess
This is what you answered before the proof. Does it say why, or does it only say that it is so?
:::

:::pause
The numbers $0, 1, 2, \dots$ could be matched with only a part of themselves. At which step does our proof refuse to work for them?
+++
At the first one. We took the last thing and the last place away, and in $0, 1, 2, \dots$ there is no last one. Taking away one after another comes to an end only if there are finitely many.
:::

::drills exchange

## Four rules

If there are three apples and four pears, nobody begins again at one. One goes on from $3$: four, five, six, seven. From this one rule the others follow.

:::atom comb.tally.rules | The rules of counting
Let $A$ and $B$ be finite sets.

**Sum.** If $A$ and $B$ have no common element, then $A \cup B$ is finite, and $|A \cup B| = |A| + |B|$.

**Part.** If $C$ is a part of $B$, then $C$ is finite, and $|C| \le |B|$. If moreover $|C| = |B|$, then $C = B$.

**Fibres.** Let $f : A \to B$ be a map. For each $b$ in $B$ the elements of $A$ with the value $b$ form the *fibre* over $b$. Then $|A|$ is the sum of the sizes of all fibres.

**Product.** There are $|A| \cdot |B|$ pairs $(a, b)$ with $a$ in $A$ and $b$ in $B$.
:::

For the *sum*, count $A$ first, up to $m$, and then go on with $B$ from $m + 1$. No element is counted twice, because the sets have none in common.

For the *part*, go through a count of $B$, skip what is not in $C$, and number the rest afresh. This is a count of $C$. In the same way the rest $R$ of $B$, which is not in $C$, has a count. The sum rule says $|B| = |C| + |R|$. So $|C| \le |B|$. If the two numbers are equal, then $|R| = 0$, and nothing is missing.

For the *fibres*, note that each element of $A$ has one value and so [lies in exactly one fibre][^fibres]. Put the fibres together one after another, and use the sum rule each time. Here it is enough that $B$ and the fibres are finite, and then $A$ is.

[^fibres]: ![fibres]
  Six elements over the four values $p, q, r, s$. The fibres have the sizes $3, 1, 0, 2$, and these add up to $6$.

For the *product*, send each pair $(a, b)$ to its first entry $a$. The fibre over $a$ is a copy of $B$. So we add $|B|$ as many times as there are elements in $A$.

The third rule does most of the work in counting, and it has a [name](/atom/tech.count-by-fibres): one *counts by fibres*. In the tournament, the map sends each game to its loser. The winner has an empty fibre, and everybody else a fibre with one game. When all fibres that are not empty have the same size, the sum becomes a product.

:::note
*If you know groups.* Send each element of a finite group to its coset by a subgroup. The fibres are the cosets. Once one knows that they all have one size, this rule is the [theorem of Lagrange](/read/dev.grp.cosets.lagrange.equal-cosets).
:::

::drills by-fibres

::live comb-tally/fibres

## One half gives the other

To match two sets one has to check two things: nothing is hit twice, and nothing is left out. If we know beforehand that the sets have the same number of elements, one half of the work can be saved.

:::atom grp.order.finite-injective-iff-surjective | One half is enough
Let $A$ and $B$ be finite sets with $|A| = |B|$. A map $f : A \to B$ is injective if and only if it is surjective.
:::

If $f$ is injective, then it has as many values as $A$ has elements, and so as many as $B$ has. The values form a part of $B$, and by the second rule this part is everything. Now let $f$ be surjective. Then none of the $|B|$ fibres is empty. Their sizes add up to $|A| = |B|$, so none of them has room for a second element.

::live comb-tally/fibres show=half

This looks like a small convenience. But of the two halves one is often easy and the other hard. Is there a number that leaves the remainder $3$ on division by $4$, and $5$ on division by $9$? Is there one for the remainders $2$ and $8$? For every pair of remainders? We could search, $36$ times.

Instead, send each number from $0$ to $35$ to its two remainders. If two numbers have the same remainders, then their difference can be divided by $4$ and by $9$. So it can be divided by $36$, because $4$ and $9$ have no common factor but $1$. But two different numbers from $0$ to $35$ do not lie that far apart. So the map is injective. There are $36$ numbers and $4 \cdot 9 = 36$ pairs. Hence the map is surjective, and [every pair of remainders occurs][^thirtysix]. The proof has not found a single one of these numbers, and yet it shows that all of them are there.

[^thirtysix]: ![thirtysix]
  The numbers from $0$ to $35$, each at the place of its two remainders. No place holds two numbers. So none is empty. What do you find at $3$ and $5$?

So the numbers from $0$ to $35$ can stand for pairs, just as the numbers from $0$ to $5$ did with their remainders by $2$ and $3$, when we asked [what a product knows of its factors](/read/dev.cat.products.comparison.known-by-arrows).

:::note
*If you know linear algebra.* For linear maps between spaces of the same finite dimension the [same sentence](/atom/lin.dimension.injective-iff-surjective) holds. Dimensions take the place of numbers: a part that is as large as the whole is the whole.
:::

::drills one-half

::live comb-tally/remainders

## A part as large as the whole

For infinite sets there is no $n$ at which a count could end. But a matching needs no numbers, as in the theatre. So say of any two sets that they have the *same size* if there is a bijective map between them. For finite sets this is what we had before.

Then there are as many numbers $1, 2, 3, \dots$ as there are numbers $0, 1, 2, \dots$, although one is missing. There are as many even numbers as whole numbers: match $n$ with $2n$. The sentence "a part of the same size is everything" is false here, and with it the theorem of the last section. As a map from $0, 1, 2, \dots$ to itself, $n \mapsto n + 1$ is injective and not surjective.

:::pause
We proved that sentence. Read "$|C| = |B|$" as "$C$ and $B$ have the same size". Which step of the proof fails even then?
+++
The step to $|R| = 0$. For numbers, $c + r = c$ leaves only $r = 0$, because one may subtract. For infinite sets one may not. Here the rest $R$ consists of $0$ alone, and adding it makes no difference to the size.
:::

This is not a peculiarity of the whole numbers. Let $X$ be any infinite set. Pick an element $x_0$ of $X$, then another one $x_1$, then an $x_2$ different from both, and so on. [This never stops][^never]: otherwise we would have a count of $X$. Now send $x_0$ to $x_1$, $x_1$ to $x_2$, and so on, and leave all other elements where they are. The map is injective, and $x_0$ is not a value. So we have matched $X$ with a part of itself that is not everything.

[^never]: To pick infinitely many elements without a rule that says which is a step of its own. That it is allowed is an axiom, the *axiom of choice*. [More on this proof](/atom/set.size.countable-subset).

A finite set cannot do this, by the second rule. So we can tell the infinite from the finite without any number: *a set is infinite exactly when it can be matched with a part of itself that is not everything.*

:::note
*Are all infinite sets of one size, then?* No. Suppose that each $x$ in a set $X$ is given a part $f(x)$ of $X$. Collect all $x$ that do not lie in $f(x)$. Which $x$ was given this collection? It would lie in it exactly if it does not. So [there is none](/atom/cat.transpose.cantor), and $X$ never has the same size as the set of its parts.
:::

::drills without-end

:::write whole-proof proof | Two counts, from memory
Let a set have a count up to $m$ and a count up to $n$. Prove that $m = n$. You may use that a bijective map can be read in both directions, and nothing that you know about numbers of elements.
+++ hint
Put the two counts together to a bijective map from $\lbrace 1, \dots, m \rbrace$ to $\lbrace 1, \dots, n \rbrace$. Then it is enough to show that an injective map between two such rows needs $m \le n$. Why is that enough?
+++ hint
Take away the last thing and its place. What do you do if this place is not the last one?
+++
Let $c$ be the count up to $m$ and $d$ the count up to $n$. Send $i$ to the number $j$ with $d(j) = c(i)$. This is a bijective map from $\lbrace 1, \dots, m \rbrace$ to $\lbrace 1, \dots, n \rbrace$. The same can be done with $c$ and $d$ exchanged. So it is enough to show: *if there is an injective map $f : \lbrace 1, \dots, m \rbrace \to \lbrace 1, \dots, n \rbrace$, then $m \le n$.* Used twice, this gives $m \le n$ and $n \le m$.

We use induction on $m$, for all $n$ at once. For $m = 0$ there is nothing to show. Let $m \ge 1$. Then $f(m)$ is one of the numbers up to $n$, so $n \ge 1$. Let $t$ be the map that exchanges $f(m)$ and $n$ and leaves the other numbers alone. First $f$ and then $t$ is an injective map $g$ with $g(m) = n$. The numbers $1, \dots, m - 1$ have values different from $n$ and from each other. So $g$ gives an injective map $\lbrace 1, \dots, m - 1 \rbrace \to \lbrace 1, \dots, n - 1 \rbrace$. By induction $m - 1 \le n - 1$, and so $m \le n$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To find a number, look for something else that can be matched with what you count.
- Ask two questions of a matching: is anything hit twice, and is anything left out?
- If a number is simpler than the way to it, a matching may be hidden behind it.
- Between finite sets with the same number of elements, prove the half that is easier.
- If the thing you want to remove stands in the wrong place, exchange first.
- To see what a proof has to use, look for a case in which the statement is false.
:::

## Problems

:::write stones proof | Ten stones
A heap of ten stones is divided into two heaps, one of these again into two, and so on, until every stone lies alone. Whenever a heap is divided into heaps of $a$ and $b$ stones, one writes down the product $a \cdot b$. At the end all these products are added. Try it with a smaller heap in two different ways. What do you find? Explain it for ten stones.
+++ hint
What are there $a \cdot b$ of, at the moment when a heap is divided into $a$ and $b$ stones?
+++ hint
Look at two stones. At the beginning they lie in one heap, and at the end they do not.
+++
The sum is always $45$. When a heap is divided into $a$ and $b$ stones, there are $a \cdot b$ ways to take one stone from each of the two. These are the pairs of stones that lay together until now and lie apart from now on. Two stones that lie apart never come together again. All pairs lie together at the beginning, and none at the end. So each pair of the ten stones is separated at exactly one step, and the sum is the number of all pairs.

Give the stones the numbers from $1$ to $10$, and send each pair to the larger of its two numbers. The fibre over $k$ has $k - 1$ elements. So there are $0 + 1 + 2 + \dots + 9 = 45$ pairs.
:::

:::write inverses proof | Division for nothing
Let $R$ be a finite set whose elements can be added, subtracted and multiplied by the usual rules, with a $0$ and a $1$. An example is the remainders $0, \dots, 6$, where one calculates and then takes the remainder on division by $7$. Suppose that a product of two elements of $R$ is $0$ only if one of them is $0$. Show that for each $a \ne 0$ in $R$ there is a $b$ in $R$ with $a \cdot b = 1$. Why does your proof say nothing about the set of all integers?
+++ hint
Look at the map $x \mapsto a \cdot x$ from $R$ to itself.
+++
Let $a \ne 0$, and let $f(x) = a \cdot x$. If $f(x) = f(y)$, then $a \cdot (x - y) = 0$, and since $a \ne 0$, we have $x - y = 0$. So $f$ is injective. It is a map from a finite set to itself, so it is surjective. In particular $1$ is a value: there is a $b$ with $a \cdot b = 1$.

For the integers $f$ is still injective, but they are not finite, and an injective map need not be surjective. Indeed $2 \cdot b = 1$ has no solution among the integers.

In the example a product of two numbers can be divided by the prime $7$ only if one of them can, so the condition holds. For $a = 3$ we find $b = 5$, because $15$ leaves the remainder $1$.
:::

:::write one-more proof | Room for one more point
Let $A$ be the set of all real numbers $x$ with $0 \le x < 1$, and $B$ the set of those with $0 < x < 1$. So $B$ is $A$ without the point $0$. Find a bijective map from $A$ to $B$.
+++ hint
The numbers $0, 1, 2, \dots$ have shown you how to make room for one. Find such a row inside $A$.
+++
Take the row $0, \tfrac12, \tfrac13, \tfrac14, \dots$ and move every number in it one step on: $0$ goes to $\tfrac12$, and $\tfrac1n$ goes to $\tfrac1{n+1}$ for each $n \ge 2$. All other elements of $A$ stay where they are.

The elements of the row are matched with $\tfrac12, \tfrac13, \tfrac14, \dots$, and the other elements with themselves. These are together all the elements of $B$, each hit once.
:::
