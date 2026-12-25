---
id: dev.top.nearness.base-criterion.a-few-sets
title: How few open sets does one have to name?
status: draft
commission: the reading "how-few-sets-suffice" of the inquiry "without-distance" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.nearness.base-criterion.a-few-sets/checks/
mathematics: dev.top.nearness.base-criterion.a-few-sets/mathematics.yaml
assumes: []
---

Here is a sequence of integers: $1, 2, 6, 24, 120, 720, \dots$ The next one is always the last one times $2$, times $3$, times $4$, and so on. Where does it go?

To infinity, says the number line. But let us judge a number by its remainders only. From the second term on all terms are even, from the third on they are multiples of $3$, from the fourth on multiples of $4$. Take any $d$ you like. From some place on every term leaves the remainder $0$ when divided by $d$. For somebody who sees only remainders, [these numbers become the number $0$][^clocks].

[^clocks]: ![clocks]
  The remainders of $1!, 2!, 3!, \dots$ when divided by $2, 3, 4, 5, 6$. In each row there are only zeros from some place on.

Can this be said with open sets? We need a topology on the integers in which $1!, 2!, 3!, \dots$ converges to $0$. And from this topology we shall read off, almost for free, that there are infinitely many primes.

## Open sets made of progressions

What lies close to an integer $a$, for somebody who sees only remainders? The numbers with the same remainder as $a$, for some divisor $d \ge 1$. They form [a progression][^combs]

$$P(a, d) = \lbrace \dots, a - 2d, a - d, a, a + d, a + 2d, \dots \rbrace .$$

[^combs]: ![combs]
  The combs $P(1, 2)$ and $P(1, 3)$, and below them the teeth that they have in common. These form the comb $P(1, 6)$. Some combs do not meet at all, such as $P(0, 2)$ and $P(1, 4)$. [When do two remainders occur together?](/read/dev.ring.crt.pair.which-remainders-occur)

It goes on for ever in both directions. Let us call a set of integers *open* if with each of its elements $a$ it contains a whole progression $P(a, d)$, for some $d \ge 1$.

This [is a topology][^space]. Only the intersection of two open sets needs a thought. If $a$ lies in both, one contains some $P(a, m)$ and the other some $P(a, n)$. Then both contain $P(a, mn)$.

[^space]: A *topology* on a set tells which subsets are open. The empty set and the whole have to be, and with them all unions of open sets and the intersection of any two. A sequence *converges* to $x$ if every open set that contains $x$ contains all its terms from some place on. [Which sets lie all around a point?](/read/dev.top.nearness.axioms.all-around)

Now let $U$ be an open set that contains $0$. It contains $P(0, d)$ for some $d$. If $n \ge d$, then $n!$ is a multiple of $d$, so it is in $U$. The factorials converge to $0$.

::drills remainders

## A few sets stand for all

There are very many open sets of integers. But we described them all by naming the progressions. This is a common situation.

:::atom top.base.lists | Bases
A family $\mathcal B$ of open sets of a space is a *base* if every open set is a union of members of $\mathcal B$. In other words: if $U$ is open and $x \in U$, then some $B$ in $\mathcal B$ satisfies $x \in B \subseteq U$.
:::

The progressions are a base for the integers with this topology, the open intervals are one for the line, and the balls are one wherever there is a distance. A base is all that one needs in order to test [a limit][^limitbase].

[^limitbase]: A sequence converges to $x$ if and only if every member of the base that contains $x$ contains all its terms from some place on. For each open set around $x$ contains such a member.

Can we go the other way? We have a set $X$ and choose some subsets, for whatever reason. We call them $\mathcal B$ and want them to be a base. Then we have no choice: the open sets have to be the unions of members of $\mathcal B$, with the empty set as the union of no members. Let us try it with a small example.

:::pause
Let $X = \lbrace 1, 2, 3 \rbrace$, and let $\mathcal B$ consist of $\lbrace 1, 2 \rbrace$ and $\lbrace 2, 3 \rbrace$. Are the unions the open sets of a topology?
+++
The unions are $\varnothing$, $\lbrace 1, 2 \rbrace$, $\lbrace 2, 3 \rbrace$ and $X$. The intersection of the two in the middle is $\lbrace 2 \rbrace$, and it is missing. So no.
:::

With progressions this went well, because there was *room in the intersection*. If $x$ lies in $P(a, m)$ and in $P(b, n)$, then $P(x, mn)$ lies in both. In the small example the point $2$ lies in both sets, but [no member around $2$ fits into the intersection][^room].

[^room]: ![room]
  Two members of a family meet in $x$. Left, a third member fits in between. Right, there is none.

:::atom top.nearness.base-criterion | Which families are bases?
Let $\mathcal B$ be a family of subsets of a set $X$. The unions of members of $\mathcal B$ are the open sets of a topology if and only if

1. each point of $X$ lies in some member of $\mathcal B$, and
2. if $x$ lies in two members $B$ and $B'$, there is a member $C$ with $x \in C \subseteq B \cap B'$.
:::

That the conditions are needed is quickly seen. The whole $X$ has to be a union of members, and so has $B \cap B'$. Now let the conditions hold. Unions of unions are unions, and by the first condition $X$ is one. Let $U$ and $V$ be unions of members, and $x$ a point in both. Then $x \in B \subseteq U$ and $x \in B' \subseteq V$ for some members $B$ and $B'$. By the second condition some member $C$ around $x$ lies in $B \cap B'$, so in $U \cap V$. This holds for each $x$ in $U \cap V$, so $U \cap V$ is a union of members.

::drills bases

## What the primes have to do with it

The topology of the progressions has two strange properties.

- *No finite set is open, except the empty one.* For an open set with an element contains a whole progression, and that is infinite.
- *Every progression is closed as well as open.* Its complement consists of the numbers with [the other remainders][^slices], and they form progressions too. For example, the numbers that are not multiples of $3$ are the union of $P(1, 3)$ and $P(2, 3)$.

[^slices]: ![slices]
  The multiples of $3$ and the two other combs with the same step. Together they are all integers. A set is *closed* if its complement is open.

Take now the multiples of $2$, the multiples of $3$, the multiples of $5$, one set $P(0, p)$ for each prime $p$. Which integers are in none of them? Every integer except $1$ and $-1$ has a prime divisor. So exactly $1$ and $-1$ are left over.

:::pause
Suppose that there are only finitely many primes. What is wrong with the set $\lbrace 1, -1 \rbrace$?
+++
Each $P(0, p)$ is closed. A union of *finitely many* closed sets is closed. So the union of all $P(0, p)$ is closed, and its complement $\lbrace 1, -1 \rbrace$ is open. But it is finite and not empty, and no such set is open.
:::

:::atom nt.primes.infinite | The primes do not end
There are infinitely many primes.
:::

This proof is due to Hillel Fürstenberg, who found it as a student. Is it a trick, or does it say something? Let us unfold it. Suppose that $2$, $3$ and $5$ were all the primes. The complements of $P(0, 2)$, $P(0, 3)$ and $P(0, 5)$ are open and contain $1$, so their intersection contains a progression around $1$. Which one? The proof that intersections are open tells us: $P(1, 2 \cdot 3 \cdot 5)$. So $31$ is in it, and $61$, and $-29$. None of these numbers is a multiple of $2$, $3$ or $5$. That is [Euclid's old argument][^euclid]: multiply all the primes and add $1$. The topology has kept it for us in the words "the intersection of two open sets is open".

[^euclid]: The number $2 \cdot 3 \cdot 5 + 1 = 31$ is not a multiple of $2$, $3$ or $5$. Every number greater than $1$ has a prime divisor, so there must be a prime besides these three. The same can be done with any finite list of primes.

::drills primes

:::pause no
Is the union of all sets $P(0, p)$, one for each prime $p$, closed?
+++
Its complement is $\lbrace 1, -1 \rbrace$, and this set is not open. A union of infinitely many closed sets need not be closed, and here it is not. This is the same fact as the theorem, seen from the other side.
:::

## Any family at all

What if a family is not a base, as in the small example? We may help it. If we need the intersections, we add them.

:::atom top.nearness.generated | The topology that a family generates
Let $\mathcal S$ be any family of subsets of $X$. The intersections of finitely many members of $\mathcal S$, together with $X$ itself, form a base of a topology. In it all members of $\mathcal S$ are open, and it has no more open sets than that requires: every topology in which the members of $\mathcal S$ are open contains it.
:::

The intersection of two finite intersections is again one, so there is room. And if the members of $\mathcal S$ are to be open, then so must be their finite intersections, and the unions of these. The family $\mathcal S$ is then called a *subbase*. In the small example one adds $\lbrace 2 \rbrace$, and all is well.

On the line one may begin with the rays: all $x > a$, and all $x < b$. The intersections of two of them [give the intervals][^rays]. So the rays alone tell which sets are open.

[^rays]: ![rays]
  A ray to the right and a ray to the left have an open interval in common, if they meet at all.

:::note
*Generated by.* A few elements of a group generate a subgroup: the smallest one that contains them. A few subsets generate a topology: the one with the fewest open sets in which they are open. In both cases one can build from below, here with intersections and unions, or cut down from above, as the intersection of all that will do.
:::

And now the reason why one likes to have few sets. To see that a map is [continuous][^continuous], one does not have to look at all open sets.

[^continuous]: A map $f : Y \to X$ is continuous if, for every open set $U$ of $X$, the points that $f$ sends into $U$ form an open set of $Y$. We write $f^{-1}(U)$ for the set of these points.

> If the topology of $X$ is generated by $\mathcal S$, then a map $f : Y \to X$ is continuous as soon as $f^{-1}(S)$ is open for every $S$ in $\mathcal S$.

Which points does $f$ send into $S \cap T$? Those that it sends into $S$ and into $T$. And into a union of sets? Those that it sends into one of them. So $f^{-1}$ turns intersections into intersections and unions into unions. Every open set is made from members of $\mathcal S$ by finite intersections and unions. So its $f^{-1}$ is made in the same way from open sets, and it is open.

For a function with real values this means: it is continuous if and only if for all numbers $a$ and $b$ the points with $f(y) > a$ form an open set, and so do the points with $f(y) < b$.

::drills subbase

:::write whole-proof proof | Infinitely many primes, without looking back
Call a set of integers open if with each of its elements $a$ it contains the progression of all $a + kd$ with $k$ an integer, for some $d \ge 1$. You may use that this is a topology, and that every integer except $1$ and $-1$ has a prime divisor. Prove that there are infinitely many primes.
+++ hint
Which finite sets are open? Which progressions are closed?
+++ hint
What is the complement of the union of all sets of multiples of primes?
+++
A non-empty open set contains a progression, so it is infinite.

Let $d \ge 1$. The set of the multiples of $d$ is closed. For let $a$ be an integer that is not a multiple of $d$. Then no $a + kd$ is one, so the complement contains the whole progression of step $d$ around $a$. Hence the complement is open.

Suppose that there are only finitely many primes. The union of the sets of multiples of $p$, one for each prime $p$, is a union of finitely many closed sets, so it is closed. It consists of all integers that have a prime divisor, so its complement is $\lbrace 1, -1 \rbrace$. This set would be open. But it is finite and not empty, which is a contradiction.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Describe a topology by the sets that you can handle. Then check that there is room in the intersections.
- If a family is not enough, add what is missing, and nothing else.
- To test a map, ask it about the generating sets only.
- What is near depends on what one is able to see. Remainders make a large number near to $0$.
- When a proof looks like magic, put a small case into it and see what it computes.
:::

## Problems

:::write one-sided proof | Intervals with one end
On the real numbers let $\mathcal B$ consist of all sets $[a, b)$ with $a < b$, that is, all $x$ with $a \le x < b$. Show that $\mathcal B$ is a base of a topology, and that every set that is open in the usual sense is open here too. To which numbers does the sequence $1, \tfrac12, \tfrac13, \dots$ converge in this topology, and to which the sequence $-1, -\tfrac12, -\tfrac13, \dots$?
+++ hint
If a sequence converges here, then it converges to the same number in the usual sense.
+++
Each $x$ lies in $[x, x + 1)$. If $x$ lies in $[a, b)$ and in $[a', b')$, then the intersection of the two is again of this form: it goes from the larger one of $a, a'$ to the smaller one of $b, b'$. So $\mathcal B$ is a base of a topology.

If $U$ is open in the usual sense and $x \in U$, then $U$ contains all numbers between $x - r$ and $x + r$ for some $r > 0$, so it contains $[x, x + r)$. Hence $U$ is a union of members of $\mathcal B$.

A limit in this topology is a limit in the usual sense, because there are more open sets to satisfy. So only $0$ is possible. A member $[a, b)$ that contains $0$ has $a \le 0 < b$, and it contains $\tfrac1n$ as soon as $\tfrac1n < b$. So the first sequence converges to $0$. The set $[0, 1)$ is open, contains $0$, and contains no $-\tfrac1n$. So the second sequence converges to no number.
:::

:::write polynomials proof | Polynomials and remainders
Take the integers with the topology of the progressions. Let $f$ be a polynomial with integer coefficients, for example $f(x) = x^2 + 1$. Show that $f$ is a continuous map from the integers to the integers. Is the map $x \mapsto |x|$ continuous?
+++ hint
If $x$ and $y$ leave the same remainder when divided by $d$, what about $x^2$ and $y^2$?
+++ hint
For the second question look at the set $P(1, 3)$. Is $1$ surrounded by integers whose absolute value is in it?
+++
If $x - y$ is a multiple of $d$, then so is $x^k - y^k$ for each $k \ge 1$, because $x - y$ divides $x^k - y^k$. Hence $f(x) - f(y)$ is a multiple of $d$ too. Let $V$ be open and $f(x) \in V$. Then $P(f(x), d) \subseteq V$ for some $d$. All $y$ in $P(x, d)$ are sent into $P(f(x), d)$, so into $V$. So with $x$ the set $f^{-1}(V)$ contains $P(x, d)$, and it is open.

The absolute value is not continuous. The set $P(1, 3)$ is open, and $|1| = 1$ lies in it. Suppose that all $y$ in some $P(1, d)$ were sent into $P(1, 3)$. The number $y = 1 - 3d$ is in $P(1, d)$, and $|y| = 3d - 1$ leaves the remainder $2$ when divided by $3$. So it is not in $P(1, 3)$. Remainders do not see which numbers are positive.
:::

:::write powers proof | One plus two plus four plus eight
Now allow only progressions whose step is a power of $2$: call a set of integers open if with each of its elements $a$ it contains $P(a, 2^k)$ for some $k \ge 0$. Show that this is a topology. Show that $1, 2, 4, 8, \dots$ converges to $0$. To which integers do the sums $1$, $1 + 2$, $1 + 2 + 4$, $1 + 2 + 4 + 8, \dots$ converge?
+++ hint
What is $1 + 2 + 4 + \dots + 2^{n-1}$ in one word?
+++
The empty set and the set of all integers are open, and so are unions of open sets. If $a$ lies in two open sets, one contains $P(a, 2^k)$ and the other $P(a, 2^m)$. The progression whose step is the larger one of the two powers lies in both.

If $U$ is open and contains $0$, it contains all multiples of some $2^k$, and so it contains $2^n$ for all $n \ge k$. Hence $2^n$ converges to $0$.

The sum of the first $n$ terms is $2^n - 1$. An open set that contains $-1$ contains $P(-1, 2^k)$ for some $k$, and $2^n - 1$ lies in it for all $n \ge k$. So the sums converge to $-1$. They converge to no other integer $b$. For choose $k$ so large that $2^k$ does not divide $b + 1$. If $n \ge k$, then $2^n - 1$ is in $P(-1, 2^k)$ and not in $P(b, 2^k)$, since these two have no common element.

So in this space one may write $1 + 2 + 4 + 8 + \dots = -1$, and it is not a joke. The space can be enlarged to a world of numbers whose digits in base two go on to the left without end, and $-1$ is the number in which all digits are $1$.
:::
