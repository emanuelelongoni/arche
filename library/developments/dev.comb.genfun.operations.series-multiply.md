---
id: dev.comb.genfun.operations.series-multiply
title: What happens to objects when their series are multiplied?
status: draft
commission: the reading "when-series-multiply" of the inquiry "series-memory" in docs/proposals/levels
checks: dev.comb.genfun.operations.series-multiply/checks/
mathematics: dev.comb.genfun.operations.series-multiply/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Here are two strange dice. One carries the numbers $1, 2, 2, 3, 3, 4$, the other $1, 3, 4, 5, 6, 8$. Throw them together and add. The sum $2$ comes up once in $36$ cases, the sum $3$ twice, the sum $7$ six times, and so on. For *every* sum it is [exactly as with two ordinary dice][^strange]. In a game in which only the sum counts, nobody could tell them apart.

[^strange]: ![strange]
  The $36$ sums of the strange dice, and below, how often each sum from $2$ to $12$ occurs. The six sevens are marked.

One can check this by hand. But how does one *find* such dice? And are there others?

:::write guess line
How would you look for two dice like these? Say in one line what you would try first.
:::

## A die that can be multiplied

Take something smaller first: a coin with the numbers $1$ and $2$ on its sides, and another with $1$ and $3$. Throw both. There are four cases, with the sums $2, 4, 3, 5$.

Now multiply two polynomials:

$$(X + X^2)(X + X^3) = X^2 + X^4 + X^3 + X^5 .$$

[The same four cases][^four]. To multiply out means to take one term from the first bracket and one from the second, in all possible ways. And $X^a \cdot X^b = X^{a+b}$, so the exponents are added. *A product of sums runs through all pairs, and the exponents keep the sum.*

[^four]: ![four]
  Each place of the table is a pair of sides, and a term of the product.

So let us write a die as the sum of $X^z$ over the numbers $z$ on its faces. The ordinary die is $X + X^2 + X^3 + X^4 + X^5 + X^6$. The first strange die is $X + 2X^2 + 2X^3 + X^4$, because $2$ and $3$ occur twice. In the product of two dice the coefficient of $X^s$ says in how many of the $36$ cases the sum is $s$.

What is $X$? Not an unknown number that we want to find. Its powers are pegs, and on each of them hangs a coefficient. Nobody has to put anything in the place of $X$.

::drills read-a-product

::live comb-genfun/dice

## An endless polynomial

Two dice have finitely many faces. But one can ask such questions about collections that never end. How many words of length $n$ can be written with the letters $a$ and $b$? In how many ways can $n$ cents be put in a row, with coins of $1$ and $2$ cents? For each $n$ there is a number. We need a peg for each of them.

:::atom comb.genfun.ordinary | The series of a family of objects
Let $\mathcal A$ be a family of objects, each with a *size*, a whole number at least $0$. For each $n$ let only finitely many objects have the size $n$, and let $a_n$ be their number. The *series* of $\mathcal A$ is

$$A = a_0 + a_1X + a_2X^2 + \cdots$$

Each object of size $n$ contributes one $X^n$.
:::

Such an expression is called a [*power series*][^formal]. It is nothing but the sequence $a_0, a_1, a_2, \dots$ of its coefficients, written in a way that suggests how to calculate. Add two series peg by peg. Multiply them as if they were polynomials: the coefficient of $X^n$ in $AB$ is

$$a_0b_n + a_1b_{n-1} + \cdots + a_nb_0 .$$

This is a finite sum. So nothing has to converge.

[^formal]: Exactly: a sequence, with this addition and this multiplication. The usual rules hold, such as $AB = BA$ and $A(B + C) = AB + AC$. The coefficients may be whole numbers, negative ones included, as here, or fractions, or elements of any commutative ring: anything that can be added, subtracted and multiplied by the usual rules. [More about power series](/atom/ring.seq.series).

The words with the letters $a$ and $b$, with their length as size, have the series $1 + 2X + 4X^2 + 8X^3 + \cdots$. The first term belongs to the empty word. The subsets of a set with $m$ elements, with the number of elements as size, have a series that ends:

$$\binom m0 + \binom m1X + \cdots + \binom mmX^m = (1 + X)^m .$$

Why is it a power? Each of the $m$ elements stays out or comes in, and so contributes $1$ or $X$.

## Three ways to build

:::atom comb.genfun.operations | Either, both, any number
Let $\mathcal A$ and $\mathcal B$ be families of objects with the series $A$ and $B$.

**Either.** If they have no common object, all objects together have the series $A + B$.

**Both.** The pairs of an object of $\mathcal A$ and an object of $\mathcal B$, with the sum of the two sizes as size, have the series $AB$.

**Any number.** Let every object of $\mathcal A$ have at least the size $1$. The finite sequences of objects of $\mathcal A$, the empty one included, with the sum of the sizes as size, have the series

$$1 + A + A^2 + A^3 + \cdots = \frac1{1 - A} .$$
:::

*Either* is the rule of the sum, for each size alone. For *both*, sort the pairs of size $n$ by the size $i$ of the first object. There are $a_i$ possibilities for the first and $b_{n-i}$ for the second, so $a_ib_{n-i}$ pairs. Add up over $i$, and there is the coefficient of the product. It was made for this.

We have used this once before without saying so. Choose a group from $m$ people with a hat and $n$ without: that is a pair of groups. And indeed

$$(1 + X)^m(1 + X)^n = (1 + X)^{m+n} .$$

Read this at the peg $X^k$, and it is the identity that we found by [counting the same groups twice](/read/dev.comb.tally.double-count.two-ways).

For *any number*, begin with the empty sequence. It has the size $0$, and the series is $1 = A^0$. A sequence of $k + 1$ objects is a pair: a sequence of $k$ objects, and one more. So the sequences of $k$ objects have the series $A^k$. A sequence of $k$ objects has at least the size $k$. So only finitely many of the powers contribute to $X^n$, and the endless sum makes sense.

It remains to say what a fraction is.

:::atom comb.genfun.invertible | When a series can be inverted
An *inverse* of a series $A$ is a series $B$ with $AB = 1$. There is at most one, and it is written $\frac1A$.

A series with coefficients in a commutative ring has an inverse if and only if its first coefficient $a_0$ has an inverse in this ring. Among the whole numbers these are only $1$ and $-1$. If $C$ has the first coefficient $0$, then

$$\frac1{1 - C} = 1 + C + C^2 + C^3 + \cdots$$
:::

Write down what $AB = 1$ says at each peg:

$$\begin{aligned} a_0b_0 &= 1 , \\ a_0b_1 + a_1b_0 &= 0 , \\ a_0b_2 + a_1b_1 + a_2b_0 &= 0 , \quad \dots \end{aligned}$$

The first line needs an inverse of $a_0$. Once there is one, the second line gives $b_1$, the third gives $b_2$, and one never gets stuck. Each line has exactly one new unknown, and it is multiplied by $a_0$. So there is no choice either: the inverse is unique. For the second statement note that $C^k$ has no terms before $X^k$, because $C$ begins with $0$. So at each peg only finitely many powers count. Multiply by $1 - C$: each of $C, C^2, \dots$ occurs once with $+$ and once with $-$, and only $1$ is left.

With one letter of size $1$ we get $\frac1{1 - X} = 1 + X + X^2 + \cdots$, and with two letters $\frac1{1 - 2X} = 1 + 2X + 4X^2 + \cdots$. You may know these from geometric series, for small numbers $X$. Here $X$ is not a number, and [$1 + X + X^2 + \cdots$ is just a list of ones][^zero].

[^zero]: So $\frac1{1 - 2X}$ has whole coefficients, although $2$ has no inverse among the whole numbers. The first coefficient is $1$, and the $2$ hangs on another peg.

:::pause
Why must every object have at least the size $1$? Let $\mathcal A$ consist of a single object of size $0$, and look at its sequences.
+++
The sequences with $0, 1, 2, 3, \dots$ copies of the object all have the size $0$. So there are infinitely many objects of size $0$, and there is no number to hang on the first peg. The formula refuses too: $A = 1$, and $1 - A = 0$ has no inverse. With *two* objects of size $0$ it would not refuse: $\frac1{1-2} = -1$. It would give a number that counts nothing. So the condition must be checked, and one cannot leave it to the formula.
:::

::drills translate

## The rows of coins

Put coins of $1$ and $2$ cents in a row. The family of single coins has the series $X + X^2$, and [a row is a sequence of coins][^rows]. So the numbers $a_n$ of rows worth $n$ cents have the series

$$A = \frac1{1 - X - X^2} .$$

[^rows]: ![rows]
  The five rows worth $4$ cents. The large coins are worth $2$.

That was quick. But what are the numbers? Multiply by the denominator: $A - XA - X^2A = 1$. To multiply by $X$ moves every coefficient one peg on. So at the peg $X^n$, for $n \ge 2$, this equation says

$$a_n - a_{n-1} - a_{n-2} = 0 .$$

The pegs $1$ and $X$ say $a_0 = 1$ and $a_1 - a_0 = 0$. From then on each number is the sum of the two before it: $1, 1, 2, 3, 5, 8, 13, \dots$. One could have seen this directly, by asking for the last coin in the row. But here the rule did not have to be discovered. *The rule stands in the denominator.*

::live comb-genfun/coins

::drills inverses

## Back to the dice

Two dice behave like two ordinary ones if and only if their polynomials $A$ and $B$ satisfy

$$A \cdot B = (X + X^2 + X^3 + X^4 + X^5 + X^6)^2 .$$

So the question was never about dice. It asks in how many ways a polynomial can be written as a product, where both factors have to be dice. For whole numbers we would know what to do: [factor into primes](/read/dev.nt.division.exponents.one-factorisation), and share out the primes. The same is allowed here. A polynomial with whole coefficients that is not $0$, $1$ or $-1$ is a product of *irreducible* ones, which cannot be factored further except by splitting off $1$ or $-1$, and there is [only one such factorisation](/atom/ring.content.inheritance), up to order and signs. We take this from algebra. Here it is:

$$\begin{aligned} & X + X^2 + \cdots + X^6 \\ & \quad = X\,(1 + X)\,(1 + X + X^2)\,(1 - X + X^2) . \end{aligned}$$

The four factors are irreducible. For $X$ and $1 + X$ this is clear. The first and the last coefficient of $1 \pm X + X^2$ are $1$, so a proper factor would be $X - z$ or $z - X$ with a whole number $z$, and then $1 \pm z + z^2 = 0$. But $z + z^2$ and $z^2 - z$ are always even.

In the square each of the four occurs twice, and they are to be shared out between $A$ and $B$. Not every way is allowed. A die has six faces, so the coefficients of $A$ add up to $6$, that is, $A(1) = 6$. *Now* we put a number for $X$, which one may do with polynomials. At $1$ the four factors have the values $1, 2, 3, 1$, so there is no minus sign in front, and $A$ needs $1 + X$ exactly once and $1 + X + X^2$ exactly once, and so does $B$. All numbers are to be at least $1$, so each die has at least one factor $X$, and hence exactly one. Only the last factor is still free. It costs nothing, since its value at $1$ is $1$. Either each die gets one of them, and both are ordinary. Or one die gets both:

::live comb-genfun/share

$$\begin{aligned} X(1 + X)(1 + X + X^2) &= X + 2X^2 + 2X^3 + X^4 , \\ X(1 + X)(1 + X + X^2)&(1 - X + X^2)^2 \\ = X + X^3 + X^4 &+ X^5 + X^6 + X^8 . \end{aligned}$$

:::atom comb.genfun.sicherman | Two strange dice
Two dice with six faces each carry whole numbers that are at least $1$. For every $s$ let the sum $s$ occur as often among the $36$ cases as with two ordinary dice. Then both are ordinary, or one carries $1, 2, 2, 3, 3, 4$ and the other $1, 3, 4, 5, 6, 8$.
:::

George Sicherman found them, and they bear his name. If a face may also carry $0$, there are more, and not very interesting ones: subtract $1$ from every face of one die, and add $1$ to every face of the other. This moves a factor $X$.

:::recall guess
This was your plan. A search through all possible dice also ends some time. What does the factorisation tell you that such a search does not?
:::

::drills dice

:::write whole-proof proof | From objects to series, from memory
Let $\mathcal A$ be a family of objects with sizes at least $1$, finitely many of each size, with the series $A$. Show that the finite sequences of objects of $\mathcal A$ have the series $\frac1{1 - A}$. Prove also what you use about pairs and about inverses.
+++ hint
Which objects have the series $A^2$? And $A^k$?
+++ hint
Which lengths can a sequence of size $n$ have? So how far do you have to look, if you want to know the coefficient of $X^n$?
+++
*Pairs.* Let $\mathcal B$ and $\mathcal C$ have the series $B$ and $C$. A pair of size $n$ has a first object of some size $i$ from $0$ to $n$ and a second of size $n - i$. So there are $b_0c_n + b_1c_{n-1} + \dots + b_nc_0$ pairs, and this is the coefficient of $X^n$ in $BC$.

*Sequences of length $k$.* For $k = 0$ there is one, of size $0$, and the series is $1 = A^0$. A sequence of length $k + 1$ is a pair of a sequence of length $k$ and an object. By induction the sequences of length $k$ have the series $A^k$.

*All sequences.* Every object has at least the size $1$, so a sequence of length $k$ has at least the size $k$. A sequence of size $n$ has therefore at most the length $n$. So there are finitely many of size $n$, and their number is the coefficient of $X^n$ in $1 + A + \dots + A^n$. Let $S$ be the series with these coefficients.

*The inverse.* For $m \ge n$ the coefficient of $X^n$ in $1 + A + \dots + A^m$ is the same as in $S$, since $A^k$ has no terms before $X^k$. In a product the coefficient of $X^n$ depends only on the coefficients up to the place $n$. So $(1 - A)S$ has at $X^n$ the same coefficient as $(1 - A)(1 + A + \dots + A^n) = 1 - A^{n+1}$, and this is the coefficient of $1$. This holds for every $n$, and so $(1 - A)S = 1$. If also $(1 - A)T = 1$, then $T = T(1 - A)S = S$. So $S$ is the only inverse, and we may write $\frac1{1 - A}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A product of sums runs through all pairs. The exponents are added, and so the size of a pair is the sum of the two sizes.
- To find a series, say how the objects are built: either, both, any number.
- Before you string objects together, check that none of them has the size $0$.
- A denominator is a rule that computes the later coefficients from earlier ones. The equations at the first pegs say how they begin.
- If a question has become a question about products, try to factor.
- If a finite family has the polynomial $A$, then $A(1)$ is the number of its objects.
:::

## Problems

:::write heap proof | In a heap and in a row
You have enough coins of $1$ and of $2$ cents. In how many ways can you pay $n$ cents if only the number of coins of each kind matters? Give the series and the numbers. Compare with the rows of coins: for which $n$ are the two numbers equal?
+++ hint
A heap is a pair. Of what?
+++
A heap is a pair of some coins of $1$ cent and some coins of $2$ cents, possibly none. Coins of $1$ cent alone have the series $1 + X + X^2 + \dots = \frac1{1 - X}$, and coins of $2$ cents alone $1 + X^2 + X^4 + \dots = \frac1{1 - X^2}$. So the heaps have the series

$$\frac1{(1 - X)(1 - X^2)} .$$

The number of coins of $2$ cents can be $0, 1, 2, \dots$ up to $\frac n2$, and it determines the rest. So there are $\lfloor \frac n2 \rfloor + 1$ heaps, where the brackets stand for rounding down: $1, 1, 2, 2, 3, 3, \dots$ The rows are $1, 1, 2, 3, 5, 8, \dots$ They are equal for $n = 0, 1, 2$. For $n \ge 3$ each heap can be laid in a row, and a heap with a coin of each kind in more than one way. There is such a heap: one coin of $2$ cents, and the others of $1$ cent. So then there are more rows.
:::

:::write binary proof | Powers of two
Show that

$$\begin{aligned} (1 + X)&(1 + X^2)(1 + X^4) \cdots (1 + X^{2^k}) \\ &= 1 + X + X^2 + \dots + X^{2^{k+1} - 1} \end{aligned}$$

for every $k \ge 0$. In how many ways is a whole number $n \ge 0$ a sum of *different* powers of two? The sum may be empty, and then it is $0$.
+++ hint
Multiply both sides by $1 - X$. What is $(1 - X)(1 + X)$?
+++
Multiply the left side by $1 - X$. Since $(1 - X)(1 + X) = 1 - X^2$, and $(1 - X^2)(1 + X^2) = 1 - X^4$, and so on, the factors disappear one after another, and $1 - X^{2^{k+1}}$ is left. The right side multiplied by $1 - X$ gives the same. Since $1 - X$ has an inverse among the power series, the two sides are equal.

To multiply out the left side one takes from each bracket $1$ or a power $X^{2^i}$, with $i$ from $0$ to $k$. So the coefficient of $X^n$ says in how many ways $n$ is a sum of *different* numbers from $1, 2, 4, \dots, 2^k$. The right side says: every $n$ from $0$ to $2^{k+1} - 1$ in exactly one way. For a given $n \ge 0$ choose $k$ with $n < 2^{k+1}$. The powers after $2^k$ are larger than $n$ and cannot occur in a sum for $n$. So every $n \ge 0$ is such a sum in exactly one way. This is why it can be written with the digits $0$ and $1$, and only in one way, apart from zeros in front.
:::

:::write fair proof | All sums equally likely?
Now you may load the dice: each die has the faces $1$ to $6$, and the face $i$ of the first comes up with a probability $p_i$, the face $j$ of the second with a probability $q_j$, independently of each other. Can this be done in such a way that all sums from $2$ to $12$ are equally likely?
+++ hint
Which polynomial would be the product of $p_1 + p_2X + \dots + p_6X^5$ and $q_1 + q_2X + \dots + q_6X^5$?
+++ hint
A polynomial of degree $5$ with real coefficients is negative far out on one side and positive far out on the other.
+++
No. Let $P = p_1 + p_2X + \dots + p_6X^5$ and $Q = q_1 + q_2X + \dots + q_6X^5$. The sum $s$ has the probability $\sum p_iq_j$ over all $i + j = s$, and this is the coefficient of $X^{s-2}$ in $PQ$. If all eleven sums were equally likely, then

$$PQ = \tfrac1{11}(1 + X + X^2 + \dots + X^{10}) .$$

In particular $p_6q_6 = \frac1{11}$, so $p_6 \ne 0$ and $P$ has degree $5$. A real polynomial of odd degree takes values of both signs, and it is continuous. So by the intermediate value theorem it has a real zero $z$. Then $1 + z + \dots + z^{10} = 0$. Multiply by $z - 1$: $z^{11} = 1$. The only real number with this property is $z = 1$. But $1 + 1 + \dots + 1 = 11$ is not $0$.
:::
