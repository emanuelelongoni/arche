---
id: dev.nt.division.linear-congruence.what-remainders-keep
title: What can one still do when only remainders are kept?
status: draft
commission: the reading "what-remainders-keep" of the inquiry "division" in docs/proposals/levels (lane numbers of docs/commissions/first-readings)
checks: dev.nt.division.linear-congruence.what-remainders-keep/checks/
mathematics: dev.nt.division.linear-congruence.what-remainders-keep/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Somebody claims that

$$4271 \cdot 386 = 1648660 .$$

One can see that this is wrong, and without multiplying. Read the digits of each number from the right, and add them with alternating signs:

$$\begin{aligned} 1 - 7 + 2 - 4 &= -8, \\ 6 - 8 + 3 &= 1, \\ 0 - 6 + 6 - 8 + 4 - 6 + 1 &= -9 . \end{aligned}$$

If the claim were true, the product of the first two results and the third result would differ by a multiple of $11$. But $-8 \cdot 1$ and $-9$ differ by $1$. So the claim is false.

There is an older test that takes the plain sums of the digits. They are $14$, $17$ and $31$. Here $14 \cdot 17 = 238$ and $31$ should differ by a multiple of $9$, and they do, because $207 = 23 \cdot 9$. This test does not find the mistake.

:::write guess line
Each number was replaced by a much smaller one, and still a product could be tested. What do $11$ and $9$ have to do with the digits? Guess in one line.
:::

## Keep the remainder

:::atom nt.division.congruence | Congruence
Let $m \ge 1$ be an integer, the *modulus*. Integers $a$ and $b$ are *congruent modulo $m$*, written $a \equiv b \pmod m$, if $m$ divides $a - b$. This is the case if and only if $a$ and $b$ leave the same remainder on division by $m$.
:::

The last sentence holds because the two remainders differ by less than $m$, and $0$ is the only multiple of $m$ that is so small. So $-8 \equiv 3 \pmod{11}$, and $14 \equiv 5 \pmod 9$. The integers that are congruent to $a$ form the *class* of $a$, written $[a]$ if it is clear which modulus is meant. There are $m$ classes, one for each of the remainders $0, 1, \dots, m - 1$. One can see them as the points of a clock [on which the line of integers is wound up][^wound].

:::aloud
$a \equiv b \pmod m$ | a is congruent to b modulo m
$[a]$ | the class of a
:::

[^wound]: ![wound]
  The integers from $0$ to $14$ on a clock with $5$ points. Numbers on one ray are congruent modulo $5$. The dark ones form the class of $3$. To keep only the class means to forget how far out a number lies.

What can one still calculate if one knows only the classes?

:::atom ring.residues.classes | Calculating with classes
Let $m \ge 1$. Classes modulo $m$ can be added and multiplied by

$$[a] + [b] = [a + b], \qquad [a] \cdot [b] = [ab] .$$

The usual rules hold: the order and the brackets do not matter, $[0]$ and $[1]$ are neutral, $[-a]$ is the opposite of $[a]$, and $[a]([b] + [c]) = [a][b] + [a][c]$.
:::

The rules are inherited from the integers. But something else has to be checked first. The class $[ab]$ was made from the members $a$ and $b$. Somebody else may take the members $a + mk$ and $b + ml$. They get

$$(a + mk)(b + ml) = ab + m(al + kb + mkl) ,$$

and this is in the same class. For sums it is clear. So in a calculation with sums, differences and products every number may be replaced by a congruent one, at any time.

:::pause
Somebody thinks of an integer and shows you only its point on the clock with $15$ points. Can you say whether the integer is even? And if they show its point on the clock with $10$ points?
+++
On the clock with $15$ points you cannot, because $1$ and $16$ are the same point. On the clock with $10$ points you can: adding a multiple of $10$ to an even number gives an even number, and the same holds for odd numbers.

A question about numbers becomes a question about classes only if [all members of a class give the same answer][^new].
:::

[^new]: *A new object.* A class is not one of its members, and also not the remainder. Whoever defines something on classes with the help of a member must show that the member does not matter. For the integers one line is enough. For groups, which a later page treats, [this can fail](/read/dev.grp.cosets.normal-subgroups.blocks-that-multiply).

Now the tests explain themselves. The number $4271$ is $4 \cdot 10^3 + 2 \cdot 10^2 + 7 \cdot 10 + 1$. As $10 \equiv -1 \pmod{11}$, we may replace each $10$ by $-1$. What remains is the alternating sum. And $10 \equiv 1 \pmod 9$, so modulo $9$ the plain sum remains.

:::pause
The correct product is $1648606$. The last two digits had been exchanged. Why does the test modulo $11$ find every exchange of two different neighbouring digits of the result, and the test modulo $9$ none?
+++
The plain sum does not see the order of the digits. In the alternating sum let $u$ and $v$ be the neighbours. The part $u - v$ becomes $v - u$, or the other way round. So the sum changes by $2(u - v)$, up to the sign. The correct result passed the test. The change is not a multiple of $11$, because $11$ is prime and $u - v$ lies between $-9$ and $9$ and is not $0$.
:::

:::recall guess
This was your guess about $11$ and $9$.
:::

::drills kept

## Equations without a solution

An equation between integers stays true if one passes to classes. So if it is impossible modulo one single $m$, it is impossible.

Is $2027$ a sum of two squares? The square of an even number is a multiple of $4$, and $(2k + 1)^2 = 4(k^2 + k) + 1$. So modulo $4$ a square is $0$ or $1$, and a sum of two squares is $0$, $1$ or $2$. But $2027 = 4 \cdot 506 + 3$. So it is not a sum of two squares, and the same holds for every number with the remainder $3$. All these numbers are settled at once, and nobody had to try a single square.

:::pause no
The number $21$ has the remainder $1$ modulo $4$. Does it follow that $21$ is a sum of two squares?
+++
No. If one square is $0$, $1$, $4$, $9$ or $16$, the other must be $21$, $20$, $17$, $12$ or $5$, and none of these is a square. The remainder can show that something is impossible. [It does not show that something exists][^three].
:::

[^three]: *Another modulus shows it.* Modulo $3$ a square is $0$ or $1$. So a sum of two squares is a multiple of $3$ only if both numbers are multiples of $3$, and then it is a multiple of $9$. But $21$ is a multiple of $3$ and not of $9$.

::drills squares

## Dividing

So far everything went well. But $2 \cdot 1 \equiv 2 \cdot 4 \pmod 6$, although $1 \not\equiv 4$. One may not cancel the $2$. Let us look at one example as a whole.

:::pause
Multiply each of the $15$ classes modulo $15$ by $6$. Which classes are reached, and how often?
+++
For $x = 0, 1, 2, 3, 4$ we get $0, 6, 12, 3, 9$, and then it starts again. So $0, 3, 6, 9, 12$ are reached, and [each of them three times][^six].
:::

[^six]: ![six]
  An arrow leads from $x$ to $6x$ modulo $15$. The dark points are reached. Each of them stays where it is, and two others come to it: $1$ and $11$ go to $6$, and so does $6$ itself.

Three times each cannot be an accident. When do $x$ and $y$ go to the same point? When $15$ divides $6(x - y)$, so when $5$ divides $2(x - y)$, so when $5$ divides $x - y$. Such points are $5$ steps apart, and there are three of them on the clock.

:::atom nt.division.cancel | Dividing a congruence
Let $m \ge 1$, let $a, b, c$ be integers, and let $d = \gcd(c, m)$. Then

$$ca \equiv cb \pmod m \quad\Longleftrightarrow\quad a \equiv b \pmod{\tfrac md} .$$
:::

The proof is the same as for $6$ and $15$. Write $c = dc'$ and $m = dm'$. Then $m$ divides $c(a - b)$ if and only if $m'$ divides $c'(a - b)$. There are integers $x$ and $y$ [with][^bezout] $cx + my = d$. So $c'x + m'y = 1$, and $c'$ and $m'$ are coprime. If a number divides a product and is coprime to one factor, it divides the other. This is Euclid's lemma. So if $m'$ divides $c'(a - b)$, it divides $a - b$. The converse is clear.

[^bezout]: This is [the main result about steps to the left and to the right](/read/dev.nt.division.linear-equation.reached-from-two): the numbers $cx + my$ with integers $x$ and $y$ are exactly the multiples of $\gcd(c, m)$.

And which points are reached? That $cx \equiv b \pmod m$ means that $cx + my = b$ for some integer $y$. This is an equation that we know.

:::atom nt.division.linear-congruence | How many solutions?
Let $m \ge 1$, let $b$ and $c$ be integers, and let $d = \gcd(c, m)$. The congruence $cx \equiv b \pmod m$ has a solution if and only if $d$ divides $b$. In this case its solutions form exactly [$d$ classes modulo $m$][^fibres]. If $x$ is a solution, they are the classes of $x + k\frac md$ for $k = 0, 1, \dots, d - 1$.
:::

For by the last theorem the solutions are exactly the numbers $x + k\frac md$ with an integer $k$. After $d$ steps one has gone once round the clock, and the classes repeat.

[^fibres]: *Everywhere the same number.* Each point is reached by $d$ arrows or by none. For readers who know groups: this is so for every homomorphism from a finite group, and the reason is that [cosets have equally many elements](/read/dev.grp.cosets.lagrange.equal-cosets).

So one knows how many classes of solutions there are before one has found any of them.

### Nobody twice, so everybody once

Let $c$ and $m$ be coprime. Then $d = 1$, and multiplying by $c$ sends no two points of the clock to the same point. There are $m$ arrows and $m$ points, and no point is reached twice. So every point is reached, and also the point $1$.

Stop for a moment. We have an $x$ with $cx \equiv 1$, so $cx + my = 1$ for some $y$. Euclid's algorithm *constructs* such numbers. Here we have only counted, and [we know that they exist][^circle].

[^circle]: *Another way round.* The counting needs only Euclid's lemma. We had taken it from $cx + my = 1$, but it also follows from [unique factorisation](/read/dev.nt.division.exponents.one-factorisation), which has a proof by subtraction. So one can come to $cx + my = 1$ without Euclid's algorithm. Counting does not say which $x$ it is, and the algorithm does.

:::pause
On the line of all integers multiplying by $2$ also sends no two numbers to the same number. But $1$ is not reached. Which step of the argument fails there?
+++
The step from "nobody twice" to "everybody once". It compares two finite numbers, $m$ arrows and $m$ points. For an infinite set it can fail.
:::

A class $[x]$ with $[c][x] = [1]$ is called the *inverse* of $[c]$. It exists if and only if $c$ and $m$ are coprime, and there is only one. To divide by $[c]$ means to multiply by this inverse. For example Euclid's algorithm for $100$ and $7$ gives $7 \cdot 43 = 301 \equiv 1 \pmod{100}$. So $7x \equiv 5 \pmod{100}$ has the solution $x \equiv 43 \cdot 5 = 215 \equiv 15$, and indeed $7 \cdot 15 = 105$.

A prime number is coprime to every integer that it does not divide. So if the modulus is a prime number, every class except $[0]$ has an inverse. On such a clock one can add, subtract, multiply, and divide by everything except $[0]$, as with fractions.

::drills dividing

::live nt-division/clock

## Two clocks at once

A Chinese book that is more than $1500$ years old asks: *there are things whose number is unknown. Counted by threes, two are left over. Counted by fives, three are left over. Counted by sevens, two are left over. How many things are there?*

Begin with the first two. The number is $2 + 3t$, and modulo $5$ it should be $3$. So $3t \equiv 1 \pmod 5$. As $3$ and $5$ are coprime, there is exactly one class of solutions, $t \equiv 2$. This gives $8$, and all numbers $8 + 15s$. The two conditions [have become one][^grid], modulo $15$.

[^grid]: ![grid]
  The numbers from $0$ to $14$, sorted by their remainders modulo $3$ and modulo $5$. Each place is taken once. The row and the column that are asked for meet in $8$.

Now $8 + 15s \equiv 2 \pmod 7$. As $15 \equiv 1$ and $8 \equiv 1$, this says $1 + s \equiv 2$, so $s \equiv 1$. The answer is $23$, or $23$ plus a positive multiple of $105$. For any other remainders the same steps would have worked.

:::atom grp.products.crt-congruences | The Chinese remainder theorem
Let $m_1, \dots, m_r \ge 1$ be integers, any two of them coprime, and let $M = m_1 m_2 \cdots m_r$. For all integers $a_1, \dots, a_r$ there is an integer $x$ with

$$x \equiv a_1 \pmod{m_1}, \quad \dots, \quad x \equiv a_r \pmod{m_r} ,$$

and the solutions are exactly the members of one class modulo $M$.
:::

The proof goes on as in the example. Let the first $r - 1$ conditions have become one, $x = x' + M't$ with $M' = m_1 \cdots m_{r-1}$. Then the last condition is $M't \equiv a_r - x' \pmod{m_r}$. A prime that divides $M'$ divides one of its factors, so it does not divide $m_r$. So $M'$ and $m_r$ are coprime, there is a solution $t$, and it is unique modulo $m_r$. That means that $x$ is unique modulo $M' m_r = M$.

If the moduli are not coprime, the conditions can contradict each other. No number is $1$ modulo $4$ and $2$ modulo $6$, because the first makes it odd and the second even. [Two wheels that turn together](/read/dev.grp.products.crt.two-wheels) show which pairs of remainders then occur.

::live nt-division/two-clocks

The theorem is more than a way to solve puzzles. As $3$ and $5$ divide $15$, the class modulo $15$ determines the two others, and by the theorem they determine it. Sums and products can be calculated on each clock separately. So the clock with $15$ points and the pair of clocks with $3$ and $5$ points [are two pictures of one thing][^pieces], for adding and for multiplying.

[^pieces]: *Large numbers in small pieces.* A computer can calculate with a large number by its remainders modulo several coprime numbers, each on a clock of its own, and put the result together only at the end. If the result is known to lie between $0$ and $M - 1$, nothing is lost.

:::pause
Look once more at the arrows from $x$ to $6x$ on the clock with $15$ points. What is $6$ on the clock with $3$ points, and what on the clock with $5$? Why does each point that is reached stay where it is?
+++
On the clock with $3$ points $6$ is $0$, and on the clock with $5$ points it is $1$. So multiplying by $6$ sets the first remainder to $0$ and does not touch the second. Take three points with the same remainder modulo $5$. They have different remainders modulo $3$, and [all go to the one][^drop] whose remainder modulo $3$ is $0$. This one goes to itself.
:::

[^drop]: ![drop]
  The same arrows, with the numbers sorted by their two remainders. All numbers of a column go to its lowest one.

::drills clocks

## One operation is missing

We have added, subtracted, multiplied and divided. What about powers? In $a^4 = a \cdot a \cdot a \cdot a$ the base may be replaced by a congruent number. The exponent may not. We have $1 \equiv 4 \pmod 3$, but $2^1 = 2$ and $2^4 = 16 \equiv 1 \pmod 3$. The exponent is not a point of this clock, because it counts factors. If the base is coprime to the modulus, it lives on another clock, and the next question is how many points that one has.

:::write whole-proof proof | The number of solutions, with nothing in front of you
Let $m \ge 1$, let $b$ and $c$ be integers, and let $d = \gcd(c, m)$. Show that $cx \equiv b \pmod m$ has a solution if and only if $d$ divides $b$, and that the solutions then form exactly $d$ classes modulo $m$. You may use that the numbers $cx + my$ with integers $x$ and $y$ are exactly the multiples of $d$, and that a number that divides a product and is coprime to one factor divides the other.
+++ hint
Write the congruence as an equation with a second unknown.
+++ hint
Let $x_0$ be a solution. For which $x$ is $c(x - x_0)$ divisible by $m$? Divide both $c$ and $m$ by $d$.
+++
The congruence $cx \equiv b \pmod m$ holds if and only if $cx + my = b$ for some integer $y$. So there is a solution if and only if $b$ is one of the numbers $cx + my$, and these are the multiples of $d$.

Let $x_0$ be a solution. Then $x$ is a solution if and only if $m$ divides $c(x - x_0)$. Put $c = dc'$ and $m = dm'$. Dividing by $d$, we see that $x$ is a solution if and only if $m'$ divides $c'(x - x_0)$. From $d = cu + mv$ follows $1 = c'u + m'v$, so $c'$ and $m'$ are coprime. So $x$ is a solution if and only if $m'$ divides $x - x_0$.

So the solutions are the numbers $x_0 + km'$ with an integer $k$. Two of them, for $k$ and $l$, are congruent modulo $m = dm'$ if and only if $d$ divides $k - l$. So there are exactly as many classes as remainders modulo $d$, and that is $d$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To forget something on purpose is a method. What still can be calculated afterwards is easier, and often enough.
- What is defined with the help of a member must not depend on the member.
- One modulus can show that an equation has no solution. But a solution modulo $m$ need not come from a solution in integers.
- Multiplying by $c$ reaches some points of the clock $\gcd(c, m)$ times each, and the others not at all.
- On a finite clock "nobody twice" is the same as "everybody once".
- Coprime moduli do not know of each other. So one large question becomes several small ones.
:::

## Problems

:::write three-tests proof | Three tests in one
The number $2\,027\,025$ is divisible by $7$, by $11$ and by $13$, and one can see this at a glance. Cut a number into blocks of three digits, from the right, and take the alternating sum of the blocks: here $25 - 27 + 2 = 0$. Show that a positive integer and the alternating sum of its blocks have the same remainder modulo $7$, modulo $11$ and modulo $13$.
+++ hint
What is $7 \cdot 11 \cdot 13$?
+++
We have $7 \cdot 11 \cdot 13 = 1001$, so $1000 \equiv -1 \pmod{1001}$. A number with the blocks $B_0, B_1, B_2, \dots$, taken from the right, is $B_0 + 1000 B_1 + 1000^2 B_2 + \cdots$. This is congruent to $B_0 - B_1 + B_2 - \cdots$ modulo $1001$. The difference is a multiple of $1001$, so also of $7$, of $11$ and of $13$.
:::

:::write three-squares proof | When three squares are not enough
Show that a number with the remainder $7$ on division by $8$ is not a sum of three squares of integers. Examples are $7$, $15$, $23$ and $2031$.
+++ hint
Which remainders can a square have modulo $8$?
+++
An even number is $2k$, and $(2k)^2 = 4k^2$ is $0$ or $4$ modulo $8$. An odd number is $2k + 1$, and $(2k + 1)^2 = 4k(k + 1) + 1$. One of $k$ and $k + 1$ is even, so this is $1$ modulo $8$.

So each of the three squares is $0$, $1$ or $4$. If the sum is odd, one or three of them are $1$. Three times $1$ gives $3$. One $1$ and two of the numbers $0$ and $4$ give $1$ or $5$ modulo $8$. So the remainder $7$ does not occur.
:::

::problem x.nt.division.endings
