---
id: ring.residues.classes
status: draft
reading:
  - id: dev.nt.division.linear-congruence.what-remainders-keep
    says: What one can still calculate when only remainders are kept, and how many solutions $cx \equiv b$ has.
  - id: dev.nt.digits.expansion.digits-to-the-left
    says: What happens if one keeps the remainders modulo $10$, $100$, $1000$ and so on, all at once.
says: |-
  Let $n \ge 1$ be an integer. Two integers are in the same *class modulo* $n$ if $n$ divides their difference. The class of
  $a$ is written $[a]$, and the set of all classes $\mathbb{Z}/n$. Each class contains exactly one of the numbers
  $0, 1, \dots, n - 1$, so there are $n$ classes. With
  $$[a] + [b] = [a + b], \quad [a]\,[b] = [ab]$$
  they form a commutative ring with identity $[1]$.
needs: 'Division with remainder: for $n \ge 1$ every integer is $qn + r$ for exactly one integer $q$ and exactly one $r$ among
  $0, \dots, n - 1$. A *commutative ring* is a set in which one can add, subtract and multiply by the usual rules, with
  elements $0$ and $1$.'
techniques:
  - name: Take the easiest member
    says: 'In sums, differences and products replace each number by the member of its class with which you like best to
      calculate. It is often a small negative one.'
  - atom: tech.check-well-definedness
    name: Take another member and compare
    says: 'A rule for classes that uses a member needs a check: does every other member of the class give the same result?'
  - atom: tech.work-in-a-quotient
    name: Look modulo one number
    says: 'If a polynomial equation with integer coefficients has no solution in $\mathbb{Z}/n$ for even a single $n \ge 1$, it has none in the
      integers.'
neighbours:
  same:
    items:
      - atom: nt.division.congruence
        name: Congruence of integers
        says: '$a \equiv b \pmod n$ and $[a] = [b]$ say the same. The first speaks of two integers, the second of one class.'
      - name: Calculating with remainders
        says: 'On the numbers $0, \dots, n - 1$ take the remainder after each sum and each product. This is the same ring,
          each class called by its remainder.'
  stronger:
    items:
      - atom: ring.quotient.ring
        name: The quotient of any ring by an ideal
        says: 'In place of the multiples of $n$ any ideal is set equal to zero. In general there is no such
          thing as the remainder.'
  weaker:
    items:
      - atom: ring.residues.prime-field
        name: Modulo a prime number
        says: 'Exactly then $\mathbb{Z}/n$ is a field: $[1] \ne [0]$, and every class except $[0]$ has an inverse.'
  elsewhere:
    items:
      - atom: grp.zoo.eg-roots-of-unity
        name: The complex numbers with $z^n = 1$
        how: carried over by $[k] \mapsto \zeta^k$, for the addition
        says: 'Here $\zeta$ is the first of these numbers that one meets on the circle after $1$, going anticlockwise, and
          $\zeta = 1$ if $n = 1$. Adding classes becomes multiplying numbers.'
      - atom: grp.actions.torsor
        name: The days of the week
        how: '$\mathbb{Z}/7$ moves them'
        says: 'One can add a class to a weekday: three days after Friday comes Monday. Two weekdays cannot be added before
          somebody has said which one is $0$.'
  confused:
    items:
      - name: The remainder that a programming language gives
        says: 'For $-7$ and $3$ the sign `%` gives $-1$ in C and Java, and $2$ in Python. These are two members of one class.'
      - name: The field with four elements
        says: 'There is [a field with four elements](/atom/fld.power.one-field), and it is not $\mathbb{Z}/4$. In $\mathbb{Z}/4$ we have $[2]\,[2] = [0]$,
          and in a field a product is $0$ only if one of the factors is.'
  next:
    items:
      - atom: ring.crt.preimage
        name: Two moduli at once
        says: 'If $m$ and $n$ are coprime, a class modulo $mn$ is the same as a class modulo $m$ together with one modulo $n$.'
      - atom: grp.zoo.units-mod-n
        name: The classes that have an inverse
        says: They form a group under multiplication.
      - atom: ring.residues.tower
        name: All powers of a prime at once
        says: 'A class modulo each of $p, p^2, p^3, \dots$, each one fitting the one before: this is a $p$-adic integer.'
---

## How far is it from C to G?

On a piano the names of the keys repeat after twelve keys, if one counts the white and the black ones alike. Two keys that are twelve apart sound so much alike that both are called C, or both G. Think of a keyboard that goes on for ever at both ends.

How many keys is it from C to G?

:::note
![keys-c-g]
*Two ways.* From a C the next G above is seven keys away, and the next G below five keys.
:::

Seven, says one. Five down, says another. Or nineteen up, if one passes the first G and goes on to the second. Nobody is wrong. Whoever knows only the names of the two keys cannot tell these ways apart. The numbers $7$, $-5$ and $19$ differ by multiples of $12$.

But let us calculate, as if we did not mind. Go the way from C to G, and from there the same way again, five times in all. With seven keys up each time one comes to $5 \cdot 7 = 35$. With five keys down one comes to $5 \cdot (-5) = -25$. Now $35$ and $-25$ differ by $60$, which is $5 \cdot 12$. So both arrive at a key of the same name. It is a B, eleven keys above a C.

It does not even matter whether one goes this way $5$ times or $17$ times. The $12$ additional times move one by $12 \cdot 7$ keys, and this does not change the name.

So the way from C to G is not one integer. It is the whole set $\{\dots, -17, -5, 7, 19, \dots\}$. Such a set is a *class*, here modulo $12$, and $7$ and $-5$ are two names for it. Classes can be added: one way after another. And they can be multiplied, as we have just done: $[5]\,[7] = [35] = [11]$.

| What is counted | It counts as the same if the difference is a multiple of | What remains |
| --- | --- | --- |
| keys from one key to another | $12$ | how the name changes |
| any integer $\ge 0$, written in the usual way | $1000$ | the last three digits, with zeros in front if there are fewer |
| days from today on | $7$ | the weekday |
| any integer | $2$ | even or odd |
| the integer $k$ in $i^k$, where $i^2 = -1$ | $4$ | one of the values $1, i, -1, -i$ |
| an integer in a computer cell with $32$ places for $0$ or $1$ | $2^{32}$ | what is in the cell |
| an angle in degrees, any real number | $360$ | a direction |

In each line one can add. In the last line one cannot multiply. The angles $0$ and $360$ are the same direction, but $\tfrac12 \cdot 0 = 0$ and $\tfrac12 \cdot 360 = 180$ are not. For integers this never happens, and we shall see why.

:::note
*The machine need not know.* A cell full of ones can mean $2^{32} - 1$ or $-1$. As long as it keeps only the last $32$ places, a processor can add and multiply in the same way for both readings. To say which of two numbers is larger, or to divide with remainder, it must be told which reading is meant.
:::

## What one can do with it

**Take the easiest member.** In a calculation with sums, differences and products every number may be replaced by another one of its class, at each step. For if $a' = a + kn$ and $b' = b + ln$, then

$$\begin{aligned} a' + b' &= a + b + (k + l)\,n, \\ a'b' &= ab + (al + kb + kln)\,n . \end{aligned}$$

What are the last three digits of $7^{100}$? We have $7^4 = 2401$. Now $2401^5 = (1 + 2400)^5$ is $1 + 5 \cdot 2400$ plus multiples of $2400^2$. The number $5 \cdot 2400 = 12000$ is a multiple of $1000$, and so is $2400^2$. So $[7]^{20} = [1]$ modulo $1000$, and $[7]^{100} = [1]^5 = [1]$. The number $7^{100}$ has $85$ digits, and the last three are $001$.

**Show that something is impossible.** Take a polynomial equation with integer coefficients, in one unknown or in several. If it has a solution in integers, the classes of the solution solve it in $\mathbb{Z}/n$ for every $n$. There one has only finitely many cases to try. In this way one finds [numbers that are not sums of two squares](/read/dev.nt.division.linear-congruence.what-remainders-keep).

:::pause
Go up from a C by four keys, and do this $2027$ times. How many keys above a C is the key that you reach, if you name a number from $0$ to $11$?
+++
Three times four is twelve. So after $2025 = 3 \cdot 675$ times one is at a C again. Two times are left, and they lead $8$ keys further. The answer is $8$.
:::

::drills easiest

## Why this is the right definition

We want to put the integers into classes, and to be able to add the classes. That is all we ask. How many ways are there?

:::claim only-these | There are no other ways
Let $\sim$ be an equivalence relation on $\mathbb{Z}$ such that $a \sim a'$ and $b \sim b'$ always imply $a + b \sim a' + b'$. Then there is exactly one integer $n \ge 0$ such that $a \sim b$ holds exactly when $a - b$ is a multiple of $n$. And then $ab \sim a'b'$ holds too, although nobody asked for it.
+++
*The class of $0$ knows everything.* Let $I$ be the class of $0$. If $a \sim b$, add $-b \sim -b$: this gives $a - b \sim 0$. If $a - b \sim 0$, add $b \sim b$: this gives $a \sim b$. So $a \sim b$ says that $a - b \in I$.

*What $I$ looks like.* $I$ contains $0$ and the sum of any two of its elements. If $a \sim 0$, add $-a \sim -a$: then $0 \sim -a$. So $I$ also contains the negatives of its elements. If $I$ contains only $0$, take $n = 0$. Otherwise there is a positive number in $I$. Let $n$ be the smallest one. All multiples of $n$ lie in $I$. Conversely let $x \in I$, and write $x = qn + r$ with $0 \le r < n$. Then $r = x - qn$ lies in $I$, and it is smaller than $n$, so $r = 0$. So $I$ consists of the multiples of $n$.

*Only one $n$.* Different $n \ge 0$ have different sets of multiples: the smallest positive multiple of $n \ge 1$ is $n$, and $0$ has none.

*Products.* If $a - a'$ and $b - b'$ are multiples of $n$, then so is $ab - a'b' = (a - a')\,b + a'\,(b - b')$.
:::

For $n = 0$ no two integers are put together. For $n \ge 1$ we get the rings $\mathbb{Z}/n$, and for $n = 1$ all integers are together.

The product is free because a multiple of an integer is a repeated sum. With the angles above it is not free: half an angle is no repeated sum. In [other rings][^rings] one must ask for it.

[^rings]: This leads to [quotient rings](/atom/ring.quotient.ring). There the role of the multiples of $n$ is played by an *ideal*.

::drills rules

## What the classes have lost

From C it is $[7]$ to G and $[5]$ to F. Which of the two is more? Read as $7$ and $5$ the first one, and read as $-5$ and $5$ the second one. One might still hope to put the classes into *some* order that fits the addition. It cannot be done, not even for a single pair.

:::claim no-order | No order fits
Let $n \ge 1$, and let $<$ be a relation on $\mathbb{Z}/n$ such that $x < x$ never holds, $x < y$ and $y < z$ imply $x < z$, and $x < y$ implies $x + z < y + z$. Then $x < y$ does not hold for any $x$ and $y$.
+++
Suppose that $x < y$, and let $d = y - x$. Then $x < x + d$. Add $d$ to both sides, again and again:
$$x < x + d < x + 2d < \dots < x + nd .$$
But $nd = 0$ in $\mathbb{Z}/n$. So $x < x$, which never holds.
:::

One goes round and comes back. We call the classes by the names $0, \dots, n - 1$. But for $n \ge 2$ there is no copy of $\mathbb{Z}/n$ inside the integers that keeps the addition, whatever names one takes.

:::claim no-way-back | From two classes on, no choice of members respects sums
Let $n \ge 1$, and let $f$ be a map from $\mathbb{Z}/n$ to $\mathbb{Z}$ with $f(x + y) = f(x) + f(y)$ for all $x$ and $y$. Then $f(x) = 0$ for all $x$. So if $n \ge 2$, one cannot choose a member in each class such that the member chosen for a sum is always the sum of the chosen members.
+++
From $f(0) = f(0) + f(0)$ follows $f(0) = 0$. Now $n f(x) = f(nx) = f(0) = 0$, and so $f(x) = 0$.

A choice of members that respects sums would be such an $f$. Then $0$ would be the member chosen in $[1]$. But $n \ge 2$ does not divide $1$.
:::

So whoever adds with the remainders $0, \dots, n - 1$, where $n \ge 2$, must sometimes take away $n$, and no cleverer choice of names avoids such corrections.

| What if … | What one gets |
| --- | --- |
| $n = 1$ | One class only, and $[0] = [1]$. It is a ring, but no field. |
| $n = 0$ | Each integer is alone in its class. This is $\mathbb{Z}$ again. |
| one puts $a$ and $b$ together when $a^2$ and $b^2$ have the same last digit | Classes can be multiplied, but not added. For example, $1$ and $9$ are together, but $1 + 1$ and $1 + 9$ are not. |
| one wants powers with classes as exponents | Modulo $10$ the exponents $0$ and $10$ are together, but $2^0 = 1$ and $2^{10} = 1024$ are not. |
| one wants to halve the class of an even number | Modulo $10$ the numbers $2$ and $12$ are together, but their halves $1$ and $6$ are not. They are together modulo $5$. |

## Dividing

If one goes the way from C to G again and again, does one ever come to the key next to C, one key up? Seven times are enough, since $7 \cdot 7 = 49 = 4 \cdot 12 + 1$. So $[7]\,[7] = [1]$, and the class $[7]$ is its own inverse. With steps of two keys one never gets there, because $2k$ and $12$ are even. And with steps of four keys one is back at C after three of them: $[4]\,[3] = [0]$.

In general let $g$ be the greatest common divisor of $c$ and $n$. If $g = 1$, there are [integers $u$ and $v$ with $cu + nv = 1$](/atom/nt.division.euclid), and $[u]$ is the inverse of $[c]$. If $g > 1$, then $[c]\,[\tfrac ng] = [\tfrac cg \cdot n] = [0]$, although $[\tfrac ng] \ne [0]$. Then $[c]$ has no inverse $[u]$, since multiplying $[c]\,[\tfrac ng] = [0]$ by it would give $[\tfrac ng] = [0]$.

:::note
![ones-and-zeros]
*Where a product is $1$ or $0$.* The classes other than $[0]$, modulo $5$ and modulo $6$. Each row contains a $1$ or a $0$, and no row contains both.
:::

If there are inverses, there are fractions.

:::claim fractions | Classes of fractions
Let $n \ge 1$, and let $a, b$ be integers, $b \ne 0$, with $b$ and $n$ coprime. Give the fraction $\tfrac ab$ the class $[a]\,[b]^{-1}$ in $\mathbb{Z}/n$. This class depends only on the value of the fraction, as long as the denominator is coprime to $n$. And it respects sums and products of such fractions.
+++
Let $\tfrac ab = \tfrac cd$, with $b$ and $d$ coprime to $n$. Then $ad = cb$, so $[a]\,[d] = [c]\,[b]$. Multiply by $[b]^{-1}[d]^{-1}$. This gives $[a]\,[b]^{-1} = [c]\,[d]^{-1}$.

Now let $\tfrac ab$ and $\tfrac cd$ be any two such fractions. Then $bd$ is coprime to $n$, and $[bd]^{-1} = [b]^{-1}[d]^{-1}$. So
$$\begin{aligned} [ad + cb]\,[bd]^{-1} &= [a]\,[b]^{-1} + [c]\,[d]^{-1}, \\ [ac]\,[bd]^{-1} &= [a]\,[b]^{-1} \cdot [c]\,[d]^{-1} . \end{aligned}$$
:::

Let us try it modulo $1000$. There $\tfrac17$ is $[143]$, because $7 \cdot 143 = 1001$, and $\tfrac13$ is $[667]$, because $3 \cdot 667 = 2001$. So $\tfrac17 + \tfrac13$ should be $[143 + 667] = [810]$. Indeed $\tfrac17 + \tfrac13 = \tfrac{10}{21}$, and $21 \cdot 810 = 17010$ is in the class of $10$.

::drills dividing

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write harmonic-sum proof | A numerator that one can foresee
We have $1 + \tfrac12 + \tfrac13 + \tfrac14 = \tfrac{25}{12}$, and $25$ is divisible by $5$. Let $p$ be an odd prime number, and write $1 + \tfrac12 + \tfrac13 + \dots + \tfrac{1}{p - 1}$ as a fraction $\tfrac ab$ with integers $a$ and $b$. Show that $p$ divides $a$.
+++ hint
First take a denominator that is not divisible by $p$. What is the class of the sum modulo $p$?
+++ hint
Which classes are $[1]^{-1}, [2]^{-1}, \dots, [p - 1]^{-1}$?
+++
None of the denominators $1, \dots, p - 1$ is divisible by the prime $p$. So all the fractions have a class in $\mathbb{Z}/p$, and the class of the sum is
$$[1]^{-1} + [2]^{-1} + \dots + [p - 1]^{-1} .$$
Each class other than $[0]$ has an inverse, which is not $[0]$ either, and it is the inverse of its inverse. So the inverses are the same classes $[1], \dots, [p - 1]$ in another order. Their sum is the class of $1 + 2 + \dots + (p - 1) = p \cdot \tfrac{p - 1}{2}$. As $p$ is odd, $\tfrac{p-1}{2}$ is an integer, so this class is $[0]$.

Now let $\tfrac cd$ be the sum with $d = 1 \cdot 2 \cdots (p - 1)$. Then $[c]\,[d]^{-1} = [0]$, so $[c] = [0]$, and $p$ divides $c$. If $\tfrac ab$ is any way to write the sum, then $ad = cb$. So $p$ divides $ad$. A prime that divides a product [divides one of the factors](/atom/nt.division.coprime-divisor). It divides none of $1, \dots, p - 1$, so it does not divide their product $d$. So it divides $a$.
:::

::problem x.nt.division.endings
