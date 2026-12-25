---
id: ring.crt.preimage
status: draft
reading:
  - id: dev.ring.crt.pair.which-remainders-occur
    says: Which pairs of remainders occur when the two numbers are not coprime, and why.
  - id: dev.ring.crt.family.many-ideals
    says: From two conditions to any finite number of them.
  - id: dev.ring.interpolation.crt.three-theorems
    says: The same theorem for polynomials with prescribed values.
says: |-
  Let $R$ be a ring with $1$, and let $I$ and $J$ be ideals with $I + J = R$. Then there are $a \in I$ and $b \in J$ with $a + b = 1$.

  1. *Every pair occurs.* For all $r, s \in R$ the element $x = rb + sa$ satisfies $x - r \in I$ and $x - s \in J$.
  2. *Nothing is lost.* $x + (I \cap J) \mapsto (x + I,\ x + J)$ is an isomorphism of rings from $R/(I \cap J)$ to $R/I \times R/J$.

  For whole numbers: if $m$ and $n$ have no common divisor except $1$ and $-1$, the remainders modulo $m$ and $n$ can be prescribed as one likes, and
  together they say the same as one remainder modulo $mn$.
needs: 'Remainders of integers. For the general statement: ideals, and the quotient ring $R/I$. $I + J$ consists of all sums $i + j$ with
  $i \in I$ and $j \in J$. An ideal is two-sided, if nothing else is said.'
techniques:
  - name: Build one handle for each condition
    says: 'Look for an element that is $1$ for the first condition and $0$ for the second, and for one that does the opposite. All other
      solutions are put together from these two.'
  - name: Solve modulo each part
    says: 'To solve an equation modulo $15$, solve it modulo $3$ and modulo $5$. Each pair of solutions gives exactly one solution modulo
      $15$.'
  - name: Subtract the two demands
    says: 'If $I + J$ is not the whole ring, first look at $r - s$. There is a solution exactly when it lies in $I + J$.'
neighbours:
  stronger:
    items:
      - atom: ring.crt.image
        name: Any two ideals
        says: 'Without a condition on $I + J$: the pairs $(r, s)$ that occur are those with $r - s \in I + J$.'
      - atom: ring.crt.family
        name: Finitely many ideals
        says: 'It is enough that any two of them have the sum $R$.'
  weaker:
    items:
      - atom: ring.crt.bezout-formula
        name: The formula for whole numbers
        says: 'One handle for each modulus, found with the algorithm of Euclid.'
      - atom: ring.interpolation.crt
        name: Polynomials with prescribed values
        says: 'That $f$ has the value $r$ at $c$ is a condition on its remainder modulo $X - c$. The handles are the polynomials of Lagrange.'
  elsewhere:
    items:
      - atom: cat.products.binary
        name: A product of two objects
        how: a case of this
        says: 'The second statement says that $R/(I \cap J)$ with its two maps is a product of $R/I$ and $R/J$ among rings.'
  confused:
    items:
      - atom: ring.crt.false-product-any-ring
        name: '$I \cap J = IJ$'
        says: 'True for commutative rings if $I + J = R$, and false in general. The theorem speaks of the intersection.'
      - name: 'No common divisor of all three'
        says: 'For the moduli $6, 10, 15$ no prime divides all three. This is not enough. One needs it for each two of them.'
  next:
    items:
      - atom: ring.crt.family-product
        name: The product form
        says: 'For commutative rings one can write the product of the ideals in place of the intersection.'
      - atom: ring.split.product
        name: How a ring falls apart
        says: 'In $R/(I \cap J)$ the classes of $a$ and $b$ are equal to their own squares and commute with every element. An element $e$
          of this kind splits a ring into two factors, one for $e$ and one for $1 - e$.'
---

## A trick with two numbers

Think of a number from $0$ to $14$. Tell me only two things: its remainder on division by $3$, and its remainder on division by $5$.

You say: *two and one.* I say: *eleven.*

How did I do it? I calculated $10 \cdot 2 + 6 \cdot 1 = 26$ and took away $15$. This works for every number you may think of: ten times the first remainder, plus six times the second, and then take away $15$ until the result is smaller than $15$. Why ten, and why six?

Look at their remainders.

| | modulo $3$ | modulo $5$ |
| --- | --- | --- |
| $10$ | $1$ | $0$ |
| $6$ | $0$ | $1$ |

On a good wash basin there is one handle for how warm the water is and one for how much of it flows. Whoever turns the one does not disturb the other. $10$ and $6$ are such handles. With $10$ one sets the remainder modulo $3$, and modulo $5$ nothing happens. With $6$ it is the other way round. So $10r + 6s$ has the remainders of $r$ and $s$.

:::note
![fifteen]
*Every pair once.* The rows are the remainders modulo $3$, the columns those modulo $5$. The two handles are in the row $1$, column $0$ and in the row $0$, column $1$.
:::

And why can there be only one number? If two numbers have the same remainders, their difference is divisible by $3$ and by $5$, so by $15$. Among $0, \dots, 14$ this happens only if they are equal.

| What is sought | The two conditions | The two handles |
| --- | --- | --- |
| an integer | the remainders modulo $3$ and $5$ | $10$ and $6$ |
| a polynomial with rational coefficients | the values at $1$ and at $-1$ | $\tfrac12(1 + X)$ and $\tfrac12(1 - X)$ |
| a function on a set that consists of two disjoint parts | its values on each part | the function that is $1$ on the first part and $0$ on the second, and the opposite one |
| a $2 \times 2$ matrix | its first and its second column | $\begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ and $\begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ |
| an integer | the remainders modulo $8$ and $12$ | there are none |

In the fourth line the order matters: $x = rb + sa$, with the handles on the right, where $b$ is the first handle and $a$ the second. There the matrices whose first column is zero are only a left ideal. The first statement needs no more. For the last line, a number that leaves $1$ modulo $8$ is odd, and a number that $12$ divides is even.

::drills occur

## The handles are all one needs

:::claim handles | Two handles, or not every pair
Let $R$ be a ring with $1$ and let $I$ and $J$ be left ideals. These say the same:

1. $I + J = R$.
2. There is an element $b$ with $b - 1 \in I$ and $b \in J$.
3. For all $r, s \in R$ there is $x$ with $x - r \in I$ and $x - s \in J$.

If $b$ is as in 2, then $a = 1 - b$ is the other handle, and $x = rb + sa$ is as in 3.
+++
*From 1 to 2.* Write $1 = a + b$ with $a \in I$ and $b \in J$. Then $b - 1 = -a \in I$.

*From 2 to 3.* Put $a = 1 - b$. Then $a \in I$ and $a - 1 = -b \in J$. For $x = rb + sa$
$$\begin{aligned} x - r &= r(b - 1) + sa \in I, \\ x - s &= rb + s(a - 1) \in J . \end{aligned}$$

*From 3 to 1.* Take $r = 1$ and $s = 0$. There is $x$ with $x - 1 \in I$ and $x \in J$. So $1 = -(x - 1) + x$ lies in $I + J$, and with it every element $r = r \cdot 1$.
:::

So it is enough to solve *one* case, the pair $(1, 0)$. All others follow from it.

How does one find the handles for two integers $m$ and $n$? With the algorithm of Euclid. It gives $u$ and $v$ with $um + vn = 1$, if $m$ and $n$ are coprime. Then $a = um$ and $b = vn$. For $3$ and $5$ one may take $2 \cdot 3 + (-1) \cdot 5 = 1$. That gives $a = 6$ and $b = -5$, and $-5$ and $10$ are the same modulo $15$. The same equation shows why the two remainders together determine the one modulo $mn$: if $m$ and $n$ divide $z$, then $mn$ divides $umz + vnz = z$.

:::pause
Find an integer that leaves the remainder $4$ on division by $7$ and $2$ on division by $9$.
+++
From $4 \cdot 7 - 3 \cdot 9 = 1$ one gets the handles $a = 28$, which is $0$ modulo $7$ and $1$ modulo $9$, and $b = -27$, which is $1$ modulo $7$ and $0$ modulo $9$. So $4 \cdot (-27) + 2 \cdot 28 = -52$. Add $63$: the smallest positive solution is $11$.
:::

## Calculating in two columns

The second statement says more than that the pairs can be prescribed. One may also *calculate* with the pairs, because remainders respect sums and products. (The proof in full is at the end of the page.) What is $7 \cdot 8$ modulo $15$? Modulo $3$ it is $1 \cdot 2 = 2$, modulo $5$ it is $2 \cdot 3 = 6$, so $1$. The pair $(2, 1)$ belongs to $11$. And $56 = 3 \cdot 15 + 11$.

This helps where a direct calculation is long. It also helps to find all solutions of an equation.

:::claim square-one | Four roots of one
Modulo $15$ there are exactly four numbers with $x^2 = 1$, namely $1, 4, 11, 14$. More generally, let $n$ be a product of $k$ different odd primes. Then $x^2 = 1$ has exactly $2^k$ solutions modulo $n$.
+++
Modulo a prime $p$, $x^2 = 1$ says that $p$ divides $(x - 1)(x + 1)$. So $p$ divides one of the factors, and $x$ is $1$ or $-1$. For odd $p$ these are different. By the theorem, used once for each further prime, the solutions modulo $n$ correspond to the choices of $1$ or $-1$ for each prime. There are $2^k$.

For $15$ the choices $(1, 1), (1, -1), (-1, 1), (-1, -1)$ give $1, 4, 11, 14$.
:::

::drills columns

## Change the conditions

:::write what-if line
For which pairs $(r, s)$ is there an integer with the remainder $r$ modulo $8$ and $s$ modulo $12$? Guess a condition.
:::

:::claim any-ideals | Without coprimality
Let $I$ and $J$ be left ideals of a ring $R$ with $1$, and let $r, s \in R$. There is $x$ with $x - r \in I$ and $x - s \in J$ exactly when $r - s \in I + J$. If $x_0$ is one solution, all solutions are the $x_0 + z$ with $z \in I \cap J$.
+++
If $x$ is a solution, then $r - s = -(x - r) + (x - s)$ lies in $I + J$. Conversely, let $r - s = i + j$. Then $x = r - i = s + j$ is a solution.

If $x_0$ is a solution, then $x$ is one exactly when $x - x_0$ lies in $I$ and in $J$.
:::

For $8$ and $12$ the sums of multiples are the multiples of $4$. So $r$ and $s$ must have the same remainder modulo $4$, and then $x$ is determined modulo $24$.

| What if … | What one gets |
| --- | --- |
| $I + J$ is not $R$ | Exactly the pairs with $r - s \in I + J$ occur, and these are not all. |
| $I$ and $J$ are only left ideals | The first statement remains true. In the second, $R/I$ need not be a ring, so one cannot speak of an isomorphism of rings. |
| there are three moduli without a common divisor of all three | Too little. No integer leaves $0$ modulo $6$ and $1$ modulo $10$, although no prime divides $6$, $10$ and $15$. |
| infinitely many remainders are prescribed, one for each prime | In general there is no such integer, although each finite number of these conditions can be fulfilled. |

:::claim infinitely-many | Why infinitely many conditions are different
One can prescribe for each prime number $p$ a remainder, so that no integer has all of them.
+++
Write the integers in a row, $z_1, z_2, z_3, \dots$, and the primes $p_1, p_2, p_3, \dots$. Prescribe modulo $p_k$ the remainder of $z_k + 1$. Then $z_k$ violates the $k$-th condition. So no integer fulfils all of them.
:::

::drills change

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write square-row proof | A row of numbers with square divisors
Show that there are three consecutive positive integers, each divisible by the square of a prime number. Then show the same for any number of consecutive integers.
+++ hint
Which square should divide the first number, which the second?
+++ hint
If $9$ is to divide $x + 2$, what is the remainder of $x$ modulo $9$?
+++
Let $n \ge 1$, and let $p_1, \dots, p_n$ be different primes. We want $p_i^2$ to divide $x + i$. So $x$ must be $-i$ modulo $p_i^2$, for $i = 1, \dots, n$. Any two of the squares are coprime. So the theorem, used step by step, gives such an integer $x$: a number that is coprime to $p_1^2, \dots, p_{i}^2$ is coprime to their product. One may add multiples of $p_1^2 \cdots p_n^2$ until $x$ is positive.

For $n = 3$ and the squares $4, 9, 25$ in this order, the first such row is $548, 549, 550$. Indeed $548 = 4 \cdot 137$, $549 = 9 \cdot 61$ and $550 = 25 \cdot 22$. In another order there are smaller rows, for example $124, 125, 126$ with $4, 25, 9$.
:::

In the next problem, the *weights* of the solution are what is called handles here.

::problem x.ring.crt.three-moduli
