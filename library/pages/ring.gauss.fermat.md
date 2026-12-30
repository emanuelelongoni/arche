---
id: ring.gauss.fermat
status: draft
reading:
  - id: dev.nt.squares.descent.times-one-hundred-and-thirty
    says: How one gets from a multiple of a prime to the prime itself, step by step.
  - id: dev.nt.whole.gaussian-table.when-i-is-admitted
    says: Which primes fall apart when $i$ is admitted, and what this says about sums of two squares.
  - id: dev.nt.squares.which.three-comes-twice
    says: What follows for all other numbers.
  - id: dev.nt.squares.ways.twenty-four-points
    says: In how many ways a number is a sum of two squares.
says: |-
  An odd prime $p$ is a sum of two squares of integers exactly if it leaves the remainder $1$ on division by $4$.
needs: 'Calculating with remainders. For most of the proofs also that for a prime $p\equiv1$ modulo $4$ there is an integer $a$ such that $p$ divides $a^2+1$.'
techniques:
  - name: Multiply two sums
    atom: nt.squares.brahmagupta
    says: 'Wherever sums of two squares are multiplied or divided. $a^2+b^2$ is the square of a length and also a determinant, and both can be multiplied.'
  - name: Make the multiple smaller
    atom: ring.gauss.fermat.proof-descent-on-the-multiple
    says: 'If a multiple of a prime has a property that you want for the prime, multiply by the smallest remainders and cancel.'
  - name: Find a small solution of a congruence
    atom: nt.squares.thue
    says: 'For $x\equiv ay$ modulo $n$ there is always a solution with $x^2,y^2\le n$ in which not both numbers are $0$. Then an expression in $x$ and $y$ that is divisible by $n$ can be only a few multiples.'
  - name: Show that a number is odd
    atom: ring.gauss.fermat.proof-three-involutions
    says: 'If a finite set has an odd number of elements, every map of the set that is its own inverse fixes something. Use it when you want to know that something exists, and need not know where.'
neighbours:
  same:
    items:
      - name: The prime falls apart
        says: 'In the ring $\mathbb Z[i]$ one has $x^2+y^2=(x+yi)(x-yi)$. So an odd prime is a sum of two squares exactly if it is not prime there.'
      - name: Minus one is a square
        atom: nt.reciprocity.minus-one
        says: 'For an odd prime $p$ there is an $a$ with $a^2\equiv-1$ modulo $p$ exactly if $p\equiv1$ modulo $4$.'
  stronger:
    items:
      - atom: nt.squares.which
        name: All positive integers
        says: 'A number is a sum of two squares exactly if each prime that is $3$ modulo $4$ occurs in it an even number of times.'
      - atom: nt.q-series.two-squares
        name: The number of ways
        says: 'For an odd prime there are $8$ ways or none, if order and signs count. For any $n$ one counts the divisors with signs.'
  weaker:
    items:
      - name: No prime with the remainder $3$
        says: 'This half needs only the squares modulo $4$. It holds for all numbers, prime or not.'
  elsewhere:
    items:
      - atom: nt.squares.form-two
        name: The form $x^2+2y^2$
        how: only alike
        says: 'Here the odd primes are those with the remainder $1$ or $3$ modulo $8$. The descent and the small pair both work.'
      - atom: nt.squares.form-three
        name: The form $x^2+3y^2$
        how: only alike
        says: 'Here they are $3$ and the primes with the remainder $1$ modulo $3$. In the descent one bad case has to be looked at.'
      - atom: nt.squares.four-squares
        name: Four squares
        how: only alike
        says: 'Every prime is a sum of four squares. The descent is nearly the same, with a longer rule for products and one bad case to exclude.'
  confused:
    items:
      - name: Every number with the remainder $1$
        says: '$21$ and $33$ leave the remainder $1$ and are not sums of two squares. The theorem is about primes.'
      - atom: nt.squares.false-root-gives-form
        name: A square root is always enough
        says: 'If $-n$ is a square modulo $p$, then $p$ need not have the form $x^2+ny^2$: $-5\equiv1^2$ modulo $3$, but $3$ is not of the form $x^2+5y^2$.'
  next:
    items:
      - atom: nt.squares.unique
        name: One way only
        says: 'The two squares are determined, up to their order. This is easier than the theorem itself.'
---

## Which distances are possible?

On squared paper measure from one crossing to another. By Pythagoras the square of the distance is $x^2+y^2$ with integers $x$ and $y$. So $5$ is possible, one step to the right and two up, and $13$ and $29$ too. But $7$ is not, however large the paper is, and $11$ and $19$ are not either.

*Can one tell, without a drawing, which primes are the square of a distance?* It would be natural to expect something complicated. The theorem says that the remainder modulo $4$ is enough.

| $p$ | $5$ | $7$ | $11$ | $13$ | $17$ | $19$ | $23$ | $29$ | $31$ | $37$ | $41$ |
|---|---|---|---|---|---|---|---|---|---|---|---|
| remainder modulo $4$ | $1$ | $3$ | $3$ | $1$ | $1$ | $3$ | $3$ | $1$ | $3$ | $1$ | $1$ |
| two squares | $4+1$ | | | $9+4$ | $16+1$ | | | $25+4$ | | $36+1$ | $25+16$ |

One half is easy. A square is $0$ or $1$ modulo $4$, so a sum of two squares is $0$, $1$ or $2$ and never $3$. The other half says that *something exists*, and for this one needs an idea.

::drills use

## Four ideas

Let $p$ be a prime with the remainder $1$ modulo $4$. Then there is an integer $a$ such that $p$ divides $a^2+1$. For $p=29$ one may take $a=12$, since $145=5\cdot29$. So a multiple of $p$ is a sum of two squares. How does one get to $p$ itself?

- *Factor.* In $\mathbb Z[i]$ one has $a^2+1=(a+i)(a-i)$. The number $p$ divides the product, but neither factor. So $p$ is not prime in $\mathbb Z[i]$. This ring has unique factorisation, so $p$ falls apart into two factors, and their norms are $p$. [The proof](/atom/ring.gauss.fermat.proof)
- *Descend.* Replace $a$ and $1$ by their smallest remainders modulo the multiple, multiply, and cancel. The multiple becomes at most half as large. [The proof](/atom/ring.gauss.fermat.proof-descent-on-the-multiple)
- *Take a small pair.* There are more than $p$ pairs $(x,y)$ with $0\le x,y<\sqrt p$. So two of them give the same remainder for $x-ay$, and their difference is a pair with $x\equiv ay$. Then $p$ divides $x^2+y^2<2p$. [The proof](/atom/ring.gauss.fermat.proof-small-pair)
- *Count.* Look at all solutions of $4xy+z^2=p$ with positive $x,y,z$. Their number turns out to be odd. So the exchange of $x$ and $y$ leaves one of them fixed, and $p=(2x)^2+z^2$. [The proof](/atom/ring.gauss.fermat.proof-three-involutions)

::proofs two-squares-four

What does each of them know? The first one knows *why*: the theorem is about factoring, and so it goes on to all numbers. The second one knows *how*: it finds the squares for a prime with a hundred digits, as soon as $a$ is known. [Euclid's algorithm](/treatise/squares) does it even faster. The third is the shortest once $a$ is known, and with areas in place of pairs it leads to the geometry of grids. The fourth needs least, not even the number $a$. In exchange it says nothing about where the squares are.

There are [two more](/atom/ring.gauss.fermat.comparison). One is a relative of the third, the other a relative of the fourth.

:::pause
The proof with a small pair ends with "$p$ divides $x^2+y^2$ and $0<x^2+y^2<2p$". What would it give for $x^2+5y^2$?
+++
$x^2+5y^2<6p$. So it is one of the multiples $p,2p,\dots,5p$, and one does not know which. For $p=3$ it is $2p$: $1+5=6$. Here the proof ends without a result, and the statement is false.
:::

## Right triangles

The theorem also tells which primes are the longest side of a right triangle with integer sides.

:::claim hypotenuse | Primes as the longest side
Let $p$ be a prime. There are positive integers $a,b$ with $a^2+b^2=p^2$ exactly if $p\equiv1$ modulo $4$.
+++
If $p\equiv1$ modulo $4$, write $p=x^2+y^2$. Then $p^2=(x^2-y^2)^2+(2xy)^2$. The numbers $x$ and $y$ are not $0$, since $p$ is not a square, and $x^2\ne y^2$, since $p$ is odd. So both terms are squares of positive integers.

If $p=2$, then $4$ is not a sum of two positive squares. Let $p\equiv3$ modulo $4$ and $a^2+b^2=p^2$. If $p$ did not divide $b$, one could divide by $b$ modulo $p$, and $-1$ would be a square modulo $p$. This is not so. So $p$ divides $b$ and then $a$. If both are positive, $a^2+b^2\ge2p^2$, a contradiction.
:::

$5$, $13$ and $17$ give $(3,4,5)$, $(5,12,13)$ and $(15,8,17)$. There is no such triangle with the longest side $7$ or $19$.

## What happens if one changes the statement?

| What if … | What one gets |
| --- | --- |
| $p$ need not be prime | False. $21=3\cdot7$ leaves the remainder $1$. One has to look at each prime factor. |
| $p=2$ | $2=1+1$. So $2$ is a sum of two squares, although it does not leave the remainder $1$. |
| fractions are allowed | Nothing new. An integer that is a sum of two squares of fractions is one of integers. |
| one asks for $x^2+2y^2$ or $x^2+3y^2$ | Similar theorems, with other remainders. |
| one asks for $x^2+5y^2$ | It is no longer enough that $-5$ is a square modulo $p$. $\mathbb Z[\sqrt{-5}]$ has no unique factorisation. |
| one asks for cubes, $x^3+y^3=p$ | Something quite different: $x+y$ is a factor of $x^3+y^3$. For positive $x,y$ only $p=2$ is possible. |

:::pause yes
Is $2$ the only prime that is a sum of two cubes of positive integers?
+++
Yes. We have $x^3+y^3=(x+y)(x^2-xy+y^2)$ with $x+y\ge2$. For a prime the second factor must be $1$. It is $(x-y)^2+xy$, and for positive $x,y$ this is $1$ only for $x=y=1$.
:::

::drills changed

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write infinitely-many proof | Infinitely many
Show that there are infinitely many primes that are sums of two squares.
+++ hint
Which primes can divide $(2q_1q_2\cdots q_k)^2+1$?
+++
Let $q_1,\dots,q_k$ be such primes, and $N=(2q_1\cdots q_k)^2+1$. This is odd and larger than $1$. Let $p$ be a prime factor. It is odd, and $-1$ is a square modulo $p$. So $p\equiv1$ modulo $4$, and by the theorem $p$ is a sum of two squares. It is none of the $q_i$, since $N$ leaves the remainder $1$ on division by each $q_i$. So there is always one more.
:::

:::write twice-prime proof | Twice a prime
Let $p$ be an odd prime. Show that $2p$ is a sum of two squares exactly if $p$ is.
+++
If $p=x^2+y^2$, then $2p=(x+y)^2+(x-y)^2$. Conversely let $2p=u^2+v^2$. Then $u$ and $v$ are both even or both odd, so $\frac{u+v}2$ and $\frac{u-v}2$ are integers. The sum of their squares is $\frac{u^2+v^2}2=p$.
:::
