---
id: nt.remainders.power-classes
status: draft
reading:
  - id: dev.nt.remainders.power-classes.eleven-hours
    says: How one finds the theorem, looking for a modulus that shows that an equation has no solution.
  - id: dev.nt.remainders.no-permutation.seven-against-three
    says: What the sum of all $n$-th powers says about the values of a polynomial.
says: |-
  Let $p$ be a prime, $n \ge 1$, and $d = \gcd(n, p - 1)$. Let $c$ be a class modulo $p$ other than $0$. Then $c$ is an $n$-th power **exactly if** $c^{(p-1)/d} = 1$. This holds for $\frac{p-1}d$ of the classes, and each of them is the $n$-th power of exactly $d$ classes.
needs: 'Calculating modulo a prime $p$, where every class $c \ne 0$ has an inverse and $c^{p-1} = 1$ (Fermat). The first proof uses that these classes are the [powers of a single one](/atom/grp.foundations.primitive-root-mod-p). The second uses that a polynomial, not $0$, has [no more roots than its degree](/atom/ring.poly.too-many).'
techniques:
  - name: Ask one power instead of trying all
    says: 'Do not look for an $x$ with $x^n = c$. Compute $c^{(p-1)/d}$ by repeated squaring. The result is $1$ or not, and this decides.'
  - name: Replace n by the greatest common divisor
    says: 'Modulo $p$ the $n$-th powers are the $d$-th powers, with $d = \gcd(n, p-1)$. If $d = 1$, every class is an $n$-th power.'
  - name: Let the roots run out
    says: 'If a polynomial of degree $m$ has $m$ known roots, there is no other. So whatever satisfies the equation is one of them.'
neighbours:
  weaker:
    items:
      - atom: nt.reciprocity.euler-criterion
        name: Euler's criterion
        says: 'The case $n = 2$ with an odd prime. The power $c^{(p-1)/2}$ is $1$ for the squares and $-1$ for the others.'
  elsewhere:
    items:
      - atom: grp.homs.fibres-of-homomorphism
        name: Every value of a homomorphism is taken equally often
        how: this is a case of it
        says: 'The map $x \mapsto x^n$ respects products. Its fibres are the shifted copies of the $d$ classes with $x^n = 1$.'
      - atom: grp.foundations.subgroups-of-cyclic
        name: The subgroups of a cyclic group
        how: carried over by a primitive root
        says: 'The $n$-th powers form the only subgroup with $\frac{p-1}d$ elements. The power test says that $c$ lies in it.'
---

## Is $2$ a cube?

Is there an integer whose cube leaves the remainder $2$ on division by $31$? One can try the numbers up to $30$. The theorem asks for one power only: with $d = \gcd(3, 30) = 3$ compute $2^{30/3} = 2^{10} = 1024$. And $1024 = 33 \cdot 31 + 1$. So yes, $2$ is a cube modulo $31$, and three classes have this cube. (One is $4$, since $64 = 2 \cdot 31 + 2$.)

Modulo $7$ the same question takes one step. Now $2^{6/3} = 4 \ne 1$, so $2$ is no cube.

:::note
![thirteen]
*Modulo $13$.* The classes in the order $1, 2, 2^2, 2^3, \dots$ on a clock. The cubes are at every third hour.
:::

| Modulus $p$ | $n$ | $d$ | The $n$-th powers other than $0$ | How many |
| --- | --- | --- | --- | --- |
| $7$ | $3$ | $3$ | $1, 6$ | $2$ |
| $11$ | $3$ | $1$ | all | $10$ |
| $11$ | $5$ | $5$ | $1, 10$ | $2$ |
| $13$ | $3$ | $3$ | $1, 5, 8, 12$ | $4$ |
| $13$ | $8$ | $4$ | $1, 3, 9$ | $3$ |
| $17$ | $8$ | $8$ | $1, 16$ | $2$ |

:::pause
In the fifth line $n = 8$, but $d = 4$. Compare the eighth powers modulo $13$ with the fourth powers.
+++
They are the same classes. An eighth power is a fourth power anyway. Conversely $8 \cdot 2 = 16 = 4 + 12$, so $x^4 = x^4 \cdot x^{12} = (x^2)^8$ for $x \ne 0$. In general $d = nu + (p-1)v$ with integers $u, v$, and so $x^d = (x^u)^n$.
:::

::drills test

## The move it allows

A question about the *existence* of a root becomes a computation with $c$ alone. This helps in three ways.

- *To say no.* One power that is not $1$ shows that no $x$ will do.
- *To forbid an equation.* If $p - 1$ is a small multiple of $n$, there are few $n$-th powers modulo $p$, and an equation between them may then have no solution.
- *To find the root, if $d = 1$.* Then there are $u \ge 1$ and $v \ge 0$ with $nu = 1 + (p-1)v$, and $x = c^u$ has $x^n = c \cdot c^{(p-1)v} = c$. So the only root is itself a power of $c$.

::drills undo

## Two proofs

**On the clock of exponents.** Let $g$ be a class whose powers $1, g, \dots, g^{p-2}$ are all classes except $0$. Write $c = g^t$ and $x = g^s$. Then $x^n = c$ means $ns \equiv t \pmod{p-1}$. [Such a congruence](/atom/nt.division.linear-congruence) has a solution $s$ exactly if $d$ divides $t$, and then it has $d$ solutions modulo $p - 1$. This is so for $\frac{p-1}d$ of the exponents $t$. And $c^{(p-1)/d} = g^{t(p-1)/d}$ is $1$ exactly if $p - 1$ divides $t \cdot \frac{p-1}d$, that is, if $d$ divides $t$.

**The roots run out.** This proof does not need $g$. Put $m = \frac{p-1}d$.

- If $x^n = 1$ and $x \neq 0$, then $x^d = 1$ too, because $d = nu + (p-1)v$. And if $x^d = 1$, then $x^n = 1$. So the solutions of $x^n = 1$ are the roots of $X^d - 1$.
- There are at most $d$ of them. If $x^n = c$ has a solution $x_0$, then $x^n = c$ holds exactly if $\left( \frac x{x_0} \right)^n = 1$. So each $n$-th power is taken at most $d$ times. As there are $p - 1$ classes to begin with, there are at least $m$ different $n$-th powers.
- Each of them, $c = x^n$, satisfies $c^m = x^{(p-1)n/d} = 1$. So it is a root of $X^m - 1$, and there are at most $m$ such roots.

At least $m$ and at most $m$: so there are exactly $m$ of them. The roots of $X^m - 1$ have run out, and every $c$ with $c^m = 1$ is an $n$-th power. And since $m$ values are taken at most $d$ times each and $md = p - 1$, each is taken exactly $d$ times.

::proofs power-classes

The two are nearer than they look. That there is a class $g$ [is itself shown by letting roots run out](/atom/grp.abelian.finite-subgroup-of-field-cyclic.proof-count-solutions): for each divisor of $p - 1$ there are not too many solutions. The first proof does this counting once and for all, hides it in $g$, and then only solves a congruence. It gives more, for it says *where* the powers are, at every $d$-th hour. The second counts just what it needs for this one $n$. It does not have to find anything.

::drills which-proof

## No condition can be spared

The theorem speaks of a *prime*. Modulo $8$ there are four classes with an inverse, $1, 3, 5, 7$. Each of them has the square $1$. So only one of the four is a square, and not half of them. The equation $x^2 = 1$ has four solutions. Here roots do not run out, for modulo $8$ a polynomial can have more roots than its degree.

But “prime” is more than one needs. Both proofs use only a finite [field](/atom/fld.finite.quoted-power-identity). If it has $q$ elements, write $q$ for $p$ everywhere.

And $c \ne 0$ is needed for the test. The class $0$ is an $n$-th power, but $0^{(p-1)/d} = 0$.

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write minus-one proof | When is $-1$ an $n$-th power?
Let $p$ be an odd prime, $n \ge 1$ and $d = \gcd(n, p-1)$. Show that $-1$ is an $n$-th power modulo $p$ if and only if $\frac{p-1}d$ is even. For which odd primes is $-1$ a fourth power?
+++
By the theorem $-1$ is an $n$-th power exactly if $(-1)^{(p-1)/d} = 1$. As $p$ is odd, $-1 \ne 1$, so this holds exactly if the exponent is even.

For $n = 4$ let first $p \equiv 1 \pmod 4$. Then $d = 4$, and $\frac{p-1}4$ is even exactly if $p \equiv 1 \pmod 8$. If $p \equiv 3 \pmod 4$, then $d = 2$ and $\frac{p-1}2$ is odd. So $-1$ is a fourth power exactly for the primes $p \equiv 1 \pmod 8$, for example for $17$, where $2^4 = 16$.
:::

:::write always-a-root proof | A root modulo every prime
Show that the polynomial
$$(X^3 - 2)(X^3 - 3)(X^3 - 6)(X^3 - 12)$$
has a root modulo every prime, but no root among the integers.
+++ hint
For which primes is there nothing to do? For the others compare $2^{(p-1)/3}$ and $3^{(p-1)/3}$.
+++ hint
Both are roots of $T^3 - 1$. If $w \ne 1$ is one of these roots, what are the others?
+++
None of $2, 3, 6, 12$ is the cube of an integer, since $1 < 2, 3, 6 < 8$ and $8 < 12 < 27$. So there is no integer root.

If $p - 1$ is not divisible by $3$, then $\gcd(3, p-1) = 1$, and every class is a cube. In particular $2$ is.

Let $3$ divide $p - 1$. So $p > 3$, and neither $2$ nor $3$ is $0$ modulo $p$. Put $m = \frac{p-1}3$, $a = 2^m$ and $b = 3^m$. By the theorem a class $c \ne 0$ is a cube exactly if $c^m = 1$. If $a = 1$ or $b = 1$, then $2$ or $3$ is a cube. Otherwise $a$ and $b$ are roots of $T^3 - 1$ other than $1$. This polynomial has at most three roots, and $1, a, a^2$ are three different ones. So $b = a$ or $b = a^2$.

- If $b = a^2$, then $6^m = ab = a^3 = 1$, and $6$ is a cube.
- If $b = a$, then $12^m = a^2b = a^3 = 1$, and $12$ is a cube.
:::

::problem x.nt.remainders.fourth-powers
