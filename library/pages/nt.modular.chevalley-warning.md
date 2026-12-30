---
id: nt.modular.chevalley-warning
status: draft
reading:
  - id: dev.nt.remainders.warning.never-fifty
    says: How one finds the theorem, beginning with equations whose solutions are never fifty.
  - id: dev.nt.remainders.selections.a-whole-average
    says: How one uses it to choose some of many numbers, so that their average is whole.
says: |-
  Let $K$ be a field with finitely many elements, for example the remainders modulo a prime. Let $f_1, \dots, f_r$ be polynomials over $K$ in $n$ unknowns, all **without constant term**, so that $(0, \dots, 0)$ is a common zero. If
  $$\deg f_1 + \cdots + \deg f_r < n ,$$
  then they have **another** common zero.
needs: 'Calculating modulo a prime $p$, where every class $c \ne 0$ has $c^{p-1} = 1$ (Fermat). A polynomial in one unknown, not $0$, has [no more roots than its degree](/atom/ring.poly.too-many). In a field with $q$ elements the first fact reads $c^{q-1} = 1$. The *degree* of a term is the sum of its exponents, so $x^2yz$ has degree $4$.'
techniques:
  - name: Make a polynomial that answers yes or no
    says: 'Modulo $p$ the power $c^{p-1}$ is $0$ or $1$. So $1 - f^{p-1}$ is $1$ where $f = 0$, and $0$ elsewhere. Reach for it when a condition has to enter a sum.'
  - name: Use an unknown as a switch
    says: 'In a choice, give each object an unknown $x$. It is chosen if $x \ne 0$. Then $x^{p-1}$ counts it once or not at all, and a condition on the chosen objects becomes an equation of degree $p - 1$.'
  - name: Count modulo p what you cannot find
    says: 'If the number of solutions is a multiple of $p$ and you know one, there are at least $p - 1$ more.'
neighbours:
  stronger:
    items:
      - atom: nt.modular.warning-count
        name: The number of common zeros is a multiple of $p$
        says: 'Here $p$ is the characteristic of $K$. No constant term has to vanish. If one zero is known, the number is at least $p$. If none is known, it may be $0$.'
  weaker:
    items:
      - atom: nt.modular.egz-prime
        name: Among $2p - 1$ integers, $p$ with a sum divisible by $p$
        says: 'Two equations of degree $p - 1$ in $2p - 1$ unknowns. The unknowns are switches.'
  elsewhere:
    items:
      - atom: grp.linear.rank-nullity
        name: More unknowns than linear equations
        how: only alike
        says: 'If all degrees are $1$, the theorem says that a homogeneous linear system with more unknowns than equations has a solution other than $0$. This is true over every field. For higher degrees the field must be special.'
  confused:
    items:
      - atom: nt.modular.false-chevalley-equal-degrees
        name: As many unknowns as the degrees add up to
        says: 'Not enough. Modulo $3$ the polynomial $x^2 + y^2$ is $0$ only at the origin.'
  next:
    items:
      - atom: nt.remainders.norm-form
        name: The condition is exact in every degree
        says: 'Over every finite field and for every $n \ge 1$ there is a form of degree $n$ in $n$ unknowns whose only zero is the origin.'
---

## Nine buttons

:::note
![nine-buttons]
*Four dials and nine buttons.* Four of the buttons are pressed.
:::

A machine has four dials. Each dial has three positions and goes round in a circle. Below them are nine buttons. A button turns each dial by a fixed number of steps, perhaps by none, and these numbers were chosen by somebody whom we do not know. Each button can be pressed only once.

Can we press at least one button, so that in the end all dials stand as before?

Always, whatever the buttons do. Let button $i$ turn the first dial by $a_i$ steps, and give it an unknown $x_i$ modulo $3$. We press it if $x_i \ne 0$. Then $x_i^2$ is $1$ if the button is pressed, and $0$ if not. So the first dial stands as before exactly if

$$a_1x_1^2 + a_2x_2^2 + \cdots + a_9x_9^2 = 0 .$$

Four dials give four equations of degree at most two. The degrees add up to at most $8$, and there are nine unknowns. The solution $(0, \dots, 0)$ is there: we press nothing. By the theorem there is another.

And eight buttons are not enough. For each dial take two buttons that turn this dial by one step and leave the others alone. One or two pressed buttons turn a dial by one or two steps, and never by three.

:::pause
Six dials with five positions each. How many buttons are surely enough?
+++
Now the switch is $x^4$, since we calculate modulo $5$. Six equations of degree at most four give at most $24$. So $25$ buttons are enough. With $24$ it may fail: take four buttons for each dial.
:::

## The move it allows

You want something other than the obvious, and there is much freedom. Then write the conditions as equations without constant terms modulo a prime, and count degrees.

| What one wants | The unknowns | The equations | Enough if |
| --- | --- | --- | --- |
| buttons that leave $m$ dials with $p$ positions as they are | a switch for each button | $m$ of degree $p - 1$ | there are more than $m(p-1)$ buttons |
| $x^2 + y^2 + z^2$ divisible by $p$, but not all three | $x, y, z$ | one of degree $2$ | always |
| some of the $e$ roads between $v$ towns, so that at each town the number of chosen roads is a multiple of $3$ | a switch for each road | $v$ of degree $2$ | $e > 2v$ |

(In the last line no road leads from a town to itself.) The second and third columns are the work. The theorem does the rest, and it asks only for a comparison of two numbers.

::drills apply

## Two proofs

Both begin with the same polynomial. Let $K$ have $q$ elements, and let

$$P = \left( 1 - f_1^{q-1} \right) \cdots \left( 1 - f_r^{q-1} \right) .$$

It has the value $1$ at the common zeros and $0$ at all other points. Its degree is at most $(q-1)(\deg f_1 + \cdots + \deg f_r)$, and this is smaller than $n(q-1)$.

**Add its values.** The sum of all values of $P$ is the number $N$ of common zeros, taken in $K$. Now add up a single term $x_1^{k_1} \cdots x_n^{k_n}$ over all points. The sum is the product of the $n$ sums $\sum_{x \in K} x^{k_i}$. As the degree is smaller than $n(q-1)$, some $k_i$ is smaller than $q - 1$. And [for such an exponent the sum of all $k_i$-th powers is $0$](/atom/nt.modular.power-sum). So each term gives $0$, and $N$ is $0$ in $K$. This means that the characteristic $p$ divides $N$. The origin is a common zero, so $N \ge p \ge 2$.

**Compare it with another.** Suppose the origin were the only common zero. Then $P$ would be $1$ there and $0$ elsewhere. The polynomial

$$D = \left( 1 - x_1^{q-1} \right) \cdots \left( 1 - x_n^{q-1} \right)$$

does the same. In $P$ replace $x_i^q$ by $x_i$ as long as you can. No value changes, since $c^q = c$ for all $c$, and the degree does not grow. Now all exponents are at most $q - 1$, as in $D$. But [two such polynomials with the same values are equal](/atom/nt.modular.chevalley-warning.proof-reduced-polynomials). And $D$ has degree $n(q-1)$, which is more than $P$ can have. So there is another common zero.

::proofs chevalley

What do they know of each other? Both rest on one thought: *the function that is $1$ at a single point is expensive*. It needs the full degree $n(q-1)$. The second proof says just this. The first one shows more, for the sum of all values is $0$ for *every* function that is cheaper. The function that is $1$ at a single point has the sum $1$, so it cannot be cheap. In this way the first proof contains the second.

In exchange the second says something about all functions on $K^n$: each is given by exactly one polynomial with all exponents at most $q - 1$. That is a statement worth having for itself.

:::pause
Neither proof tells you where the other zero is. Does the first one at least tell you how many there are?
+++
Not how many, but how many there cannot be. The number is a multiple of $p$, so there are at least $p - 1$ zeros besides the origin.
:::

::drills which-proof

## No condition can be spared

This is the first proof, line by line. Take a condition away, and say which line falls first.

::bench nt.modular.chevalley-warning

::drills words

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write every-class proof | Every class is $ax^2 + by^2$
Let $p$ be an odd prime, and let $a$ and $b$ be integers that $p$ does not divide. Show that for every integer $c$ there are integers $x, y$ with $ax^2 + by^2 \equiv c \pmod p$.
+++ hint
One unknown is missing. Look at $ax^2 + by^2 - cz^2$.
+++ hint
You get a zero other than the origin. If its $z$ is not $0$, divide. If $z = 0$, you can write $ax^2 + by^2$ as a product.
+++
Modulo $p$ the polynomial $ax^2 + by^2 - cz^2$ has degree at most two, three unknowns and no constant term. So it has a zero $(x, y, z) \ne (0, 0, 0)$.

If $z \ne 0$, divide by $z^2$. Then $a \left( \frac xz \right)^2 + b \left( \frac yz \right)^2 = c$.

If $z = 0$, then $ax^2 = -by^2$. As $a$ and $b$ are not $0$, neither $x$ nor $y$ is $0$. Put $t = \frac xy$, so $b = -at^2$, with $t \ne 0$. Then for all $u, v$

$$au^2 + bv^2 = a(u - tv)(u + tv) .$$

Choose $u, v$ with $u - tv = 1$ and $u + tv = \frac ca$. This is possible: $u = \frac12 \left( 1 + \frac ca \right)$ and $v = \frac1{2t} \left( \frac ca - 1 \right)$, and $2t \ne 0$ because $p$ is odd. So $au^2 + bv^2 = c$.
:::

:::write even-and-odd proof | Even and odd selections
A machine has $m \ge 1$ dials with $p$ positions each, where $p$ is a prime, and more than $m(p-1)$ buttons. Call a set of buttons *quiet* if pressing each of them once leaves all dials as they are. The empty set is quiet. Let $E$ be the number of quiet sets with an even number of buttons and $O$ the number of those with an odd number. Show that $p$ divides $E - O$.
+++ hint
How many solutions of the equations belong to one quiet set with $k$ buttons?
+++
Give each button $i$ an unknown $x_i$ modulo $p$, and for each dial take the equation $\sum a_ix_i^{p-1} = 0$, where $a_i$ is the number of steps by which button $i$ turns it. A solution belongs to the set of the buttons with $x_i \ne 0$, and this set is quiet. Conversely, for a quiet set with $k$ buttons each of its $k$ unknowns can have any of the $p - 1$ values other than $0$, and the others are $0$. So it gives $(p-1)^k$ solutions.

The degrees add up to at most $m(p-1)$, and there are more unknowns. So the number of solutions is divisible by $p$. Modulo $p$ we have $(p-1)^k \equiv (-1)^k$, so the number is $E - O$ modulo $p$.

So there are quiet sets besides the empty one, for otherwise $E - O$ would be $1$.
:::
