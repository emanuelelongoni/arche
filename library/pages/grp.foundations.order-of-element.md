---
id: grp.foundations.order-of-element
status: draft
reading:
  - id: dev.grp.foundations.order-of-power.come-back
    says: When the powers of an element return, and how to get the order of a power from the order of the element.
  - id: dev.grp.foundations.order-divides-group-order.circles
    says: Why the order of an element divides the order of a finite group.
  - id: dev.grp.foundations.cyclic-by-counting.counts
    says: How many elements of each order there can be, and what that says about the group.
says: |-
  Let $g$ be an element of a group with identity $e$. If $g^k = e$ for some $k \ge 1$, then the **least** such $k$ is called the *order* of $g$, written $|g|$. If there is no such $k$, then $g$ has *infinite order*.

  If $|g| = n$ is finite, then for every integer $k$
  $$g^k = e \iff n \text{ divides } k .$$
needs: 'What a *group* is, and its powers: $g^k$ is $g$ taken $k$ times, $g^0 = e$, and $g^{-k}$ is the inverse of $g^k$. Where the group is written with $+$, one writes $kg$ in place of $g^k$.'
techniques:
  - atom: tech.take-least-exponent-and-divide
    name: Take the least one and divide
    says: 'Take the least positive number with a property, and divide any other such number by it. If the remainder has the property too whenever it is positive, it must be $0$, for it is smaller.'
  - atom: tech.reduce-exponent-mod-order
    name: Throw away multiples of the order
    says: 'For a huge power, divide the exponent by the order and keep the remainder.'
  - atom: tech.bezout-on-exponents
    name: Combine two exponents
    says: 'If $g^a = e$ and $g^b = e$, then $g^{\gcd(a, b)} = e$, for the greatest common divisor is $ua + vb$ with whole numbers $u$ and $v$.'
neighbours:
  same:
    items:
      - atom: grp.foundations.distinct-powers
        name: The number of different powers of $g$
        says: 'If the order is a finite $n$, the powers $e, g, \dots, g^{n-1}$ are all different and there are no others. If it is infinite, all powers are different. So the order of $g$ is the number of elements of the subgroup $\langle g \rangle$ of all its powers.'
      - name: The $n \ge 0$ whose multiples are the exponents $k$ with $g^k = e$
        says: 'With $n = 0$ when the order is infinite, for the only multiple of $0$ is $0$. For this reason some write $0$ for infinite order.'
  stronger:
    items:
      - atom: grp.foundations.exponent-of-group
        name: The exponent of a group
        says: 'The least $m \ge 1$ with $x^m = e$ for *all* $x$, if there is one. The order asks this for a single element.'
      - atom: grp.actions.orbit
        name: The length of an orbit
        says: 'Let $g$ move the points of a set, and follow one point. If it comes back, the number of steps until then divides the order of $g$, if that is finite. For some points it may be smaller.'
  weaker:
    items:
      - atom: grp.foundations.involution
        name: An element of order $2$
        says: One that is its own inverse, and is not $e$.
  elsewhere:
    items:
      - atom: ring.characteristic
        name: The characteristic of a ring
        how: a case of this
        says: 'It is the order of $1$ in the ring under addition, with $0$ in place of infinite.'
      - atom: grp.homs.primitive-root
        name: A primitive root modulo $m$
        how: a case of this
        says: A number prime to $m$ whose powers give every remainder modulo $m$ that is prime to $m$. So its order under multiplication is the number of these remainders.
      - name: The minimal polynomial of a square matrix $A$ over a field
        how: only alike, with the same proof
        says: 'The polynomials $p$ with $p(A) = 0$ are the multiples of one of them, of least degree among those that are not $0$. One takes the least and divides, as here.'
  confused:
    note: |-
      ![halfturns]
      Two half turns, about the dark point and then about the light one. Together they shift everything by twice the distance between the points.
    items:
      - atom: grp.foundations.order-of-group
        name: The order of a group
        says: 'The number of its elements. The two words agree for $\langle g \rangle$, and there only by a theorem.'
      - atom: grp.foundations.false-kth-power-trivial-means-order-k
        name: Any $k \ge 1$ with $g^k = e$
        says: 'Such a $k$ is a multiple of the order. From $g^{12} = e$ one learns only that the order divides $12$.'
      - atom: grp.foundations.false-order-of-product-divides-lcm
        name: The order of a product
        says: 'It is not determined by the orders of the factors. Two half turns of the plane about different points have order $2$, and their product is a shift, of infinite order.'
  next:
    items:
      - atom: grp.foundations.order-of-power
        name: The order of a power
        says: If $|g| = n$, then $|g^k| = n / \gcd(n, k)$.
      - atom: grp.foundations.order-divides-group-order
        name: The order of the element and the order of the group
        says: In a finite group the first divides the second.
      - atom: grp.foundations.cyclic-group
        name: A cyclic group
        says: One that consists of the powers of a single element.
---

## When the same link meets the same tooth

:::note
![chainwheel]
*Five links and no more.* The links lie on a ring. Those that the marked tooth meets are numbered by their distance from the marked link. An arrow is one turn of the pedals.
:::

A bicycle has a chain with $110$ links, and the wheel at the pedals has $44$ teeth. Mark one tooth, and the link in which it now sits. Turn the pedals once. The tooth is back where it was, but the chain has moved on by $44$ links, and another link has come to the tooth. How often must one turn until tooth and link meet again?

After $k$ turns the chain has moved by $44k$ links. The marked link is back when this is a multiple of $110$. The numbers $44, 88, 132, 176$ are not, but $220 = 2 \cdot 110$ is. So it happens after $5$ turns, and then after $10$, $15$, and so on, and never in between.

This is worth knowing. A worn tooth always meets the same five links, and wears them out. With $43$ teeth it would take $110$ turns, and each link would take its share.

One thing done again and again: when is everything as it was? The answer is a single number, or “never”, and the question comes up in many places.

| What is done again and again | When all is as before | Order |
| --- | --- | --- |
| move a chain of $110$ links by $44$ | $110$ divides $44k$ | $5$ |
| turn by $80$ degrees | $360$ divides $80k$ | $9$ |
| turn by an angle of $1$ in radians | never, since $\pi$ is not a fraction | infinite |
| permute five things by $(1\,2\,3)(4\,5)$ | $3$ and $2$ divide $k$ | $6$ |
| multiply by $10$ and keep the remainder modulo $7$ | $7$ divides $10^k - 1$ | $6$ |
| multiply a real number, not $0$, by $2$ | never | infinite |

The fifth line can be seen when one divides $1$ by $7$. In each step the remainder is multiplied by $10$ and reduced modulo $7$. After six steps it is $1$ again, and the digits repeat: $\tfrac17 = 0.142857\,142857\dots$

::drills measure

## One number for all exponents

:::write find-it line
Somebody finds that $g^{12} = e$ and says: “the order of $g$ is $12$.” What would you ask before you believe it?
:::

There are many $k$ with $g^k = e$, or only $k = 0$. If there are others, why should one of them stand for all? Because all of them can be got from the least positive one, and from no other positive one. Here is the reason. Most of what one ever does with orders rests on it.

:::claim exponents | One number knows all the exponents
Let $g$ be an element of a group. There is exactly one whole number $n \ge 0$ such that for all integers $k$
$$g^k = e \iff k \text{ is a multiple of } n .$$
It is the order of $g$ if that is finite, and $0$ if not.
+++
If only $k = 0$ gives $e$, take $n = 0$. Otherwise some positive $k$ does, since with $g^k$ also $g^{-k}$ is $e$. Let $n$ be the least. Multiples of $n$ give $e$. If $g^k = e$, divide: $k = qn + r$ with $0 \le r < n$. Then $g^r = g^k (g^n)^{-q} = e$, and as $n$ was the least positive one, $r = 0$.

There is only one such $n$, for two numbers $\ge 0$ with the same multiples divide each other, and so are equal.
:::

## What one can do with it

:::note
![counted]
*Which $k$ give $e$?* The dark points are the exponents $k$ with $g^k = e$. From each to the next it is always the same distance.
:::

To know the order of $g$ is to know which powers of $g$ are equal. For $g^k = g^l$ says that $g^{k-l} = e$. So if the order is infinite, all powers are different. And if $|g| = n$,

$$g^k = g^l \iff n \text{ divides } k - l .$$

*Only the remainder of the exponent counts.* What is the remainder of $10^{100}$ on division by $7$? Under multiplication modulo $7$ the order of $10$ is $6$, and $100 = 16 \cdot 6 + 4$. So it is that of $10^4$, which is $4$.

*Every equation $g^k = e$ gives a divisor.* This is how orders are used in proofs. One finds two or three such equations from different sources, and there are not many numbers that divide all their exponents. If $g^6 = e$ and $g^{15} = e$, then the order divides both $6$ and $15$, so it is $1$ or $3$.

*To find the order one need not try all exponents.*

:::claim prime-test | One question for each prime
Let $n \ge 1$, and let $g$ be an element of a group with $g^n = e$. If $g^{n/p} \ne e$ for every prime $p$ that divides $n$, then $g$ has order $n$.
+++
The order $m$ of $g$ divides $n$. Suppose that $m \ne n$. Then some prime $p$ divides $n/m$, so $m$ divides $n/p$, and $g^{n/p} = e$. This was excluded.
:::

For $10$ modulo $7$: $10^6$ leaves the remainder $1$, and the primes in $6$ are $2$ and $3$. The powers $10^3$ and $10^2$ leave $6$ and $2$. So the order is $6$, and nothing else has to be tried.

::drills exponents

## Why this is the right definition

The word *order* could have been defined in other ways. Compare this with what else one might have said.

| What if one had said … | What one gets |
| --- | --- |
| “some $k \ge 1$ with $g^k = e$” | no single number: with $5$ also $10$ and $15$ |
| “the number of different powers of $g$” | the same number, or infinitely many. This is a theorem, and a good way to *see* the order |
| “the least $k \ge 1$ for which $g^k$ is one of the powers $g^0, \dots, g^{k-1}$” | the same again, but only because one can cancel: if $g^k = g^j$ with $0 < j < k$, then $g^{k-j} = e$, and $k - j < k$, so $k$ was not the least |
| “the least $k \ge 1$ with $f^k = e$” for a map $f$ of a set to itself, where $e$ leaves everything in place | There may be no such $k$ even if the powers begin to repeat. Let $f$ send $3$ to $2$, $2$ to $1$ and $1$ to $1$. Then $f^3 = f^2$, but no $f^k$ with $k \ge 1$ is the identity |

The last two lines show where the group is used. In a group whatever comes round again comes round to the beginning.

:::note
![runsinto]
A map that cannot be undone may run into a point and stay there. A permutation has no such tails.
:::

## Two elements together

:::note
*Do they commute?* Ask this first. If they do, the orders of the two say a lot about the order of the product. If not, they say almost nothing.
:::

Suppose that $ab = ba$, that $|a| = m$ and that $|b| = n$. Then $(ab)^k = a^kb^k$, and this is $e$ whenever $m$ and $n$ both divide $k$. So the order of $ab$ divides the least common multiple of $m$ and $n$. It may be smaller, since $a^k$ and $b^k$ can cancel each other: take $b = a^{-1}$, with $a \ne e$. If [$m$ and $n$ have no common divisor](/atom/grp.foundations.commuting-coprime-product-order) except $1$, this cannot happen, and the order is $mn$.

If $a$ and $b$ do not commute, then $(ab)^k$ need not be $a^kb^k$, and this argument does not even begin. Can one still say something?

::drills together

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write both-ways proof | In the other order
Let $a$ and $b$ be elements of any group, perhaps an infinite one. Show that $ab$ and $ba$ have the same order.
+++ hint
How does one get from $ab$ to $ba$? Try to write $ba$ as $g\,(ab)\,g^{-1}$.
+++ hint
What is $(gxg^{-1})^k$?
+++
$ba = a^{-1}(ab)\,a$. In a power of $gxg^{-1}$ the inner factors cancel: $(gxg^{-1})^k = gx^kg^{-1}$. This is $e$ exactly when $x^k = e$. So $x$ and $gxg^{-1}$ have the same order, finite or not. Take $x = ab$ and $g = a^{-1}$.
:::

:::write digits proof | How long is the block?
Let $n > 1$ be a whole number that neither $2$ nor $5$ divides. When one divides $1$ by $n$, the remainders are $1, 10, 100, \dots$, each taken modulo $n$. Show that the digits of $\tfrac1n$ repeat from the first one on, and that the shortest block that repeats has as many digits as the order of $10$ modulo $n$.
+++ hint
Let $r_i$ be the remainder of $10^i$. The digit number $i + 1$ and the next remainder come from $10\,r_i = n\,d_{i+1} + r_{i+1}$. So $r_i$ determines all digits after it.
+++ hint
In the other direction: if the digits after place $i$ are the same as those after the point, what is $\tfrac{r_i}{n}$?
+++
Since $10$ and $n$ have no common divisor, $10$ is one of the numbers that can be inverted modulo $n$. There are finitely many of these, so two powers of $10$ agree modulo $n$, and by cancelling one finds a $k \ge 1$ for which $10^k$ leaves $1$. So $10$ has a finite order $m$, and $r_k = 1$ exactly when $m$ divides $k$.

After $k$ steps the remainder is $r_k$, and the digits that follow are those of $\tfrac{r_k}{n}$. If $m$ divides $k$, then $r_k = 1$, and the digits that follow are again those of $\tfrac1n$. So they repeat in blocks of $m$, from the first one on.

Conversely, suppose that they repeat in blocks of $k$, from the first one on. Then the digits after place $k$ are those of $\tfrac1n$ again. So $\tfrac{r_k}{n} = \tfrac1n$, because a number is determined by its digits. So $r_k = 1$, and $m$ divides $k$. The shortest block has $m$ digits.
:::

::problem x.grp.foundations.order-of-element.14
