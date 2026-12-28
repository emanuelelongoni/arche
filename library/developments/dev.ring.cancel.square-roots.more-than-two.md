---
id: dev.ring.cancel.square-roots.more-than-two
title: How many numbers have the square one?
status: draft
commission: the reading "square-one" of the inquiry "first-rings" in docs/proposals/levels/designs/first-rings.yaml (issue 1597)
mathematics: dev.ring.cancel.square-roots.more-than-two/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take a clock with eight hours, $0$ to $7$, where one adds and multiplies and [keeps only the remainder on division by $8$][^clock]. Square the odd hours: $1$, $9$, $25$, $49$. Each of them leaves the remainder $1$. The even hours have even squares. So on this clock [four numbers have the square one][^eight].

[^clock]: This is the ring $\mathbb{Z}/8$. What a ring is, and what the clock $\mathbb{Z}/n$ is, stands in [What does it mean that a ring acts?](/read/dev.mod.first.action.what-a-ring-does) A ring has a $1$, and its multiplication need not be commutative.

[^eight]: ![eight]
  Six arrows lead from an hour to its square. The hours $0$ and $1$ are their own squares and have no arrow. Filled are the hours with the square one.

Now take real $2 \times 2$ matrices. For every real number $t$, multiply this one by itself:

$$\begin{pmatrix} t & 1 - t^2 \\ 1 & -t \end{pmatrix} .$$

The upper left entry becomes $t^2 + (1 - t^2) = 1$, the upper right one $t(1 - t^2) - (1 - t^2)t = 0$, and the lower row becomes $0, 1$. So here infinitely many elements have the square one.

At school there were two, $1$ and $-1$, and there was a proof that there are no others. What has happened to it?

:::write guess line
Try a few more clocks. On which clocks do more than two hours have the square one? Guess in one line.
:::

## The proof from school

It went like this. Let $x^2 = 1$. Then $x^2 - 1 = 0$, that is,

$$(x - 1)(x + 1) = 0 .$$

So one of the factors is zero, and $x$ is $1$ or $-1$.

:::pause
Put $x = 3$ on the clock with eight hours, and go through the proof line by line. Which is the first line that is wrong?
+++
$x^2 - 1 = 0$ is right. The next line says $2 \cdot 4 = 0$, and this is right too, since $8$ is $0$ on this clock. But neither $2$ nor $4$ is $0$. The proof breaks at the word "so".
:::

The factorisation itself is safe in every ring. Multiplying out gives $x^2 + x - x - 1$, and here one only needs that $x$ commutes with $1$. What may fail is that a product is zero only if a factor is.

:::atom ring.divisors.roman | Zero divisors
An element $a \ne 0$ of a ring is a *left zero divisor* if there is an $x \ne 0$ with $ax = 0$, and a *right zero divisor* if there is an $x \ne 0$ with $xa = 0$. In a commutative ring there is no difference, and one says *zero divisor*.
:::

We do not call $0$ itself a zero divisor. [Some books do](/atom/ring.divisors.repair), and one has to look.

:::atom ring.forced.domain | Integral domains
An *integral domain* is a commutative ring with $1 \ne 0$ in which a product of two elements that are not $0$ is not $0$.
:::

The integers are an example, and [so is every field](/atom/ring.divisors.field): if $ab = 0$ and $a \ne 0$, multiply by the inverse of $a$, and $b = 0$ remains. In an integral domain the word "so" is earned, and what we learned at school is right:

:::atom ring.cancel.square-roots | Square roots of one in a domain
In an integral domain $x^2 = 1$ holds if and only if $x = 1$ or $x = -1$.
:::

These are two solutions, unless $1 = -1$, as on the clock with two hours. Then there is only one.

An extra square root of one tells a secret. On the clock with $n$ hours let $x^2 = 1$, but $x \ne 1$ and $x \ne -1$. Then $n$ divides the product $(x - 1)(x + 1)$ and divides neither factor. So a part of $n$ is in the one factor, and a part in the other. Computing the greatest common divisor of $x - 1$ and $n$ [splits $n$ into two smaller factors][^split].

::live ring-cancel/own-roots show=split

[^split]: Let $d$ be this divisor. If $d$ were $n$, then $n$ would divide $x - 1$. If $d$ were $1$, then $n$ would divide $x + 1$. So $1 < d < n$. For large numbers this is of use: a greatest common divisor is found quickly, and for factors no comparably quick method is known on ordinary computers.

::drills so

## To cancel, and to divide

The same trouble has a more common form. From $ax = ay$ one would like to conclude $x = y$. Write the equation as $a(x - y) = 0$. Then one sees what can stand in the way: an element $x - y \ne 0$ that $a$ *kills*, that is, sends to $0$.

It is best to look at $a$ as something that acts. It moves every element $x$ of the ring to $ax$. To say that $a$ can be cancelled is to say that this map never sends two elements to one, that it is [*injective*][^inj].

[^inj]: A map is *injective* if different elements have different images, and *onto*, or *surjective*, if every element is an image. [More about both](/read/dev.set.maps.composite.the-way-back).

:::atom ring.divisors.left | When can one cancel?
Let $a$ be an element of a ring $R$. The map $x \mapsto ax$ from $R$ to $R$ is injective if and only if there is no $x \ne 0$ with $ax = 0$.
:::

The same holds for $x \mapsto xa$, with the products in the other order. And to divide by $a$? One asks for a $b$ with $ab = 1$ and $ba = 1$. Such a $b$ is the *inverse* of $a$, and an element that has one is called a *unit*. Whoever has $b$ can cancel: from $ax = ay$ one gets $bax = bay$, which is $x = y$. The converse is false. [Here are three elements:][^three]

| | can be cancelled | can be inverted |
|---|---|---|
| $3$ on the clock with eight hours | yes | yes, $3 \cdot 3 = 1$ |
| $2$ among the integers | yes | no |
| $2$ on the clock with eight hours | no, $2 \cdot 4 = 0$ | no |

[^three]: ![three]
  Above: times $3$ on the clock with eight hours. Every hour is reached exactly once. In the middle: times $2$ among the integers, drawn from $0$ on. No two lines end at the same number, but the odd numbers are missed. Below: times $2$ on the clock with eight hours.

The fourth line, inverted but not cancelled, does not occur, as we have just seen. But look once more at the reason. It used $ba = 1$, and not $ab = 1$. If a ring is not commutative, and $a$ has an inverse on one side only, [the two orders can differ](/read/dev.ring.cancel.one-shift.the-lost-constant).

::drills cancel

## Room for a second function

Whether something can be cancelled also depends on what else is there. Let us calculate with real functions on the interval from $0$ to $1$, [value by value][^values]. The number one is here the constant function $1$, and the number zero is the constant function $0$.

[^values]: $(f + g)(x) = f(x) + g(x)$ and $(fg)(x) = f(x)g(x)$. [This gives a commutative ring](/atom/ring.divisors.functions).

First allow all functions, however wild. If $f$ is never $0$, then $1/f$ is its inverse. If $f$ is $0$ at even a single point $p$, take the function $g$ that is $1$ at $p$ and $0$ everywhere else. Then $fg = 0$. So every function other than $0$ is a unit or a zero divisor, and there is nothing between.

Now allow only the *continuous* functions. Such a $g$, with a single needle, is no longer allowed.

:::pause
Is the function $x - \tfrac12$ a unit among the continuous functions? Is it a zero divisor?
+++
It is not a unit, since $(x - \tfrac12)g(x)$ is $0$ at $x = \tfrac12$, whatever $g$ is, and so the product is not the function $1$.

Suppose that $(x - \tfrac12)g(x) = 0$ for all $x$. Then $g$ is $0$ at every point other than $\tfrac12$. As $g$ is continuous, it is $0$ at $\tfrac12$ too. So $g = 0$, and $x - \tfrac12$ is not a zero divisor. It can be cancelled, and one cannot divide by it.
:::

A function that is killed by a continuous $g \ne 0$ has to leave room for $g$. If $g$ is not $0$ at some point $p$, then by continuity it is not $0$ on a whole interval around $p$, or on one side of $p$ if $p$ is an end. If $fg = 0$, then $f$ is zero on this whole interval. And if $f$ is zero from $c$ to $d$, with $c < d$, then [a small bump fits in there][^bumps].

[^bumps]: ![bumps]
  Above: two functions, neither of them $0$, whose product is $0$. Below: a function with a single zero.

:::atom ring.cancel.function-divisors | Which continuous functions can be cancelled?
Let $a < b$, and let $f \ne 0$ be a continuous real function on the interval from $a$ to $b$. In the ring of these functions

- $f$ is a unit if and only if it has no zero, since then $1/f$ is continuous,
- $f$ is a zero divisor if and only if it is zero on some interval from $c$ to $d$ with $c < d$.
:::

::drills functions

## Signs and cuts

Let us solve $f^2 = 1$ among functions. At each point the value has the square $1$, and the real numbers are a field. So the value is $1$ or $-1$ at each point, and among all functions one may choose freely at each point anew. To choose a solution is to [cut the interval into two parts][^cut], the one where $f$ is $1$ and the one where it is $-1$. (One of them may be empty.) A continuous function cannot jump. On an interval it is $1$ everywhere or $-1$ everywhere, and we are back at two solutions.

[^cut]: ![cut]
  A square root $f$ of one, for functions on nine points, and below it $e = \tfrac12(1 + f)$.

A cut can also be written down in another way: by the function $e$ that is $1$ on the first part and $0$ on the second. Here $e^2 = e$. An element with this property is called an [*idempotent*][^idem]. From $f$ one gets $e = \tfrac12(1 + f)$, and back again $f = 2e - 1$.

[^idem]: More about them where [one element with $e^2 = e$ cuts a commutative ring into two](/read/dev.ring.splitting.idempotent.one-element).

:::pause
Now forget the functions. Let $x$ be any element of any ring in which $2 = 1 + 1$ has an inverse, which we write $\tfrac12$. Put $e = \tfrac12(1 + x)$. Calculate $e^2 - e$. What do you find? Did you need a commutative ring?
+++
$$\begin{aligned} e^2 - e &= \tfrac14(1 + 2x + x^2) - \tfrac14(2 + 2x) \\ &= \tfrac14(x^2 - 1) . \end{aligned}$$

So $e^2 = e$ if and only if $x^2 = 1$. The ring need not be commutative. The number $2$ commutes with everything, since $2r = r + r = r2$. So does its inverse: multiply $2r = r2$ by $\tfrac12$ on both sides. No other elements had to change places.
:::

:::atom ring.cancel.square-roots | Square roots of one and idempotents
Let $R$ be a ring, commutative or not, in which $2$ has an inverse. Then $x \mapsto \tfrac12(1 + x)$ is a bijection from the elements $x$ with $x^2 = 1$ to the elements $e$ with $e^2 = e$. The way back is $e \mapsto 2e - 1$.
:::

*The clock with fifteen hours.* Here $\tfrac12$ is $8$, as $2 \cdot 8 = 16$. The square roots of one are $1, 4, 11, 14$, and $x \mapsto 8(1 + x)$ sends them to $1, 10, 6, 0$. Indeed $10 \cdot 10 = 100$ leaves the remainder $10$, and $6 \cdot 6 = 36$ leaves $6$. Why are there four? An hour of this clock is as good as [a pair of remainders][^pairs], one on division by $3$ and one on division by $5$. Its square is $1$ if and only if both remainders have the square $1$. As $3$ and $5$ are primes, [the clocks with $3$ and with $5$ hours are fields](/atom/ring.residues.prime-field), so each remainder is $1$ or $-1$. [A square root of one is a pair of signs][^signs].

[^pairs]: Because $3$ and $5$ have no common factor greater than $1$. [Which pairs of remainders occur?](/read/dev.ring.crt.pair.which-remainders-occur)

[^signs]: ![signs]
  The numbers $0$ to $14$, placed by their remainders on division by $3$ and by $5$. The four square roots of one are filled.

*The matrices.* The matrix with the entries $t, 1 - t^2, 1, -t$ keeps the vector $(1 + t, 1)$ as it is, and it turns the vector $(t - 1, 1)$ into its negative. So it is [a mirror, and for $t \ne 0$ it hangs askew][^mirror]. Its idempotent $e$ keeps the first vector and sends the second to $0$. Each choice of two different directions, one to keep and one to reverse, gives a mirror whose square is $1$. So it is no wonder that there are infinitely many.

[^mirror]: ![mirror]
  Here $t = \tfrac12$. Points on the thick line stay. Every other point crosses it in the direction of the arrows, and ends as far behind it as it was before it.

*The clock with eight hours.* It has four square roots of one, and only two idempotents, $0$ and $1$. This does not contradict the statement above, since on this clock $2$ has no inverse.

::drills cuts

:::recall guess
This was your guess about the clocks. What do you say now about $27$, about $33$, about $24$?
:::

:::pause
How many hours have the square one on the clocks with $27$, with $33$ and with $24$ hours?
+++
On the clock with $27$ hours there are two, $1$ and $26$, although $27$ is not a prime. For $27$ divides $(x - 1)(x + 1)$. The two factors differ by $2$, so not both are divisible by $3$, and $27$ divides one of them.

On the clock with $33$ hours there are four, one for each pair of signs at $3$ and $11$. On the clock with $24$ hours there are eight: four remainders on division by $8$, and two on division by $3$, and all pairs occur, since $8$ and $3$ have no common factor greater than $1$.

In general, one can show that more than two hours have the square one unless $n$ is $1$, $2$, $4$, a power of an odd prime, or twice such a power.
:::

::live ring-cancel/own-roots show=signs

:::write whole-proof proof | Halves and signs, with nothing in front of you
Let $R$ be a ring, not necessarily commutative, in which $2$ has an inverse $h$. Prove that $x \mapsto h(1 + x)$ is a bijection from the solutions of $x^2 = 1$ to the solutions of $e^2 = e$. Then find a ring in which the two equations have different numbers of solutions.
+++ hint
Show first that $h$ commutes with every element. Multiply $2r = r2$ by $h$ on both sides.
+++ hint
You need three things: a solution goes to a solution, the map $e \mapsto 2e - 1$ sends solutions back to solutions, and each map undoes the other.
+++
For every $r$ we have $2r = r + r = r2$. Multiplying by $h$ on the left and on the right gives $rh = hr$. So $2$ and $h$ commute with everything.

Let $x^2 = 1$ and $e = h(1 + x)$. Then $e^2 = h^2(1 + 2x + x^2) = h^2(2 + 2x) = h(1 + x) = e$.

Let $e^2 = e$ and $x = 2e - 1$. Then $x^2 = 4e^2 - 4e + 1 = 1$.

The maps undo each other: $2h(1 + x) - 1 = x$, and $h(1 + 2e - 1) = h2e = e$. So both are bijections.

If $2$ has no inverse, the formula cannot be written down, and the numbers of solutions may differ. On the clock with eight hours there are four and two. On the clock with two hours $x^2 = 1$ has the one solution $1$, but $e^2 = e$ has the two solutions $0$ and $1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When a familiar proof gives a false result, put the counterexample into it and read on until a line breaks.
- Stop at the word *cancel*. It is allowed for $a$ if $a$ kills nothing but $0$.
- To cancel is less than to divide. The integers and the continuous functions show the difference.
- An element of a ring is also a map, $x \mapsto ax$. Questions about $a$ become questions about this map.
- Where $2$ has an inverse, the solutions of $x^2 = 1$ are the idempotents in disguise. Among all real functions on a set they are choices of a sign at each point, on the clock with fifteen hours choices of a sign modulo $3$ and another one modulo $5$. Two independent choices already give four solutions. Among the continuous functions on an interval one sign has to serve for all points, and there are only two.
:::

## Problems

:::write wilson proof | A product of all hours
Let $p$ be a prime. On the clock with $p$ hours multiply all hours except $0$. Show that the result is $-1$, that is, that $p$ divides $1 \cdot 2 \cdots (p - 1) + 1$. What do you get on the clock with eight hours, if you multiply all units?
+++ hint
$\mathbb{Z}/p$ is a field. Put each hour next to its inverse. Which hours are their own partners?
+++
The ring $\mathbb{Z}/p$ [is a field](/atom/ring.residues.prime-field), so each hour $x \ne 0$ has exactly one inverse, which is not $0$ either. The hours with $x \cdot x = 1$ are their own inverses. A field is an integral domain, so these are only $1$ and $-1$. All others fall into pairs $x, y$ with $xy = 1$ and $x \ne y$. In the product each pair contributes $1$. What is left is $1 \cdot (-1) = -1$. For $p = 2$ there is only the hour $1$, and there $1 = -1$.

On the clock with eight hours the units are $1, 3, 5, 7$. Each is its own inverse, so there are no pairs, and the product is $105$, which leaves the remainder $1$.

The first statement is known as Wilson's theorem.
:::

The second problem is for readers who know topological spaces and continuous maps between them.

::problem x.ring.cancel.connected
