---
id: dev.ring.spec.touching.what-odd-primes-know
title: Which primes touch a given set of primes?
status: draft
commission: the reading "what-open-sets-mean" of the inquiry "spectrum" in docs/proposals/levels/designs/spectrum.yaml (issue 1632)
mathematics: dev.ring.spec.touching.what-odd-primes-know/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A whole number is divisible by $3$, by $5$, by $7$, by $11$ and so on, by [every odd prime number][^odd]. Must it be even?

[^odd]: ![odd]
  The prime numbers. Something is known at the dark ones, and the question is about the ringed one.

:::pause yes
Nothing was said about $2$. Must the number be even all the same?
+++
Yes. A number $n \ne 0$ is not divisible by a prime number greater than $|n|$, and there are always such primes. So only $0$ is divisible by all odd primes, and $0$ is even.
:::

So all odd primes together know something about $2$: a number that is divisible by all of them cannot be odd. The three primes $3$, $5$ and $7$ do not, for $105$ is divisible by each of them, and it is odd. The primes greater than a thousand do again, although a thousand is far away from $2$.

:::write guess line
When a set of primes knows something about $2$, cut it into two parts. Must one of the two parts know it already? Or can two sets know something together that neither of them knows alone? Guess.
:::

## Zero at all of them

Let $R$ be a commutative ring. Its [points][^points] are its prime ideals, and an element $a$ is *zero at* the point $P$ if $a$ lies in $P$. The points of $\mathbb{Z}$ are the ideals $(p)$ for the prime numbers $p$, and one more, the ideal $(0)$. An integer is zero at $(p)$ if $p$ divides it. At $(0)$ only the integer $0$ is zero.

[^points]: An ideal $P \ne R$ is *prime* if a product $ab$ lies in $P$ only if $a$ or $b$ does. Then $R/P$ lies in a field, and the class of $a$ is the value of $a$ at $P$. [What is the value of a ring element at a point?](/read/dev.ring.points.first.what-is-a-value)

What the odd primes know about $2$ can now be said for every ring. A point $P$ *touches* a set $A$ of points if every element of $R$ that is zero at all points of $A$ is also zero at $P$.

So $(2)$ touches the set of all odd primes. It does not touch $\lbrace (3), (5), (7) \rbrace$, and $105$ is a *witness* for this. It is zero on the set, that is, at all of its points, and it is not zero at $(2)$.

:::pause
Which points of $\mathbb{Z}$ touch the set $\lbrace (0) \rbrace$, and which sets does $(0)$ touch?
+++
Only the integer $0$ is zero at $(0)$, and $0$ is zero everywhere. So *every* point touches $\lbrace (0) \rbrace$.

In the other direction, $(0)$ touches $A$ if only $0$ is zero at all points of $A$. This is so if $A$ contains $(0)$ or infinitely many of the other points. It is not so for finitely many points $(p_1), \dots, (p_k)$, since the product $p_1 \cdots p_k$ is not $0$. In particular $(5)$ touches $\lbrace (0) \rbrace$, but $(0)$ does not touch $\lbrace (5) \rbrace$.
:::

In the same way we find everything that a set of points of $\mathbb{Z}$ knows. If it contains $(0)$ or is infinite, then every point touches it. If it consists of finitely many points $(p_1), \dots, (p_k)$, then the number $p_1 \cdots p_k$ is zero at these points and at no others. So only the points of the set touch it.

::drills know

::live ring-spec/touch

## Is this a space?

The word *touch* is borrowed. In a space a point touches a set if every neighbourhood of the point contains a point of the set, and the points that touch a set $A$ form its closure. [Closures obey four rules][^rules], and any operation that obeys them comes from exactly one topology. So we have to test our new touching. Let $c(A)$ be the set of all points of $R$ that touch $A$.

[^rules]: No point touches the empty set. Every point of $A$ touches $A$. What touches $c(A)$ touches $A$. What touches $A \cup B$ touches $A$ or $B$, and conversely. [Which points does a set touch?](/read/dev.top.nearness.touching.from-outside)

*Nothing touches the empty set.* Every element of $R$ is zero at all points of the empty set, since there are none. In particular $1$ is. But $1$ is zero at no point $P$, because $P \ne R$.

*Every point of $A$ touches $A$.* This is clear.

*Adding the touching points a second time adds nothing.* If an element is zero on $A$, then it is zero on $c(A)$, by the definition of $c(A)$. So it is zero at every point that touches $c(A)$, and such a point touches $A$ too.

The fourth rule is about two sets $A$ and $B$. What touches one of them touches $A \cup B$, for an element that is zero on both is zero on the one. But what if a point touches $A \cup B$? This was the question about the two parts.

So far we used of the points only that $1$ is not zero there. Then why insist on prime ideals? Let us be generous and take every ideal of $\mathbb{Z}$ other than $\mathbb{Z}$ itself as a point, also $(6)$. An integer is zero at $(6)$ if $6$ divides it.

:::pause
Does $(6)$ touch the set $\lbrace (2), (3) \rbrace$? Does it touch $\lbrace (2) \rbrace$ or $\lbrace (3) \rbrace$?
+++
An integer that is zero at $(2)$ and at $(3)$ is divisible by $6$. So $(6)$ touches the two together. But $2$ is zero at $(2)$ and not at $(6)$, and $3$ is zero at $(3)$ and not at $(6)$. So $(6)$ touches neither of them alone.
:::

Here two sets [know something together that neither knows alone][^six], and the fourth rule is broken. So with $(2)$, $(3)$ and $(6)$ as points this touching is not that of any space. What went wrong at $(6)$? The two witnesses $2$ and $3$ are not zero there, but their product is.

[^six]: ![six]
  The arrow goes from the point that touches to what it touches. If $(6)$ were a point, it would touch the two points together and neither of them alone.

:::pause
Let $P$ be a prime ideal that touches neither $A$ nor $B$. Find one element that shows that $P$ does not touch $A \cup B$.
+++
There is an element $f$ that is zero on $A$ and not at $P$, and an element $g$ that is zero on $B$ and not at $P$. [The product $fg$][^fg] is zero at every point of $A$ and at every point of $B$. It is not zero at $P$, because $P$ is prime.
:::

[^fg]: ![witness]
  Each witness is zero on its own set, and not at $P$. The product is zero on both sets.

So for prime ideals the fourth rule holds, and the four rules give a topology.

:::atom ring.spec.touching | The primes form a space
Let $R$ be a commutative ring. For a set $A$ of prime ideals of $R$ let $c(A)$ be the set of all prime ideals that touch $A$. There is exactly one topology on the set of all prime ideals in which $c(A)$ is the closure of $A$, for every $A$.
:::

This space is called the [*spectrum*](/atom/ring.spec.prime) of $R$ and is written $\operatorname{Spec} R$.

:::aloud
$\operatorname{Spec} R$ | spec R, the space of the primes of R
$c(A)$ | c of A, the closure of A
:::

:::recall guess
For prime ideals one of the two parts knows it already. If all odd primes are cut into two parts, one part is infinite, and it knows as much as the whole.
:::

:::note
*Not every other ideal does harm.* The proof uses that $P$ is prime. It does not follow that the rule must fail with any other ideal as an additional point. The last problem is about this.
:::

::drills primes-only

## One point can touch another

On a line or in the plane, a point touches a set with one element only if it is that element. Here it is different. A point $P$ touches $\lbrace Q \rbrace$ if every element that is zero at $Q$ is zero at $P$. This says that

$$Q \subseteq P .$$

So [who touches whom][^pre] is inclusion, read backwards. The set $\lbrace P \rbrace$ is closed exactly if no other prime ideal contains $P$. This means that $P$ is a maximal ideal, since [every ideal other than $R$ lies in a maximal one][^above], and maximal ideals are prime.

[^pre]: For a space with finitely many points this relation determines the whole topology. [What is a topology on a finite set?](/read/dev.top.nearness.preorders.arrows-between-points)

[^above]: We quote [this theorem](/atom/ring.maximal.above). In general its proof uses Zorn's lemma. For $\mathbb{Z}$ it says that every $n \ge 0$ other than $1$ has a prime divisor.

In $\operatorname{Spec} \mathbb{Z}$ the points $(p)$ are closed. The point $(0)$ is not. Its closure is the whole space, so it is [spread over all of it][^stripe].

[^stripe]: ![stripe]
  The space of the primes of $\mathbb{Z}$. The pale stripe is the one point $(0)$, which every other point touches.

:::atom ring.spec.eg-integers | The closed sets of the primes of $\mathbb{Z}$
The closed sets of $\operatorname{Spec} \mathbb{Z}$ are the whole space and all finite sets of points $(p)$, where $p$ is a prime number.
:::

So an open set is empty, or it contains $(0)$ and all but finitely many of the points $(p)$. Any two open sets that are not empty meet. In such a space one cannot separate two points as one does on the line.

A smaller example has only two points. Let $\mathbb{Z}_{(5)}$ be the ring of the fractions whose denominator in lowest terms is not divisible by $5$. An element other than $0$ is $5^k u$ with $k \ge 0$ and with some $u$ that has an inverse. So every ideal other than $(0)$ consists of the multiples of some $5^k$, with the smallest $k$ that occurs in it, and among these [only $(5)$ is prime][^five]. The points are $(0)$ and $(5)$, and $(5)$ touches $\lbrace (0) \rbrace$, but not the other way round. This is the space with two points, one of them open, [in which the maps from any space tell all open sets of that space](/read/dev.top.sierpinski.restore.two-point-maps).

[^five]: ![two]
  For $k = 0$ the ideal is the whole ring. For $k \ge 2$ it contains $5 \cdot 5^{k-1}$ and neither factor. In the picture the dark point is closed, and it touches the other one.

::drills space

## Closed sets are what equations describe

Let $E$ be any set of elements of $R$, and take all points at which all elements of $E$ are zero, the *common zeros* of $E$. This set is closed: if $P$ touches it, then each element of $E$, being zero on it, is zero at $P$.

Every closed set arises in this way. If $c(A) = A$, let $E$ consist of all elements that are zero on $A$. The points at which they are all zero are those that touch $A$, by definition, and so they are the points of $A$. *The closed sets are the sets of common zeros.* For curves in the plane one is used to this, since a circle is described by an equation.

For a single element $a$ one writes $V(a)$ for the set of the points at which $a$ is zero, and $D(a)$ for the set of the points at which it is not. So [$D(a)$ is open](/atom/ring.spec.open). If a set is the complement of the common zeros of $E$, it is the union of the sets $D(a)$ with $a$ in $E$. So every open set is a union of such sets.

:::aloud
$V(a)$ | V of a, where a is zero
$D(a)$ | D of a, where a is not zero
:::

:::pause
What is $D(a) \cap D(b)$?
+++
It is $D(ab)$. If $ab$ is zero at a prime ideal, then $a$ or $b$ is zero there, and conversely.
:::

## No common zero

The integers $36$, $100$ and $225$ [have no common zero][^cover]. The first two are both zero at $(2)$, the first and the last at $(3)$, and the last two at $(5)$, but nowhere are all three zero. How would you prove this to somebody who does not want to hear anything about prime numbers? By one line:

$$225 + 100 - 9 \cdot 36 = 1 .$$

At a common zero the left side would be zero, and $1$ is zero nowhere.

[^cover]: ![cover]
  Each row shows where the number is zero, with a dark dot. No column is dark three times. At $(0)$ none of the three numbers is zero.

Such an equation is a certificate. Whoever has it can check it without knowing a single point of the ring. But is there always one? It might happen that certain elements have no common zero, and that there is no equation either.

:::pause
Let $f_1, \dots, f_m$ be elements of $R$ such that $1$ is not of the form $r_1 f_1 + \cdots + r_m f_m$. Find a point at which they are all zero. Which ideal would you begin with?
+++
The sums $r_1 f_1 + \cdots + r_m f_m$ form an ideal that contains all the $f_i$. It does not contain $1$, so it is not $R$. Therefore it lies in a maximal ideal. This is a prime ideal, so it is a point, and all $f_i$ are zero there.
:::

The argument is the same for infinitely many elements, if one takes all finite sums.

:::atom ring.spec.cover | A point or an equation
Let $R$ be a commutative ring and let $f_i$, for $i$ in some set $I$, be elements of $R$. They have no common zero in $\operatorname{Spec} R$ if and only if there are finitely many of them, $f_{i_1}, \dots, f_{i_m}$, and elements $r_1, \dots, r_m$ of $R$ with

$$r_1 f_{i_1} + \cdots + r_m f_{i_m} = 1 .$$

Here $m = 0$ is allowed, and the empty sum is $0$.
:::

So either there is a point, or there is an equation that shows why there is none. And the equation is always finite: if infinitely many elements have no common zero, [then already finitely many of them have none][^compact].

[^compact]: In terms of open sets: if the sets $D(f_i)$ cover the space, then finitely many of them do. For the continuous functions on an interval with both its ends, and the numbers of the interval as points, [the same is a theorem about the line](/read/dev.ring.points.functions.a-space-from-its-ring). Here it holds because there is an equation, and a sum has finitely many terms.

::drills equations

::live ring-spec/equation

:::write whole-proof proof | The rule for two sets, from memory
Let $R$ be a commutative ring, and let $A$ and $B$ be sets of prime ideals of $R$. Prove that a prime ideal $P$ touches $A \cup B$ if and only if it touches $A$ or touches $B$. Show by an example in $\mathbb{Z}$ that one direction can fail if of $P$ one knows only that it is an ideal other than the whole ring.
+++ hint
For the harder direction suppose that $P$ touches neither. What does each of the two assumptions give you?
+++
Let $P$ touch $A$, and let $a$ be zero at all points of $A \cup B$. Then $a$ is zero on $A$, so it is zero at $P$. So $P$ touches $A \cup B$. For $B$ it is the same.

Let $P$ touch neither $A$ nor $B$. Then there are $f$ that is zero on $A$ and not at $P$, and $g$ that is zero on $B$ and not at $P$. Each point of $A$ is an ideal that contains $f$, so it contains $fg$. In the same way each point of $B$ contains $fg$. But $f$ and $g$ are not in $P$, and $P$ is prime, so $fg$ is not in $P$. So $P$ does not touch $A \cup B$.

For the example let $P = (6)$, $A = \lbrace (2) \rbrace$ and $B = \lbrace (3) \rbrace$. An integer in both $(2)$ and $(3)$ is in $(6)$. But $2$ is in $(2)$ and not in $(6)$, and $3$ is in $(3)$ and not in $(6)$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To say that a point is close to a set one needs no distance. Ask which functions, or which elements of a ring, are zero on the set, and whether they must be zero at the point.
- To show that a point does not touch a set, give one element that is zero on the set and not at the point.
- If each of two elements is a witness for one part, their product is a witness for the union, as long as the point is a prime ideal.
- Points need not be closed. In a space of prime ideals, $P$ touches $\lbrace Q \rbrace$ exactly if $P$ contains $Q$.
- If elements of a commutative ring are not all zero at any one prime ideal, there is an equation that says so, a finite sum of multiples of them equal to $1$. Look for it.
:::

## Problems

:::write old-touching proof | The old touching
Let $C$ be the ring of all continuous functions $f : \mathbb{R} \to \mathbb{R}$, added and multiplied point by point. For a real number $x$ let $P_x$ be the set of all $f$ in $C$ with $f(x) = 0$. This is a prime ideal, because it is the kernel of the homomorphism $f \mapsto f(x)$ to a field.

Let $S$ be a set of real numbers. Show that $P_x$ touches the set of all $P_s$ with $s$ in $S$ if and only if $x$ touches $S$ on the line, that is, if every open interval around $x$ contains a number of $S$.
+++ hint
If $x$ does not touch $S$, you need a continuous function that is zero on $S$ and not at $x$. Draw it.
+++
An element $f$ of $C$ is zero at $P_s$ exactly if $f(s) = 0$. So the claim is that $x$ touches $S$ if and only if every continuous function that is zero on $S$ is zero at $x$.

Let $x$ touch $S$, and let $f$ be continuous and zero on $S$. If $f(x)$ were not $0$, then $f$ would have no zero in some open interval around $x$. But this interval contains a number of $S$.

Conversely let $x$ not touch $S$. Then for some $d > 0$ there is no number of $S$ between $x - d$ and $x + d$. Let $f(t)$ be the larger one of $0$ and $d - |t - x|$. This function is continuous, it is zero on $S$, and $f(x) = d \ne 0$.

So what we did with rings is what one has always done on the line, said in terms of functions.
:::

:::write euclid proof | A new view of an old theorem
Suppose for a moment that there were only finitely many prime numbers. Which sets of points of $\mathbb{Z}$ would then be closed? Show that there would be an integer $n \ge 2$ that is zero at every point other than $(0)$. Then look at $n + 1$, and find the contradiction.
+++ hint
At which points is $n + 1$ zero? What follows if an integer is zero at no point?
+++
Let $n$ be the product of all prime numbers. Since $2$ is one of them, $n \ge 2$. The number $n$ is zero at all points $(p)$ and not at $(0)$. So the set of all points other than $(0)$ would be closed. In the same way every set that does not contain $(0)$ would be closed, since the product of its primes is zero exactly at its points. The only closed set that contains $(0)$ is always the whole space.

At each point $(p)$ the value of $n + 1$ is $1$, and at $(0)$ it is not zero either. So $n + 1$ has no zero, and there is an $r$ in $\mathbb{Z}$ with $r(n + 1) = 1$. So $n + 1$ is $1$ or $-1$. But $n + 1 \ge 3$. So there are infinitely many prime numbers. The idea is Euclid's. That $(0)$ touches the set of all other points is the same theorem in other words.
:::

The last problem adds one ideal that is not prime to the points of $\mathbb{Z}$, and asks when the fourth rule survives. There $\bigcap A$ is the set of the integers that are zero on $A$, and all of $\mathbb{Z}$ if $A$ is empty.

::problem x.ring.spec.extra-point
