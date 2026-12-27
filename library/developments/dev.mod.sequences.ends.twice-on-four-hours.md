---
id: dev.mod.sequences.ends.twice-on-four-hours
title: What does it mean that an arrow kills exactly what arrives?
status: draft
commission: the reading "arrives-and-dies" of the inquiry "sequences" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.mod.sequences.ends.twice-on-four-hours/checks/
mathematics: dev.mod.sequences.ends.twice-on-four-hours/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Take a clock with four hours, $0, 1, 2, 3$. After $3$ comes $0$ again. Double each hour. You get $0, 2, 0, 2$. So only $0$ and $2$ [arrive][^four].

Now double once more. Which hours become $0$? Again $0$ and $2$. The second doubling kills *exactly* what the first one has brought.

Is this always so? Take a clock with eight hours. Doubling brings $0, 2, 4, 6$. But a second doubling kills only $0$ and $4$. The hours $2$ and $6$ arrive and survive.

[^four]: ![four]
  Three copies of the clock with four hours. Dark: the start. Each arrow doubles. Green: what arrives. All of it, and nothing else, goes to $0$ in the next step.

:::write guess line
On a clock with twelve hours the first arrow multiplies by $3$. By which number should the second arrow multiply, so that it kills exactly what arrives? Is there more than one such number?
:::

## Two halves of one sentence

A clock with $n$ hours is the group $\mathbb{Z}/n$ of the remainders modulo $n$, with addition. Each arrow is a map that respects addition. We say all of this for [modules][^module]. Whoever knows only commutative groups may think of these.

[^module]: A *module* over a ring $R$ is a commutative group whose elements can be multiplied by the elements of $R$, with the usual laws. A map is *linear* if it respects sums and these multiples. For $R = \mathbb{Z}$ modules are just commutative groups, and over a field they are vector spaces. [More about modules](/read/dev.mod.first.action.what-a-ring-does).

For a linear map $f : A \to B$ two sets are of interest. The *image* $f(A)$ consists of all that arrives in $B$. The *kernel* $\ker f$ consists of all $a$ in $A$ with $f(a) = 0$, of all that dies.

:::atom mod.exact.sequence | Exact sequences
Two linear maps $A \xrightarrow{f} B \xrightarrow{g} C$ in a row are *exact at $B$* if $f(A) = \ker g$.

A longer sequence of maps is *exact* if it is exact at every place that has an arrow to it and an arrow from it.
:::

:::aloud
$\ker f$ | the kernel of f
$A \xrightarrow{f} B \xrightarrow{g} C$ | f from A to B, then g from B to C
$f(A) \subseteq \ker g$ | f of A is contained in the kernel of g
:::

The equation has two halves. "$f(A) \subseteq \ker g$" says that everything that arrives dies. In other words, $g(f(a)) = 0$ for all $a$. "$f(A) \supseteq \ker g$" says that nothing dies except what has arrived.

:::pause
On the clock with eight hours let both arrows multiply by $4$. Which half is true, and which is false?
+++
$0$ and $4$ arrive. The hours $0, 2, 4, 6$ die, since $4 \cdot 2 = 8$ is $0$. So everything that arrives dies, but $2$ and $6$ die without having arrived. With doubling on the same clock it was the other way round.
:::

:::recall guess
On the clock with twelve hours $0, 3, 6, 9$ arrive. Multiplication by $4$ kills exactly these, for $4x$ is a multiple of $12$ exactly when $x$ is a multiple of $3$. Multiplication by $8$ does the same.
:::

::drills middle

::live mod-seq/passes

## A zero at the end

Now a small trick with a large effect. Let $0$ also be the name of the module that has only the element $0$. There is exactly one linear map from it to $A$, and exactly one from $A$ to it. So one can put zeros at the ends of a sequence without choosing anything.

:::pause
What does it say about $f$ that $0 \to A \xrightarrow{f} B$ is exact at $A$? And what does it say that $A \xrightarrow{f} B \to 0$ is exact at $B$?
+++
From $0$ only the element $0$ arrives in $A$. So the first says $\ker f = \{0\}$. If $f(a) = f(a')$, then $a - a'$ is in the kernel, so $a = a'$. The map $f$ is injective, and conversely an injective map kills only $0$.

In the second, the map $B \to 0$ kills everything. So all of $B$ must arrive: $f$ is surjective.
:::

:::atom mod.sequences.ends | What a zero says
- $0 \to A \xrightarrow{f} B$ is exact exactly when $f$ is injective.
- $A \xrightarrow{f} B \to 0$ is exact exactly when $f$ is surjective.
- $0 \to A \xrightarrow{f} B \to 0$ is exact exactly when $f$ is bijective.
- $0 \to A \to 0$ is exact exactly when $A$ has only the element $0$.
:::

So three different words, injective, surjective and "the image is the kernel", have become one. One reads them off from the place at which they stand.

## Every map has two shadows

Many maps are neither injective nor surjective. How far are they from it? Take the map $x \mapsto 8x$ on the clock with twelve hours. It kills $0, 3, 6, 9$. This is the kernel, and it says how much is lost. The hours $0, 4, 8$ arrive. And what does not arrive? One cannot simply take the other nine hours, for $0$ is not among them, and so they form no module. One takes [the classes modulo what arrives][^quotient].

[^quotient]: For a submodule $N$ of $B$ two elements are in the same class if their difference is in $N$. The classes form the module $B/N$, and $b \mapsto b + N$ is a surjective linear map that kills exactly $N$. [More about quotients](/read/dev.grp.cosets.quotient-group.cosets-form-a-group).

The *cokernel* of $f : A \to B$ is the quotient $B / f(A)$. It has only one element exactly when $f$ is surjective. With kernel and cokernel [each map stands in the middle][^ovals] of an exact sequence:

$$0 \to \ker f \to A \xrightarrow{f} B \to B/f(A) \to 0 .$$

[^ovals]: ![ovals]
  The map $f$ with its kernel on the left and its cokernel on the right. In each box the part that arrives is shaded, and it is the part that dies in the next step.

:::pause
Check the four places. Which map is meant by each arrow without a name?
+++
The arrow from $0$ and the arrow to $0$ leave no choice. The arrow to $A$ is the inclusion of the kernel. It is injective, and what arrives in $A$ is $\ker f$, just what $f$ kills. The arrow after $f$ is $b \mapsto b + f(A)$. It kills $f(A)$, just what arrives in $B$, and it is surjective.
:::

For our map the cokernel has $12 : 3 = 4$ elements, and so has the kernel. This is no accident for a map from a finite module to itself: the image has $|A| : |\ker f|$ elements, and so there are $|\ker f|$ classes modulo it.

You know such sequences from elsewhere. Take a [system of linear equations](/read/dev.lin.systems.obstruction.no-solution) $f(x) = b$. The kernel says how many solutions there are, if there is one. The cokernel says what can stand in the way of a solution: there is one exactly when the class of $b$ is $0$.

Or let $S$ consist of all functions $\mathbb{R} \to \mathbb{R}$ that can be differentiated as often as one likes, and let $f : S \to S$ be the derivative. The constant functions die, and nothing else. And every such function arrives, for it has an antiderivative. So

$$0 \to \mathbb{R} \to S \xrightarrow{\ \frac{d}{dx}\ } S \to 0$$

is exact. Here a number goes to the constant function with this value.

::drills ends

::live mod-seq/shadows

## What exactness is good for

If $A \xrightarrow{f} B \xrightarrow{g} C$ is exact, one can ask of an element $b$ in $B$: do you come from $A$? One need not search in $A$. It is enough to look whether $g(b) = 0$. *Exactness turns a search into a test.*

If also a $0$ stands at the left end, the same test works for whole maps.

:::pause
Let $0 \to A \xrightarrow{f} B \xrightarrow{g} C$ be exact, and let $h : M \to B$ be a linear map such that $g(h(m)) = 0$ for all $m$. Show that there is exactly one linear map $k : M \to A$ with $f(k(m)) = h(m)$ for all $m$.
+++
Each $h(m)$ dies under $g$, so it comes from $A$. Since $f$ is injective, it comes from exactly one element, and this must be $k(m)$. The map $k$ is linear: $f$ sends $k(m + m')$ and $k(m) + k(m')$ to the same element $h(m) + h(m')$, so they are equal. In the same way $k(rm) = r k(m)$.
:::

And on the other side? Let $A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be exact. Which linear maps $h : B \to M$ come from a map on $C$? If $h(b) = k(g(b))$ for all $b$, then $h(f(a)) = k(g(f(a))) = 0$ for all $a$. This is already the whole test: if $h(f(a)) = 0$ for all $a$, then there is exactly one linear map $k : C \to M$ with $k(g(b)) = h(b)$. You will prove this below.

An example: how can one map the clock with four hours to a commutative group $M$, so that sums go to sums? From $\mathbb{Z} \xrightarrow{4} \mathbb{Z} \to \mathbb{Z}/4 \to 0$ one reads the answer. A linear map from $\mathbb{Z}$ is given by the element $m$ to which $1$ goes, and the test is $4m = 0$. So the linear maps from $\mathbb{Z}/4$ to $M$ correspond to the elements $m$ of $M$ with $4m = 0$.

::drills maps

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Exact at a place means: what arrives is what dies in the next step.
- That everything that arrives dies is only half of it. The other half is that nothing else dies.
- $0$ on the left says injective, $0$ on the right says surjective.
- Every map has a kernel and a cokernel, and with them it stands in an exact sequence. The kernel says what is lost, and the cokernel says what is not reached.
- Exactness turns "do you come from there?" into "do you die here?". This works for elements, and with a $0$ at the left end also for whole maps.
:::

:::write whole-proof proof | A map out of the end, from memory
Let $A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be exact, and let $h : B \to M$ be linear with $h(f(a)) = 0$ for all $a$ in $A$. Show that there is exactly one linear map $k : C \to M$ with $k(g(b)) = h(b)$ for all $b$ in $B$. Say where you use exactness at $B$, and where at $C$.
+++ hint
To find $k(c)$, choose some $b$ with $g(b) = c$. What if you had chosen another one?
+++
By exactness at $C$ the map $g$ is surjective. So for each $c$ there is a $b$ with $g(b) = c$, and $k(c)$ must be $h(b)$. So there is at most one such map.

Let $g(b) = g(b')$. Then $g(b - b') = 0$. By exactness at $B$ there is an $a$ with $f(a) = b - b'$. So $h(b) - h(b') = h(f(a)) = 0$. So $k(c) = h(b)$ does not depend on the choice of $b$.

$k$ is linear: if $g(b) = c$ and $g(b') = c'$, then $g(b + b') = c + c'$ and $g(rb) = rc$. So $k(c + c') = h(b + b') = k(c) + k(c')$ and $k(rc) = h(rb) = r k(c)$.
:::

## Problems

:::write two-multiplications proof | Which two numbers fit?
Let $n \ge 1$, and let $a$ and $b$ be positive integers. On the clock $\mathbb{Z}/n$ the first arrow multiplies by $a$ and the second by $b$.

1. Let $n = ab$. Show that $\mathbb{Z}/n \xrightarrow{a} \mathbb{Z}/n \xrightarrow{b} \mathbb{Z}/n$ is exact in the middle.
2. Now let $n$ be any number. How many hours arrive, and how many die? Find a condition on $\gcd(a, n)$ and $\gcd(b, n)$ that is true exactly when the sequence is exact in the middle.
3. For which $n$ is there a number $a$ such that the sequence with $b = a$ is exact?
+++ hint
The multiples of $a$ in $\mathbb{Z}/n$ are the multiples of $\gcd(a, n)$.
+++
1. What arrives are the multiples of $a$. The hour $x$ dies if $ab$ divides $bx$, that is, if $a$ divides $x$. These are the same.
2. Let $d = \gcd(a, n)$ and $e = \gcd(b, n)$. The multiples of $a$ in $\mathbb{Z}/n$ are the multiples of $d$, for $d = ua + vn$ with integers $u$, $v$. There are $\frac{n}{d}$ of them. The image of the second map has $\frac{n}{e}$ elements for the same reason, so its kernel has $e$. If the sequence is exact, then $\frac{n}{d} = e$, so $de = n$. Conversely, let $de = n$. Then $ab$ is a multiple of $de = n$, so everything that arrives dies. And as many arrive as die. So the two sets are equal.
3. By the second part $\gcd(a, n)^2 = n$ is needed, so $n$ is a square. If $n = d^2$, one can take $a = d$.
:::

:::write derivative-modulo proof | Derivatives with few numbers
Let $F$ be a field and $F[x]$ the vector space of the polynomials with coefficients in $F$. Let $D : F[x] \to F[x]$ be the derivative, defined by $D(1) = 0$, $D(x^n) = n x^{n-1}$ for $n \ge 1$, and linearity.

1. Let $F = \mathbb{R}$. Show that $0 \to F \to F[x] \xrightarrow{D} F[x] \to 0$ is exact, where the first map sends a number to the constant polynomial.
2. Let $F$ have two elements, $0$ and $1$, with $1 + 1 = 0$. Is the sequence from the first part still exact? Show that $F[x] \xrightarrow{D} F[x] \xrightarrow{D} F[x]$ is exact in the middle.
3. Let $F$ be the field with the three elements $0, 1, 2$, calculated modulo $3$. Which power of $D$ must one take as the first arrow, so that $D$ kills exactly what arrives?
+++ hint
What does $D$ do with $x^0, x^1, x^2, x^3, x^4$ in each case?
+++
1. Only the number $0$ goes to the polynomial $0$, so the first map is injective. If $D(a_0 + a_1 x + \dots + a_n x^n) = 0$, then $k a_k = 0$ for all $k \ge 1$, so $a_k = 0$. Only the constants die, and these are what arrives from $F$. And $x^n = D\big(\frac{x^{n+1}}{n + 1}\big)$, so everything arrives.
2. No. Now $D(x^2) = 2x = 0$, though $x^2$ is not constant, and $x$ does not arrive. In general $D$ sends $x^n$ to $0$ if $n$ is even, and to $x^{n-1}$ if $n$ is odd. So the polynomials with only even powers die, and exactly these arrive. It is like doubling on the clock with four hours.
3. $D^2$. $D$ sends $x^n$ to $n x^{n - 1}$, and this is $0$ exactly when $3$ divides $n$. So the polynomials in $1, x^3, x^6, \dots$ die. And $D^2(x^n) = n(n-1) x^{n-2}$ is not $0$ only if $n$ leaves the remainder $2$, and then it is $2 x^{n-2}$, where $3$ divides $n - 2$. So exactly the same polynomials arrive.
:::
