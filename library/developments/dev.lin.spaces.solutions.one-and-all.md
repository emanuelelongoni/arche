---
id: dev.lin.spaces.solutions.one-and-all
title: What does one solution of a linear equation tell about all the others?
status: draft
commission: the reading "one-solution-gives-all" of the inquiry "adding-scaling" in docs/proposals/levels (issue 1297)
checks: dev.lin.spaces.solutions.one-and-all/checks/
mathematics: dev.lin.spaces.solutions.one-and-all/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The fish in a pond double every year, and then $100$ of them are caught. Today there are $100$. Next year there will be $200 - 100 = 100$, and so it goes on for ever.

Now let there be one fish more, $101$. The numbers are $101, 102, 104, 108, 116, \dots$, and after ten years there are more than a thousand. With one fish less they are $99, 98, 96, 92, 84, 68, 36$, and [in the seventh year the pond is empty][^fish].

[^fish]: ![fish]
  The same pond, begun with $101$, with $100$ and with $99$ fish.

One can calculate each list by itself. But look at how far the numbers are from $100$.

:::write guess line
How many fish are there after $n$ years, if there are $100 + c$ today and the pond is not yet empty? Guess in one line.
:::

## Compare with the one that stands still

Let $a_0, a_1, a_2, \dots$ be the numbers of the years, as long as the pond is not empty. The rule is $a_{n+1} = 2a_n - 100$. The list that stands still, $100, 100, 100, \dots$, obeys it too: $100 = 2 \cdot 100 - 100$. Subtract the second equation from the first:

$$a_{n+1} - 100 = 2\,(a_n - 100) .$$

The catch has disappeared. The difference from $100$ just doubles. If it is $c$ at the beginning, it is $c \cdot 2^n$ after $n$ years, and so

$$a_n = 100 + c \cdot 2^n .$$

::live lin-spaces/pond

We found one list by luck, and this gave us all the others. What did we use about the rule? Let us write it so that everything that depends on the list stands on the left: $a_{n+1} - 2a_n = -100$. To a list $a$ belongs a new list $T(a)$, with $a_{n+1} - 2a_n$ at the place $n$. This $T$ is a [linear map][^linear] from the space of all lists to itself. (Negative numbers are allowed in a list, even if a pond has no use for them.) We ask for all $a$ with $T(a) = b$, where $b$ is the list $-100, -100, \dots$.

[^linear]: It respects sums and multiples, $T(v + w) = T(v) + T(w)$ and $T(rv) = rT(v)$. Lists of numbers form a [vector space](/read/dev.lin.spaces.laws.adding-and-scaling).

From now on let $T : V \to Y$ be any linear map, and $b$ any vector of $Y$. Let $v$ and $v'$ be two solutions, $T(v) = b$ and $T(v') = b$. Subtract: $T(v' - v) = b - b = 0$. The right side disappears, whatever it was.

:::atom lin.spaces.kernel-image | Kernel and image
The *kernel* of $T$ is the set $\ker T$ of all $v$ in $V$ with $T(v) = 0$. The *image* of $T$ is the set of all values $T(v)$. The kernel is a subspace of $V$, and the image is a subspace of $Y$.
:::

They are subspaces because $T$ respects sums and multiples: from $T(v) = 0$ and $T(w) = 0$ follows $T(v + w) = 0$, and $T(v) + T(w)$ is again a value, that of $v + w$.

:::aloud
$\ker T$ | the kernel of T
$v_0 + k$ | v nought plus k
:::

:::atom lin.spaces.solutions | One solution gives all
Let $T(v_0) = b$. Then the solutions of $T(v) = b$ are exactly the vectors $v_0 + k$ with $k$ in $\ker T$.
:::

If $v$ is a solution, then $k = v - v_0$ is in the kernel, as we saw. Conversely $T(v_0 + k) = b + 0 = b$. That is the whole proof. For the fish, $v_0$ is the list $100, 100, \dots$, and the kernel consists of the lists $c, 2c, 4c, \dots$, which double.

So an equation has two separate problems in it. *Is there a solution?* That is a question about $b$, namely whether $b$ lies in the image. *If there is one, how many are there?* That is a question about the kernel, and then $b$ has no say in it. For each $b$ [the solutions are a shifted copy of the kernel][^parallel], or there are none.

[^parallel]: ![parallel]
  A linear map from the plane to a line, not the zero map. The kernel is a line through $0$. For every other right side the solutions fill a parallel to it. Each dot is one solution.

::drills all

## You have met this before

*In systems of equations.* A [system of linear equations](/read/dev.lin.systems.how-many-solutions) can be written $Ax = b$, where $A$ is the table of the coefficients, and $x \mapsto Ax$ is linear. "One solution plus all solutions with zeros on the right" is our statement for this map.

*In calculus.* To take the derivative is linear. Whoever has found one function on the line with $f' = g$ writes "$+\,C$" behind it. The constants $C$ are the kernel: they are the functions with the derivative $0$. So the famous constant plays the part that $c \cdot 2^n$ plays for the fish.

:::pause no
Let $g(x) = 1/x$, for all real $x$ except $0$. One function with this derivative is $\ln|x|$. Is every other one of the form $\ln|x| + C$, with a number $C$?
+++
The kernel consists of the functions with derivative $0$ on this set. Such a function is constant to the left of $0$ and constant to the right of $0$. But [the two constants may be different][^pieces]. So the solutions are $\ln|x| + C_1$ for $x < 0$ and $\ln|x| + C_2$ for $x > 0$. To know the kernel one has to know the space on which the map lives.
:::

[^pieces]: ![pieces]
  Two functions with the derivative $1/x$. They do not differ by one constant.

*With remainders.* Where did the proof use multiples? Nowhere. It adds and subtracts, and [a map that respects sums respects differences][^differences]. So it holds wherever one can add and subtract by the usual rules, and that is what a commutative group is. Take the hours of a clock, $0$ to $11$, where $0$ comes again after $11$, and the map $x \mapsto 4x$. One solution of $4x = 8$ is $2$. The hours with $4x = 0$ are $0, 3, 6, 9$. So [the solutions are $2, 5, 8, 11$][^clock]. Whoever knows [cosets](/read/dev.grp.cosets.lagrange.equal-cosets) sees one here.

[^differences]: From $T(v - w) + T(w) = T(v)$ follows $T(v - w) = T(v) - T(w)$.

[^clock]: ![clock]
  Light: the hours with $4x = 0$. Dark: those with $4x = 8$. Hollow: neither. Turn by two hours, and the first become the second.

::live lin-spaces/clock

Each time it is one statement, with one proof.

::worlds statement

::worlds proof

::drills elsewhere

## Every solution can be the first

The list $100, 100, \dots$ helped us because it was easy to find. It has no other privilege. If you start from $101, 102, 104, \dots$, you find the same solutions, for the kernel is the same.

::live lin-spaces/pond show=first

If $b \neq 0$, the solutions do not form a subspace. They do not contain $0$. But adding is still useful, across equations: from $T(v) = b$ and $T(v') = b'$ follows $T(v + v') = b + b'$. If a right side is a sum, one may look for a solution for each part, and add what one has found.

How do the solutions lie among themselves? From any one to any other there is exactly one step $k$ in the kernel. It is the same with [points and shifts](/read/dev.grp.actions.torsor.points-without-origin), or with days and numbers of days: from any day to any other there is exactly one number of days, which may be negative. A set that is not empty, and that a group moves in this way, is called a [torsor](/atom/grp.actions.torsor). One can subtract its elements, and the difference is a step. The solutions of a linear equation, if there are any, are a torsor for the kernel: a copy of the kernel in which no element is marked as zero.

::drills parts-of-b

## When is there never more than one?

The number of solutions is a question about the kernel, the same for every $b$ that has solutions at all. So it is enough to look at one right side, and the simplest is $0$.

:::atom lin.spaces.kernel-image | One look at zero
A linear map $T$ sends different vectors to different vectors (it is *injective*) if and only if $\ker T = \{0\}$.
:::

To check that a map is injective one would have to compare any two vectors. For a linear map one compares every vector with $0$, and is done.

::drills injective

## Maps can be added too

Let us look once more at the map of the fish. It is made of two simpler ones. Let $L$ be the *shift*, which leaves out the first term: $L(a)$ has $a_{n+1}$ at the place $n$. Let $1$ be the map that changes nothing. Then $T = L - 2 \cdot 1$. We have added and scaled *maps*.

:::atom lin.spaces.maps | Linear maps make linear maps
Let $V$, $Y$ and $Z$ be vector spaces over a field $K$.

- Sums and multiples of linear maps $V \to Y$ are linear. So these maps form a vector space themselves.
- If $T : V \to Y$ and $S : Y \to Z$ are linear, then so is $S \circ T$, first $T$ and then $S$.
- If a linear map is bijective, then the map backwards is linear.
:::

:::aloud
$S \circ T$ | S after T
:::

The first two are checked in one line each, for example $S(T(v + v')) = S(T(v) + T(v')) = S(T(v)) + S(T(v'))$. *Bijective* means that every $y$ in $Y$ is the value of exactly one $v$. For the last statement let $T(v) = y$ and $T(v') = y'$. Then $T(v + v') = y + y'$, and this says that the way back sends $y + y'$ to $v + v'$. Multiples go in the same way.

For linear maps from $V$ to itself one can calculate almost as with numbers, with $\circ$ in the place of the product. Let us see what this is good for. Which lists obey

$$a_{n+2} = 5a_{n+1} - 6a_n \, ?$$

They are the kernel of $L \circ L - 5L + 6 \cdot 1$. One may multiply out as with numbers, since composing linear maps respects sums and multiples on both sides, and $L$ and $1$ can be exchanged. So this is $(L - 2 \cdot 1) \circ (L - 3 \cdot 1)$, and also $(L - 3 \cdot 1) \circ (L - 2 \cdot 1)$. What the first map, on the right, sends to $0$, the second leaves at $0$. So the kernel contains the lists with $L(a) = 3a$, which are $c \cdot 3^n$, and those with $L(a) = 2a$, which are $c \cdot 2^n$. It is a subspace, and so it contains all sums $p \cdot 2^n + q \cdot 3^n$. Are these all? The first two terms of a list with this rule decide all the others. And whatever they are, $p + q = a_0$ and $2p + 3q = a_1$ can be solved, by $q = a_1 - 2a_0$. So these are all.

::drills shifts

## Is it enough to respect sums?

The theorem used sums only. Then why do we ask of a linear map that it also respects multiples? Is that not a consequence? Respecting sums gives $T(2v) = T(v + v) = 2T(v)$, and $T(3v) = 3T(v)$, and so on.

:::atom lin.spaces.additive-over-prime-fields | Over the rational numbers it is enough
Let $V$ and $Y$ be vector spaces over the rational numbers, or over the field with $p$ elements for a prime number $p$. Every map $T : V \to Y$ with $T(v + w) = T(v) + T(w)$ for all $v$ and $w$ is linear.
:::

Over the field with $p$ elements every scalar is a sum of ones, and nothing remains to be shown. Over the rational numbers let $r = \frac mn$ with $n > 0$. Since $T$ respects differences too, $T(mv) = m\,T(v)$ holds for every whole number $m$, also for $0$ and the negative ones. Then $n\,T(rv) = T(nrv) = T(mv) = m\,T(v)$. Divide by $n$, and $T(rv) = rT(v)$.

:::pause
Over the complex numbers it is not enough. Find a map $\mathbb{C} \to \mathbb{C}$ that respects sums and is not linear, and a scalar that gives it away.
+++
For example the conjugate, $T(x + iy) = x - iy$, and the scalar $i$: $T(i \cdot 1) = -i$, but $i\,T(1) = i$. The number $i$ cannot be reached from $1$ by adding, subtracting and dividing, and so sums say nothing about it.
:::

:::write whole-proof proof | Prove it without looking back
Let $T : V \to Y$ be a linear map and $T(v_0) = b$. Prove that the solutions of $T(v) = b$ are exactly the vectors $v_0 + k$ with $T(k) = 0$. Then show that $T$ is injective if and only if only $0$ is sent to $0$.
+++ hint
Subtract two solutions.
+++
If $T(v) = b$, let $k = v - v_0$. Then $T(k) = T(v) - T(v_0) = b - b = 0$, and $v = v_0 + k$. Conversely, if $T(k) = 0$, then $T(v_0 + k) = b + 0 = b$.

Let $T$ be injective and $T(k) = 0$. Since $T(0) = 0$ too, $k = 0$. Conversely let only $0$ be sent to $0$, and let $T(v) = T(w)$. Then $T(v - w) = 0$, so $v - w = 0$ and $v = w$.
:::

:::recall guess
This was your guess about the fish:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look for one solution, as simple as you can get it. A constant is a good first try. Then solve the equation with $0$ on the right.
- Whether there is a solution depends on the right side. How many there are, if there are any, does not.
- To compare two solutions of one equation, subtract them. The right side disappears.
- A proof that only adds and subtracts holds for commutative groups too. It pays to look at what a proof has used.
- Know the space. The same rule can have a larger kernel on another space.
:::

## Problems

:::write fibonacci-sums proof | The sum of the first Fibonacci numbers
Let $F_0 = 0$, $F_1 = 1$ and $F_{n+2} = F_{n+1} + F_n$. Let $S_n = F_0 + F_1 + \dots + F_n$. Show that $S_{n+2} = S_{n+1} + S_n + 1$. Find a constant list that obeys this rule, and use it to find a formula for $S_n$.
+++ hint
In $S_{n+2}$ replace each term, from $F_2$ on, by the sum of the two before it.
+++ hint
What does $S_n$ minus the constant list obey, and how does it begin?
+++
We have $S_{n+2} = F_0 + F_1 + (F_1 + F_0) + (F_2 + F_1) + \dots + (F_{n+1} + F_n)$. The first terms in the brackets add up to $S_{n+1} - F_0 = S_{n+1}$, and the second ones to $S_n$. Since $F_0 + F_1 = 1$, the rule follows.

A constant $c$ obeys it if $c = 2c + 1$, so $c = -1$. The differences $S_n - (-1) = S_n + 1$ then obey the rule without the $+\,1$, which is the rule of the Fibonacci numbers. They begin with $S_0 + 1 = 1 = F_2$ and $S_1 + 1 = 2 = F_3$. So $S_n + 1 = F_{n+2}$ for all $n$, and $S_n = F_{n+2} - 1$.
:::

:::write whole-numbers proof | Only whole numbers
Find all pairs of whole numbers $x$ and $y$, which may be negative, with $6x + 10y = 2$. Then say for which whole numbers $b$ the equation $6x + 10y = b$ has such solutions at all.
+++ hint
The map $(x, y) \mapsto 6x + 10y$ respects sums. Look for one solution, and for the kernel. In the kernel $3x = -5y$.
+++
One solution is $x = 2$, $y = -1$. In the kernel $6x + 10y = 0$, so $3x = -5y$. Then $5$ divides $3x$, and so it divides $x$. With $x = 5k$ we get $y = -3k$. So the solutions are $(2 + 5k,\ -1 - 3k)$ for all whole numbers $k$. (Whoever takes $(10, -6)$ for the step finds only half of them.)

For every $x$ and $y$ the number $6x + 10y$ is even. Conversely, if $b = 2c$, multiply the solution for $2$ by $c$: $x = 2c$, $y = -c$. So exactly the even numbers $b$ have solutions. This is a statement about the image, and the first part was one about the kernel.
:::
