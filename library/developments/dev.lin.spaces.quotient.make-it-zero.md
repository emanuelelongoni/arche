---
id: dev.lin.spaces.quotient.make-it-zero
title: How can a whole subspace be made zero?
status: draft
commission: the reading "make-it-zero" of the inquiry "adding-scaling" in docs/proposals/levels (issue 1297)
checks: dev.lin.spaces.quotient.make-it-zero/checks/
mathematics: dev.lin.spaces.quotient.make-it-zero/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A cube of wire has its corners at the points whose three coordinates are $0$ or $1$. Go far away, in the direction of the diagonal from $(0, 0, 0)$ to $(1, 1, 1)$, and look back at it. How many corners do you see?

A cube has eight corners. You see seven: [six in a hexagon, and one in the middle][^cube]. In the middle $(0, 0, 0)$ and $(1, 1, 1)$ stand one behind the other.

[^cube]: ![cube]
  The cube, seen along its diagonal. A corner is named by its three coordinates. Two corners have the same place in the middle.

What has become of space? Every line in the direction of sight has shrunk to one point. The whole line through $(0, 0, 0)$ and $(1, 1, 1)$ is now the point in the middle, and we call it zero.

::live lin-spaces/sight

:::write guess line
Somebody shows you two points of the picture, but not from which points of space they come. Can you still add them? Guess in one line.
:::

## Count as one what looks the same

In space, let $W$ be the line of all multiples of $(1, 1, 1)$. Two points look the same exactly when their difference lies in $W$. All points that look like $v$ are the points $v + w$ with $w$ in $W$.

Now add. Take one point of space for each of the two points in the picture, say $v$ and $v'$. Somebody else takes $v + w$ and $v' + w'$ instead. Their sum is

$$(v + w) + (v' + w') = (v + v') + (w + w') ,$$

and it looks like $v + v'$, because $w + w'$ is in $W$ again. So both of you see the same sum. It does not matter how deep the points lie.

This works for every subspace. If two sets $v + W$ and $v' + W$ have a vector $v + w = v' + w'$ in common, then $v - v' = w' - w$ is in $W$, and then they are the same set.

:::atom lin.spaces.quotient | The quotient of a vector space by a subspace
Let $W$ be a subspace of a vector space $V$. The *coset* of $v$ is the set $v + W$ of all $v + w$ with $w$ in $W$. Two cosets $v + W$ and $v' + W$ are equal if $v - v'$ lies in $W$, and otherwise they have no vector in common. The *quotient* $V/W$ is the set of all cosets, with

$$\begin{aligned} (v + W) + (v' + W) &= (v + v') + W, \\ r(v + W) &= rv + W . \end{aligned}$$

Its zero is the coset $0 + W = W$.
:::

:::aloud
$v + W$ | v plus W, or: the coset of v
$V/W$ | V modulo W, or: V mod W
:::

:::atom lin.spaces.quotient-operations | Cosets can be added and scaled
The sum of two cosets, and the multiples of a coset, do not depend on the vectors that were chosen in them. With them $V/W$ is a vector space. The *projection* $\pi : V \to V/W$, $\pi(v) = v + W$, is linear and surjective, and its kernel is $W$.
:::

We have checked the sums. For the multiples, $r(v + w) = rv + rw$, and $rw$ is in $W$. The rules of a vector space hold for cosets because they hold for the vectors in them. And $\pi(v)$ is the zero $W$ exactly when $v$ is in $W$.

So a subspace is made zero by [looking less closely][^level]. No vector is thrown away. But vectors that differ by a vector of $W$ are counted as one, and then the vectors of $W$ all count as $0$.

[^level]: You do the same with the hours of a clock, where $12$ is made zero. If you know groups: this is their [quotient](/read/dev.grp.cosets.quotient-group.cosets-form-a-group). In a group the subgroup has to be normal. Here the addition is commutative, and that holds by itself.

:::pause
On the line of real numbers, count two numbers as one if their difference is a whole number. The results can be added: this is a clock with one hour. Can they also be scaled, for example halved?
+++
No. The numbers $0$ and $1$ count as one. But their halves $0$ and $\tfrac12$ do not. The whole numbers can be added and subtracted, and still they are not a subspace, for they cannot be halved. In general let a set closed under sums and negatives, with $0$ in it, be made zero. If the classes can be scaled, then each $a$ in the set counts as $0$, so $ra$ has to count as $0$ too. So the set is a subspace.
:::

::drills same-or-not

## What can one still measure?

Three hikers note the heights $x$, $y$ and $z$ of three summits. But nobody knows from which level their instrument counted. If the level is changed, the same number is added to all three. So what they know is not the vector $(x, y, z)$. It is its coset, for our line $W$ of the multiples of $(1, 1, 1)$.

What may they say? That the first summit is higher than the second by $x - y$: this number does not depend on the level. The sum $x + y + z$ does depend on it, and they cannot know it.

A linear map makes sense on the quotient exactly when it does not notice $W$, that is, when it is zero on $W$.

:::atom lin.spaces.quotient-maps | The linear maps out of a quotient space
Let $T : V \to Y$ be a linear map with $T(w) = 0$ for all $w$ in $W$. Then [there is exactly one linear map $\bar T : V/W \to Y$ with $\bar T \circ \pi = T$][^factor]. It is given by $\bar T(v + W) = T(v)$. It has the same image as $T$, and its kernel consists of the cosets $v + W$ with $v$ in $\ker T$.
:::

:::aloud
$\bar T$ | T bar
$\bar T \circ \pi$ | T bar after pi
:::

[^factor]: ![factor]
  Both ways from $V$ to $Y$ give the same result.

Is $\bar T$ well defined? If $v$ and $v + w$ are taken in the same coset, then $T(v + w) = T(v) + 0$. It is linear since $T$ is. And there can be no other, for the condition $\bar T(\pi(v)) = T(v)$ says what every value has to be. The values of $\bar T$ are the values of $T$, and $\bar T(v + W)$ is $0$ exactly when $T(v)$ is.

Read the statement from the right to the left too. If $S$ is any linear map on $V/W$, then $S \circ \pi$ is a linear map on $V$ that is zero on $W$. So whoever knows the linear maps on $V$ knows the linear maps on $V/W$: they are the ones that are zero on $W$. Nobody has to handle cosets for this.

::drills maps-out

*For the hikers.* A linear expression $ax + by + cz$ changes by $(a + b + c)\,t$ if the level moves by $t$. So it makes sense for them exactly when $a + b + c = 0$.

::live lin-spaces/sight show=measure

## Making the kernel zero

Now take for $W$ the whole kernel of $T$. What does $\bar T$ send to zero? The cosets of the vectors in $\ker T$, and there is only one such coset, zero itself. A linear map that sends only zero to zero is [injective](/read/dev.lin.spaces.solutions.one-and-all).

:::atom lin.spaces.isomorphism | The image is a copy of the space with its kernel made zero
Let $T : V \to Y$ be linear. Then $v + \ker T \mapsto T(v)$ is an *isomorphism*, that is, a bijective linear map, from $V/\ker T$ to the image of $T$.
:::

If there is an isomorphism between two spaces, we call one a *copy* of the other, and write $V \cong Y$.

:::aloud
$V \cong Y$ | V is isomorphic to Y
:::

You have seen these cosets. They are the sets of solutions: $v_0 + \ker T$ is the set of all solutions of $T(v) = b$, if $v_0$ is one of them. So the statement says that the right sides $b$ that have solutions, and their sets of solutions, are [two names for the same thing][^fibres]. They can even be added in the same way.

[^fibres]: ![fibres]
  Above, the plane, cut into the sets of solutions. Below, the right sides. Each line above is sent to one point below. Seven of them are drawn.

This is the most useful way to find out what a quotient is. *Do not look at the cosets. Look for a map whose kernel is $W$, and see what it reaches.*

*For the hikers.* The map $(x, y, z) \mapsto (y - x,\ z - y)$ sends exactly the multiples of $(1, 1, 1)$ to $0$, and it reaches every pair $(p, q)$, from $(0,\ p,\ p + q)$. So $V/W$ is a copy of the plane, as it should be for a picture. And two differences are all that one can know about three heights if the level is unknown.

*In calculus.* Let $V$ be the space of the differentiable functions on the line, and let $T$ take the derivative. The kernel consists of the constants. If $g$ is a derivative, what is $\int g(x)\,dx$, the integral without limits? It is not one function, because the "$+\,C$" is left open. It is a coset: an element of $V$ up to constants. So the integral sign is a map after all, defined on the functions that are derivatives. There it is the inverse of $\bar T$, and that is why it is linear.

*With limits.* Take the real sequences that converge. The limit is a linear map from their space to the numbers. It reaches every number, and its kernel consists of the sequences with limit $0$. So a real number is the same as a convergent sequence, where sequences count as one if their difference tends to $0$. One can even *build* the real numbers in this way. One begins with the sequences of rational numbers in which, however small a distance is given, all terms from some place on are closer to each other than that.

::drills image

## Which sets are sets of solutions?

A set of solutions is empty or a shifted subspace. Is every shifted subspace the set of solutions of a linear equation? One would have to find an equation for it. The quotient hands us one.

:::atom lin.spaces.cosets-are-solutions | Which sets are solution sets of linear equations
A nonempty subset $S$ of $V$ is the set of all solutions of $T(v) = b$, for some linear map $T$ from $V$ to some vector space and some $b$ in it, exactly when $S = v_0 + W$ for a subspace $W$ and a vector $v_0$. Then $W$ is the set of all differences of two vectors of $S$. And $v_0$ can be any vector of $S$.
:::

For the direction that is new take $T = \pi$ and $b = \pi(v_0)$. The equation $\pi(v) = \pi(v_0)$ says that $v$ and $v_0$ are in the same coset, so its solutions are the vectors of $v_0 + W$. The difference of two of them is in $W$, and each $w$ in $W$ is such a difference, $(v_0 + w) - v_0$.

::drills equations

## Why not choose one vector from each coset?

Cosets are large, and vectors are handy. In the picture of the cube, one could let each line of sight be represented by the point where it meets the ground, $z = 0$. Each line of sight meets the ground in exactly one point, and sums and multiples of points on the ground are on the ground. So the ground is a copy of the quotient that lies inside space.

This works for every *complement* $C$ of $W$, which is a subspace with $V = W \oplus C$. Every coset meets $C$ in exactly one point: write $v = w + c$, and $c$ is this point. So $c \mapsto c + W$ is a bijective linear map, and $C$ is a copy of $V/W$. Why do we take the trouble of making a quotient, if we can point at a subspace?

Because one would have to choose. The plane $x + y + z = 0$ is a complement as well, and so is every plane through $0$ that does not contain the diagonal. Might one of them be better than all the others? Let us say what we should want from the best one: a transformation of $V$ that keeps $W$ should keep it too.

:::atom lin.spaces.false-kept-complement | Is there a natural complement?
Let $W$ be a subspace of a vector space $V$. Then $W$ has a complement $C$ in $V$ such that $f(C) = C$ for every linear bijection $f : V \to V$ with $f(W) = W$.
:::

:::pause
This is false. Let $V$ be the plane and $W$ the line $y = 0$. Find a linear bijection of the plane that leaves every point of $W$ where it is and moves every other line through $0$.
+++
Push the plane sideways, the further the higher a point lies: [$f(x, y) = (x + y,\ y)$][^shear]. A line $C \neq W$ through $0$ contains exactly one point $(a, 1)$ of height $1$. It goes to $(a + 1, 1)$, which is another point of height $1$, and so it is not in $C$. The way back is $(x, y) \mapsto (x - y,\ y)$. Now every complement of $W$ is such a line $C$, so none of them is kept.
:::

[^shear]: ![shear]
  The arrows show the push. The line $W$ stays where it is, every other level slides along itself, and $C$ goes to another line.

But look at what the same push does to the cosets of $W$. They are the levels $y = c$, and each of them goes to itself. On the quotient this $f$ is the identity. The quotient is there without a choice, and every linear map that keeps $W$ acts on it. A complement is a copy of it that somebody has chosen.

Is there always a complement to choose? For a line in space we have seen one. For every subspace of every vector space the answer is yes, but the proof needs [bases](/inquiry/basis).

::drills choices

:::write whole-proof proof | A map that forgets, and what it leaves
Let $W$ be a subspace of $V$, and let $T : V \to Y$ be a linear map that is zero on $W$. Prove that $\bar T(v + W) = T(v)$ is a well-defined linear map on $V/W$. Then prove: if $W$ is the whole kernel of $T$, then $\bar T$ is injective.
+++ hint
Two vectors in the same coset differ by a vector of $W$.
+++ hint
For the second part it is enough to see which cosets go to $0$.
+++
Let $v + W = v' + W$. Then $v - v'$ is in $W$, so $T(v) - T(v') = T(v - v') = 0$. So the value depends on the coset only.

It is linear: $\bar T((v + W) + (v' + W)) = \bar T((v + v') + W) = T(v + v') = T(v) + T(v') = \bar T(v + W) + \bar T(v' + W)$. In the same way $\bar T(r(v + W)) = T(rv) = r\,T(v) = r\,\bar T(v + W)$.

Now let $W = \ker T$, and let $\bar T(v + W) = 0$. Then $T(v) = 0$, so $v$ is in $W$, and $v + W = W$ is the zero of $V/W$. A linear map that sends only zero to zero is injective.
:::

:::recall guess
This was your guess about adding points of the picture:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To make a subspace zero, count vectors as one if they differ by a vector of it. The classes can still be added and scaled.
- To define a linear map on $V/W$, define one on $V$, and check that it is zero on $W$.
- To find out what $V/W$ is, look for a linear map with kernel $W$. Its image is a copy of $V/W$.
- An answer that is open "up to something" is often one element of a quotient.
- A complement is a copy of the quotient too. But in general there are several, and one has to be chosen.
:::

## Problems

::problem x.lin.spaces.quotient-twice

:::write a-root-from-nothing proof | A root from nothing
No real number has the square $-1$. Let $P$ be the space of all polynomials with real coefficients, and let $W$ be the set of all multiples $(x^2 + 1)\,q(x)$ of $x^2 + 1$ by polynomials $q$.

(a) Show that $W$ is a subspace, and that $P/W$ is a copy of the plane: each coset contains exactly one polynomial $a + bx$.

(b) Show that cosets can also be multiplied, by $(p + W)(q + W) = pq + W$: the result does not depend on the polynomials chosen in them.

(c) Find a coset whose square is the coset of $-1$. What have you built?
+++ hint
For (a) divide by $x^2 + 1$ with remainder.
+++ hint
For (b) replace $p$ by $p + w$ and $q$ by $q + w'$, and multiply out.
+++
(a) Sums and real multiples of multiples of $x^2 + 1$ are multiples of $x^2 + 1$, and so is $0$. Divide a polynomial $p$ by $x^2 + 1$: $p = (x^2 + 1)\,q + (a + bx)$. So $p$ and $a + bx$ are in the same coset. If $a + bx$ and $a' + b'x$ are in the same coset, then their difference is a multiple of $x^2 + 1$ of degree at most $1$, and that is only $0$. So $(a, b) \mapsto (a + bx) + W$ is a bijective linear map from the plane to $P/W$.

(b) We have $(p + w)(q + w') = pq + (pw' + wq + ww')$. Each term in the bracket is a multiple of $x^2 + 1$, since $w$ and $w'$ are. So the product lies in the coset of $pq$. Here it was not enough that $W$ is a subspace. A multiple of a vector of $W$ by any *polynomial* has to be in $W$ again.

(c) The coset of $x$ (that of $-x$ does it too). Its square is $x^2 + W$, and $x^2 - (-1) = x^2 + 1$ is in $W$. So we have made $x^2 + 1$ zero, and the coset of $x$ has become a root of it. Now $(a + bx)(c + dx)$ lies in the coset of $(ac - bd) + (ad + bc)x$. These are the complex numbers, and the coset of $a + bx$ is $a + bi$. In the same way one can [give a root to other polynomials](/read/dev.ring.quotient.kill.adjoin-root).
:::
