---
id: dev.ring.noether.pieces.plane-and-line
title: Into how many pieces can the solutions of equations fall?
status: draft
commission: the reading "why-finitely-many-pieces" of the inquiry "noetherian" in docs/proposals/levels/designs/noetherian.yaml
mathematics: dev.ring.noether.pieces.plane-and-line/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

The equations $xy = 0$ and $xz = 0$ in space have two kinds of solutions. Either $x = 0$, and this is a plane. Or $y = z = 0$, and this is a line. So the solutions fall into [two pieces][^two], which meet in one point.

[^two]: ![two]
  The plane $x = 0$ and the line $y = z = 0$. Together they are the zeros of $xy$ and $xz$.

The equation $\sin t = 0$ has infinitely many solutions, and each is a point that lies apart from all others. No polynomial equations in one unknown have exactly these solutions, for a polynomial other than $0$ has only finitely many zeros. But in space polynomial equations can have infinitely many solutions. Can one need infinitely many pieces for them?

What is a piece? Let us say: a set of solutions of polynomial equations, not empty, that is not made up of two smaller sets of this kind. [The plane is one piece][^plane], if there are infinitely many numbers. The plane and the line together are not. Sets of solutions are called *closed* in the *Zariski topology*, and a piece is an *irreducible* closed set. If we count the pieces of a set, we mean the largest ones, those that lie in no other piece. They are its *irreducible components*.

[^plane]: On the plane $x = 0$ the coordinates $y, z$ are free. A polynomial in $y, z$ that is $0$ at all points is $0$ if there are infinitely many numbers: for each fixed $z$ it has infinitely many roots $y$, so all its coefficients are $0$ for each $z$, and these have infinitely many roots too. If the plane were made up of two smaller sets, there would be polynomials $a$ and $b$, not $0$ everywhere on the plane, with $ab = 0$ on it. But the product of two polynomials in $y, z$ other than $0$ is not $0$. The same holds for a line, for the whole space, and in general for all points at which some of the coordinates are $0$.

:::write guess line
What do you expect? Is there always a finite number of pieces, or can one build an example with infinitely many?
:::

## Cut

Let $K$ be a field, and let $I$ be the ideal in $K[x, y, z]$ that the equations generate. If a product $ab$ lies in $I$, then at each solution $a$ or $b$ is $0$. So the solutions of $I$ are those of $I + (a)$ and those of $I + (b)$ together. If neither $a$ nor $b$ lies in $I$, both ideals are larger than $I$. *We have made one problem into two simpler ones.* And then we cut again.

For $I = (xy, xz)$ one can begin with the product $xy$. This gives $(x)$ and $(y, xz)$. The first cannot be cut any more. In the second lies $xz$, and [cutting there][^tree] gives $(y, x)$ and $(y, z)$.

[^tree]: ![tree]
  Two cuts and three leaves. The leaf $(x, y)$ is not needed. Its line lies in the plane.

Write some products yourself, and see how they fall apart. For the count of pieces let $K$ be infinite. Over a finite field each single point is a piece.

::live ring-noether/cuts

When does it end? An ideal $P$ other than the whole ring cannot be cut if a product lies in $P$ only when one of the factors does. These are the *prime* ideals.

:::pause
Along each branch of the cutting the ideals become larger. So each branch ends, since in $K[x, y, z]$ [no climb goes on for ever](/read/dev.ring.noether.hilbert.the-lowest-first). Does this already show that the whole cutting ends?
+++
Not yet. A tree can be infinite although each branch ends. Take a point with infinitely many branches, one of length $1$, one of length $2$, one of length $3$ and so on. Here each cut makes only *two* parts. Then a tree in which every branch ends is indeed finite. This needs a proof of its own, and it is one of the problems below.
:::

## Do not cut at all

There is a shorter way. We do not follow the tree. We look at the ideals for which it goes wrong.

Let $R$ be any commutative *Noetherian* ring, so that no climb of ideals goes on for ever. Then [every nonempty family of ideals has a member that lies in no other](/read/dev.ring.noether.finish.what-is-missing). What do we want to show for an ideal $I$? That there is a finite list of prime ideals $P_1, \dots, P_n$ that contain $I$ and whose product lies in $I$. The same ideal may stand in the list more than once, and the list may be empty. If $R$ is a polynomial ring over a field, then at a solution of $I$ all elements of some $P_i$ must be $0$. For otherwise each $P_i$ has an element that is not $0$ there, and neither is the product of these elements, although it lies in $I$.

Suppose that this fails for some ideals. Let $I$ be one that is as large as possible.

:::pause
Finish the proof. Is $I$ prime? Is it the whole ring?
+++
A prime ideal is good: take $P_1 = I$. The whole ring is good too, with no prime ideals at all, since the empty product is the whole ring. So $I$ is neither. Hence there are $a$ and $b$ outside $I$ with $ab$ in $I$.

The ideals $I + (a)$ and $I + (b)$ are larger than $I$, so both are good. Take the prime ideals for the one and for the other. All contain $I$. The product of all of them lies in

$$(I + (a))(I + (b)) \subseteq I + (ab) = I .$$

So $I$ is good as well, a contradiction.
:::

*One cut is enough*, if one makes it at the right place.

:::atom ring.climb.primes-below | Finitely many prime ideals at the bottom
Let $R$ be a commutative Noetherian ring and $I$ an ideal.

(a) There are prime ideals $P_1, \dots, P_n$, not necessarily different, that contain $I$ and whose product lies in $I$.

(b) Every prime ideal that contains $I$ contains one of the $P_i$. So only finitely many prime ideals are minimal among those that contain $I$.

(c) An element has a power in $I$ if and only if it lies in all $P_i$.

(d) If $R$ is a polynomial ring in finitely many variables over a field, then the zeros of $I$ are the zeros of $P_1$, of $P_2$, …, and of $P_n$ together.
:::

Part (a) is what we have shown. For (d) we have just seen that each zero of $I$ is a zero of some $P_i$. And each zero of $P_i$ is one of $I$, since $I$ lies in $P_i$. The others follow too.

:::pause
Show (b) and (c) from (a).
+++
For (b) let $Q$ be a prime ideal that contains $I$. If each $P_i$ had an element $a_i$ outside $Q$, the product of the $a_i$ would lie in $P_1 \cdots P_n$, hence in $I$ and in $Q$. But $Q$ is prime. So some $P_i$ lies in $Q$. If $Q$ is minimal, it is equal to this $P_i$.

For (c) let $a$ lie in all $P_i$. Then $a^n$ lies in $P_1 \cdots P_n$ and so in $I$. (If the list is empty, $I = R$, and $a$ itself lies in $I$.) Conversely, if a power of $a$ lies in $I$, it lies in each $P_i$, and then so does $a$.
:::

For every commutative ring one knows that [the elements with a power in $I$ are those that lie in all prime ideals over $I$](/read/dev.ring.spec.radical.zero-everywhere). (There this is shown for $I = 0$. Apply it to $R/I$.) There one needs Zorn's lemma to find enough prime ideals. Here finitely many are enough, and the climb alone gives them.

::drills find

## What is a piece, really?

It would be nice if the zeros of each prime ideal were one piece. Over the real numbers this is not true.

:::pause
The polynomial $x^2(x - 1)^2 + y^2$ [generates a prime ideal][^prime] in $\mathbb{R}[x, y]$. What are its real zeros?
+++
A sum of two squares is $0$ only if both are. So $y = 0$, and $x = 0$ or $x = 1$. There are just two points, $(0, 0)$ and $(1, 0)$. Each of them is a piece of its own.
:::

[^prime]: As a polynomial in $y$ it has the leading coefficient $1$. So the leading coefficients of two factors have the product $1$. A factor without $y$ is then a constant, and we may take the leading coefficients of two factors of degree one to be $1$. A product of two polynomials of degree one in $y$ would have to be $(y + g)(y - g)$ with $g^2 = -x^2(x - 1)^2$, and there is no such real $g$. So the polynomial is irreducible. As factorisation in $\mathbb{R}[x, y]$ is unique, it generates a prime ideal.

The ideal does not know all that vanishes on these two points. For example $y$ vanishes there, and does not lie in the ideal. So begin with a set $V$ of solutions, and take for $I$ *all* polynomials that are $0$ on $V$. Now it works: let $P_1, \dots, P_n$ be the minimal prime ideals over this $I$. Then the zeros of each $P_i$ are one piece, together they are $V$, and they are the largest pieces of $V$. The proof is short, and it is one of the problems below.

The pieces do not say everything about an ideal. $(x)$ and $(x^2)$ have the same zeros. [One can also cut in such a way that nothing is lost](/read/dev.ring.noether.primary.thick-point).

So the opening is answered. *The solutions of polynomial equations in finitely many unknowns fall into finitely many pieces.* It does not matter how many equations there are.

## And the sine?

Functions like $\sin z$ are power series without end. Take [all functions that have a complex derivative everywhere][^entire]. They form a ring, and those that are $0$ at one point $k\pi$ form a prime ideal $P_k$. The sine lies in every $P_k$. One can show that [each $P_k$ is minimal over the ideal that the sine generates](/atom/ring.climb.eg-sine).

[^entire]: Polynomials, $\sin z$, $\cos z$ and $e^z$ are such functions. Their sums and products are too.

:::pause
What follows for this ring?
+++
It has an ideal over which infinitely many prime ideals are minimal. In a Noetherian ring there are only finitely many. So this ring is not Noetherian. One can even name a climb: the functions that are $0$ at $k\pi$ for all $k \ge n$ form an ideal $I_n$, and these grow with $n$.
:::

*Where infinitely many prime ideals are minimal over one ideal, some climb never ends.* The converse is false. Take the polynomials in infinitely many variables over a field, and let every product of two variables be $0$, squares included. Then there is [only one prime ideal][^one-prime], but $(x_1) \subset (x_1, x_2) \subset \cdots$ climbs for ever.

[^one-prime]: As $x_i^2 = 0$, every prime ideal contains all $x_i$. The ideal that they generate has the field as quotient, so it is maximal, and it is the only prime ideal. In a combination of $x_1, \dots, x_n$ only the constant terms of the coefficients count. So $(x_1, \dots, x_n)$ consists of the sums $c_1x_1 + \cdots + c_nx_n$ with $c_i$ in the field, and $x_{n+1}$ is not among them.

::drills count

:::write whole-proof proof | One cut is enough, with nothing in front of you
Let $R$ be a commutative Noetherian ring. Prove that for every ideal $I$ of $R$ there is a finite list of prime ideals that contain $I$ and whose product lies in $I$. (The same ideal may stand in the list more than once. The list may be empty, and the empty product is $R$.)
+++ hint
Take an ideal for which it fails, as large as possible.
+++
Suppose that there are ideals for which it fails. As $R$ is Noetherian, one of them, $I$, lies in no other one. $I$ is not $R$, since for $R$ the empty product does. $I$ is not prime, since otherwise $I$ itself would do. So there are $a, b$ in $R$, both not in $I$, with $ab$ in $I$.

The ideals $I + (a)$ and $I + (b)$ are larger than $I$. So for both the statement holds. Let $P_1, \dots, P_m$ contain $I + (a)$ with $P_1 \cdots P_m \subseteq I + (a)$, and let $Q_1, \dots, Q_n$ contain $I + (b)$ with $Q_1 \cdots Q_n \subseteq I + (b)$. All of them contain $I$. And

$$P_1 \cdots P_mQ_1 \cdots Q_n \subseteq (I + (a))(I + (b)) .$$

A product $(i + ra)(j + sb)$ with $i, j$ in $I$ is $ij + isb + raj + rsab$, and all four terms lie in $I$. So the statement holds for $I$, a contradiction.
:::

:::recall guess
This was your guess about the number of pieces:
:::

For polynomial equations in finitely many unknowns it is always finite. The sine has infinitely many zeros, and in the ring of all functions with a complex derivative everywhere each of them gives a minimal prime ideal over the ideal of $\sin z$. So this ring must have a climb that never ends.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If $ab$ lies in $I$, the solutions of $I$ are those of $I + (a)$ and those of $I + (b)$. An ideal other than the whole ring cannot be cut into two larger ones in this way exactly if it is prime.
- Instead of following a process to its end, take an exception that is as large as possible. One step is then enough.
- Over each ideal of a Noetherian ring there are only finitely many minimal prime ideals. All of them appear in any finite product of prime ideals over $I$ that lies in $I$.
- A ring with an ideal that has infinitely many minimal prime ideals is not Noetherian.
- The zeros of a prime ideal need not be one piece. They are, if there are any and the ideal contains everything that vanishes there.
:::

## Problems

::problem x.ring.climb.pieces

:::write true-pieces proof | Pieces in the strict sense
Let $V$ be the set of common zeros in $K^m$ of some polynomials in $R = K[x_1, \dots, x_m]$, and let $I$ consist of all polynomials that are $0$ on $V$. Let $P_1, \dots, P_n$ be the minimal prime ideals over $I$, all different, and $V_i$ the zeros of $P_i$.

(a) Let $f$ be $0$ on $V_i$. Show that $f$ lies in $P_i$.

(b) Show that $V_i$ is not empty and is not the union of two smaller sets of common zeros of polynomials.

(c) Show that every piece that lies in $V$ lies in some $V_i$, and that no $V_i$ lies in another one. So the $V_i$ are exactly the largest pieces.
+++ hint
For (a) find a $g$ that lies in all $P_j$ with $j \ne i$ and not in $P_i$. Where is $fg$ zero?
+++
By the theorem $V$ is the union of the $V_j$. This is true for the minimal prime ideals too. For take the finitely many prime ideals in the theorem, each once, and leave out those that contain another one. What is left are the minimal ones, by part (b) of the theorem, and each ideal in the list contains one of them.

(a) For $j \ne i$ the ideal $P_j$ does not lie in $P_i$, since both are minimal and they are different. Choose $g_j$ in $P_j$ outside $P_i$, and let $g$ be the product of these $g_j$, or $1$ if $n = 1$. As $P_i$ is prime, $g$ is not in $P_i$. Now $fg$ is $0$ on $V_i$, because of $f$, and on all other $V_j$, because of $g$. So it is $0$ on $V$ and lies in $I \subseteq P_i$. As $g$ does not, $f$ does.

(b) If $V_i$ were empty, $1$ would be $0$ on $V_i$, and $1$ would lie in $P_i$. Now let $V_i = A \cup B$, where $A$ and $B$ are smaller and are the zeros of some polynomials. As $A \ne V_i$, one of the polynomials for $A$ is not $0$ on all of $V_i$. Call it $a$, and choose $b$ for $B$ in the same way. Neither lies in $P_i$, because the elements of $P_i$ are $0$ on $V_i$. But $ab$ is $0$ on $V_i$, so by (a) it lies in $P_i$. This contradicts that $P_i$ is prime.

(c) Unions of two sets of common zeros are such sets again: take all products of a polynomial for the one and a polynomial for the other. Let $W$ be a piece in $V$. It is the union of the sets $W \cap V_1, \dots, W \cap V_n$. As $W$ is not the union of two smaller sets, it is equal to $W \cap V_1$ or to the union of the others. Going on like this one finds an $i$ with $W = W \cap V_i$, so $W$ lies in $V_i$. If $V_i$ lay in $V_j$ with $j \ne i$, the elements of $P_j$ would be $0$ on $V_i$ and would lie in $P_i$ by (a). But $P_j$ does not lie in $P_i$.
:::

:::write finite-tree proof | Every branch ends
A tree has a root, and from each of its points at most two branches go up. There is no way up that goes on for ever. Show that the tree has only finitely many points.
+++ hint
Call a point heavy if there are infinitely many points above it.
+++
Suppose that the tree is infinite. Call a point heavy if infinitely many points lie above it. The root is heavy. If a point is heavy, one of the at most two points directly above it is heavy too, for otherwise only finitely many points would lie above it. So from the root one can go to a heavy point directly above, and again, and so on for ever. This is a way up that does not end, a contradiction.
:::
