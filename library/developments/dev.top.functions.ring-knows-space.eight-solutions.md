---
id: dev.top.functions.ring-knows-space.eight-solutions
title: Can every compact space be found again in its ring of functions?
status: draft
commission: the reading "can-ring-give-space-back" of the inquiry "functions-enough" in docs/proposals/levels
mathematics: dev.top.functions.ring-knows-space.eight-solutions/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

Someone hides a compact Hausdorff space $X$ and gives you only the ring $C(X)$ of its continuous real functions. You can add and multiply the elements of the ring, and you see when two are equal. But you do not see which function an element is.

You ask how many solutions the equation $f^2 = f$ has. The answer is *eight*. What does this say about $X$?

At each point the value satisfies $t^2 = t$, so it is $0$ or $1$. The points with the value $1$ form a set that is open and closed. Conversely, the function that is $1$ on such a set and $0$ elsewhere is continuous. So $X$ has [exactly eight sets that are open and closed][^pieces]. *Hence it consists of three pieces, each of them connected, open and closed.* For put two points into the same class if they lie in the same ones of the eight sets. Each class is open and closed, for it is an intersection of some of these sets and of the complements of the others. If a class were not connected, one of its parts would be open and closed in $X$, so one of the eight sets, and it would tell two points of the class apart. And each open and closed set is a union of classes. So for $k$ classes there are $2^k$ such sets, and $2^k = 8$ gives $k = 3$.

[^pieces]: ![pieces]
  A solution of $f^2 = f$ is constant on each piece. For three pieces there are $2 \cdot 2 \cdot 2$ possibilities. Here is the one with the values $1, 0, 1$.

But are they three points or three circles? Or a point, a ball and a circle?

:::write guess line | What can you find out?
Can one find the whole space again? Write down a property of $X$ that you would look for next in the ring, and how.
:::

## The points

On an interval we have found [the points among the ideals](/read/dev.ring.points.functions.a-space-from-its-ring). For a point $x$ let $M_x$ be the ideal of all functions that are $0$ at $x$. It is a maximal ideal. Conversely, let the functions of an ideal have no common zero. Then finitely many of them have none, because the space is compact, and the sum of their squares can be inverted. So the ideal is the whole ring.

This proof uses only that $X$ is compact. That different points have different ideals was clear on an interval. Here it needs that [there are enough functions](/read/dev.top.functions.normal-tests.contour-lines): a compact Hausdorff space is normal, so for $x \ne y$ there is a continuous function that is $0$ at $x$ and $1$ at $y$.

*So the points of $X$ are the maximal ideals of $C(X)$.* The ring has given back the set $X$. A set is not yet a space. For the ring of three circles and the ring of one circle the set of the maximal ideals has the same size.

## Which points does a set touch?

A topology is known if one knows for each set $A$ [which points it touches][^touch], that is, its closure. So we need a sentence about ideals that says "$x$ lies in the closure of $A$".

[^touch]: A set $A$ touches $x$ if every open set around $x$ contains a point of $A$. The points that $A$ touches form its closure, and a set is closed if it touches only its own points.

What can the ring see of a set $A$? The functions that are $0$ on all of $A$. They form the ideal $\bigcap_{a \in A} M_a$.

- *If $A$ touches $x$*, then a continuous function that is $0$ on $A$ is also $0$ at $x$.
- *If $A$ does not touch $x$*, then the closure of $A$ is a closed set and $x$ is outside. Again there are enough functions, and one of them is $0$ on $A$ and $1$ at $x$.

::live top-functions/witness

So we can say it with ideals only:
$$x \text{ lies in the closure of } A \iff \bigcap_{a \in A} M_a \subseteq M_x.$$
[*Touching has become containing.*][^join]

[^join]: ![join]
  On the left a set and a point that it touches. On the right the ideal of all functions that are $0$ on the set. It lies in the ideal of the point.

:::pause
Let $X$ be a closed interval from $0$ to $1$ and $A$ the set of all $\frac1n$. Which ideals $M_x$ contain the intersection of all $M_{1/n}$?
+++
Those for $x = \frac1n$, and also $M_0$. A continuous function that is $0$ at all $\frac1n$ is $0$ at $0$. For every other $x$ there is a function that is $0$ at all $\frac1n$ and at $0$, but not at $x$.
:::

:::atom top.functions.ring-knows-space | The ring knows the space
Let $X$ be a compact Hausdorff space.

(a) $x \mapsto M_x$ is a bijection from $X$ to the maximal ideals of $C(X)$.

(b) A point $x$ lies in the closure of $A$ if and only if $\bigcap_{a \in A} M_a \subseteq M_x$.

(c) Two compact Hausdorff spaces are homeomorphic if and only if their rings of continuous real functions are isomorphic.
:::

Part (c) now follows. A homeomorphism $h : X \to Y$ gives the isomorphism $g \mapsto g \circ h$ from $C(Y)$ to $C(X)$. Conversely, an isomorphism $C(X) \to C(Y)$ sends maximal ideals to maximal ideals, and it respects intersections and inclusions. By (a) it gives a bijection from $X$ to $Y$. By (b) this bijection and its inverse respect closures. So it is a homeomorphism.

:::note
*Nothing else was given.* We used only sums and products. We did not use the size of a function, nor that some functions are positive. In fact the ring knows this too: $f$ has only values $\ge 0$ exactly if $f$ is a square in the ring. A square has no negative values. Conversely, if $f \ge 0$ everywhere, then $x \mapsto \sqrt{f(x)}$ is continuous, since the square root is continuous on the numbers $t \ge 0$, and its square is $f$.
:::

::drills read-the-ring

## Three points or three circles?

Now ask the ring. If $X$ has only finitely many points, then the ring has only finitely many maximal ideals, and otherwise it has infinitely many. This settles "three points", but one can see more.

:::pause
How can one see in the ring whether a single point $x$ is an open set of $X$?
+++
If $\lbrace x \rbrace$ is open, then the function $e$ that is $1$ at $x$ and $0$ elsewhere is continuous. It satisfies $e^2 = e$, and [each product $e f$ is a constant multiple of $e$][^mult], namely $f(x) \, e$. Conversely, look for an $e$ outside $M_x$ with $e^2 = e$ such that each $ef$ is a constant multiple of $e$. Outside $M_x$ means here that $e(x) = 1$. Then the open set where $e = 1$ contains no point except $x$, for some $f$ would have different values at the two points. So $\lbrace x \rbrace$ is open exactly if there is such an $e$.
:::

[^mult]: One can say it without constants too: the multiples of $e$ form a field in which $e$ is the one. If all multiples of $e$ are constant multiples, they are a copy of $\mathbb R$. Conversely, let them form a field, and let $e(x) = 1$. The map that sends each multiple to its value at $x$ is a homomorphism from this field to $\mathbb R$ that sends $e$ to $1$, so it is one to one. Now $ef$ and $f(x) \, e$ have the same value at $x$, so they are equal.

And if one knows that a piece is a circle or a closed interval with two different ends, how does one see which of them it is? Take away one point. In the interval only the two ends can be taken away without breaking the rest. In a circle no single point breaks it, for what remains is like an open interval. *Every such sentence about $X$ is a sentence about its ring*, since the ring determines closures, and closures determine everything else. The translation may be long, but it exists.

## What the ring does not know

The theorem is about compact Hausdorff spaces. Both words are needed. Two points, with only the empty set and the whole space open, form a compact space with the same ring as one point. It is not a Hausdorff space. Here are two examples that are not compact.

*The changed line.* If one takes the points $\frac1n$ out of open intervals and calls the rest open, one gets [a finer topology with the same continuous functions](/read/dev.top.metrisation.completely-regular.all-the-values). The rings are not only isomorphic, they are equal. The spaces are not homeomorphic, for only one of them has enough functions to tell points from closed sets.

*Whole numbers.* Let each positive whole number be open by itself. All sequences of real numbers form the ring $C(\mathbb N)$. The sequences that are $0$ from some place on form an ideal, and it is not the whole ring. They have no common zero. So [a maximal ideal that contains them](/read/dev.ring.points.functions.a-space-from-its-ring) belongs to no point.

:::pause
Take only the *bounded* sequences. Then they also form a ring. Of which compact space is it the ring of all continuous functions?
+++
Every bounded function on $\mathbb N$ extends in exactly one way to [the largest compact Hausdorff space in which it is dense](/read/dev.top.metrisation.completely-regular.all-the-values), $\beta \mathbb N$. So the ring is $C(\beta \mathbb N)$, and its maximal ideals are the points of $\beta \mathbb N$. The maximal ideals of the ring of bounded functions form not $\mathbb N$ but a much larger space, with at least as many points as there are real numbers from $0$ to $1$. For number the fractions from $0$ to $1$ and extend this sequence to $\beta \mathbb N$. The image is compact, so it is closed, and it contains all these fractions. So it is the whole interval. Still one can find $\mathbb N$ in it: its points are exactly those points of $\beta \mathbb N$ that are open by themselves. For the function that is $1$ at $n$ and $0$ at all other numbers extends, and the extension is $1$ only at $n$. And every nonempty open set of $\beta \mathbb N$ contains a point of $\mathbb N$.
:::

:::recall guess
One can find the whole space, if it is a compact Hausdorff space. So whatever property of such an $X$ you wrote down, if it can be said with points and closed sets, the ring knows it. Can you now say how?
:::

::drills which-spaces

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The points of a compact Hausdorff space are the maximal ideals of its ring of continuous real functions.
- In such a space a set $A$ touches a point $x$ exactly if every continuous real function that is $0$ on $A$ is $0$ at $x$. So the ring gives back the topology too.
- Compact Hausdorff spaces with isomorphic rings are homeomorphic. Sums and products are enough for this.
- The solutions of $f^2 = f$ count the sets that are open and closed.
- Without compactness, or without enough functions, the ring may belong to another space as well.
:::

## Problems

:::write maps-from-rings proof | Every homomorphism comes from a map
Let $X$ and $Y$ be compact Hausdorff spaces. Homomorphisms of rings send $1$ to $1$.

(a) Let $\varphi : C(Y) \to \mathbb R$ be a homomorphism of rings. Show that $\varphi(c) = c$ for each constant function $c$.

(b) Show that there is exactly one point $y$ in $Y$ with $\varphi(f) = f(y)$ for all $f$.

(c) Let $\Phi : C(Y) \to C(X)$ be a homomorphism of rings. Show that there is exactly one continuous map $h : X \to Y$ with $\Phi(f) = f \circ h$ for all $f$.
+++ hint
For (a): $\varphi$ is the identity on fractions, and it sends squares to squares.
+++ hint
For (c), look for each $x$ at the homomorphism $f \mapsto \Phi(f)(x)$. To show that $h$ is continuous, look at the sets $h^{-1}(U)$ for the open sets $U = \lbrace y : f(y) \ne 0 \rbrace$.
+++
(a) $\varphi$ sends $1$ to $1$, so it sends each fraction $q$ to $q$. If $c \ge c'$, then $c - c'$ is a square of a constant, so $\varphi(c) - \varphi(c')$ is a square in $\mathbb R$ and not negative. Suppose $\varphi(c) \ne c$. Take a fraction $q$ strictly between them. If $c < q < \varphi(c)$, then $\varphi(c) \le \varphi(q) = q$, a contradiction. The other case is the same.

(b) By (a) $\varphi$ is onto the field $\mathbb R$, so its kernel is a maximal ideal, hence $M_y$ for exactly one $y$. For each $f$ the function $f - \varphi(f)$, with the constant $\varphi(f)$, lies in the kernel. So it is $0$ at $y$, and $f(y) = \varphi(f)$. A point $z$ with the same property would have $M_z = M_y$.

(c) For $x \in X$ the map $f \mapsto \Phi(f)(x)$ is a homomorphism to $\mathbb R$. By (b) there is exactly one point $h(x)$ with $\Phi(f)(x) = f(h(x))$ for all $f$. So there is exactly one map $h$, and it remains to show that it is continuous. For $f \in C(Y)$ let $U_f$ be the open set where $f \ne 0$. Then $h^{-1}(U_f)$ is the set where $\Phi(f) \ne 0$, and it is open. Every open set $U$ of $Y$ is a union of sets $U_f$: for $y \in U$ there is a function that is $1$ at $y$ and $0$ outside $U$. So $h^{-1}(U)$ is open.
:::

:::write memory proof | From memory
Let $X$ be a compact Hausdorff space. Prove that every maximal ideal of $C(X)$ is $M_x$ for exactly one point $x$, and that $x$ lies in the closure of $A$ if and only if $\bigcap_{a \in A} M_a \subseteq M_x$.
+++ hint
Let an ideal $I$ be contained in no $M_x$. Find an element of $I$ that has no zero.
+++
The map $f \mapsto f(x)$ is a homomorphism onto $\mathbb R$ with the kernel $M_x$, so $M_x$ is maximal. Let $I$ be an ideal that is contained in no $M_x$. For each $x$ there is $f_x \in I$ with $f_x(x) \ne 0$, and it has no zero in an open set around $x$. Finitely many of these sets cover $X$. The sum $g$ of the squares of these finitely many functions lies in $I$ and is positive everywhere. So $\frac1g$ is continuous, $1 = \frac1g g \in I$, and $I = C(X)$. So a maximal ideal lies in some $M_x$, and then it is equal to $M_x$. If $x \ne y$, there is a function that is $0$ at $x$ and $1$ at $y$, so $M_x \ne M_y$.

The intersection consists of the functions that are $0$ on $A$. If $x$ lies in the closure of $A$, such a function is $0$ at $x$, for it is continuous. If $x$ lies outside the closure, there is a continuous function that is $0$ on the closure and $1$ at $x$, for $X$ is normal and its points are closed. It lies in the intersection and not in $M_x$.
:::

:::write closed-sets proof | Closed sets and ideals
Let $X$ be a compact Hausdorff space. For an ideal $I$ of $C(X)$ let $Z(I)$ be the set of common zeros of the functions in $I$, and for $A \subseteq X$ let $J(A)$ be the ideal of all functions that are $0$ on $A$.

(a) Show that $Z(J(A))$ is the closure of $A$.

(b) Show that $Z(I)$ is never empty if $I \ne C(X)$.

(c) Let $X$ be the interval from $0$ to $1$ and $I$ the ideal of all multiples of the function $t \mapsto t$. Find $J(Z(I))$, and show that it is larger than $I$.
+++ hint
In (c), look for a function that is $0$ at $0$ but grows faster than every multiple of $t$ near $0$.
+++
(a) $x \in Z(J(A))$ says that every function that is $0$ on $A$ is $0$ at $x$. By the description of the closure with ideals this says that $x$ lies in the closure of $A$.

(b) If $Z(I)$ is empty, $I$ lies in no $M_x$. Then finitely many functions of $I$ have no common zero, the sum of their squares lies in $I$ and has an inverse, and $I = C(X)$.

(c) The only common zero is $0$, so $J(Z(I)) = M_0$. The function $\sqrt t$ lies in $M_0$. If $\sqrt t = t \, g(t)$ with a continuous $g$, then $g(t) = \frac1{\sqrt t}$ for $t > 0$, and this is not bounded near $0$. So $\sqrt t$ is not in $I$. So different ideals can have the same set of zeros. Among the ideals of the form $J(A)$ this does not happen.
:::
