---
id: set.size.schroeder-bernstein
status: draft
says: |-
  If there is a one-to-one map from $X$ into $Y$ and a one-to-one map from $Y$ into $X$, then there is a one-to-one map from $X$ *onto* $Y$.

  Such a map into the other set may leave elements out. Written with sizes: from $|X| \le |Y|$ and $|Y| \le |X|$ follows $|X| = |Y|$.
needs: 'Sets and maps. A map is *one-to-one* if it sends different elements to different elements, and *onto* if it reaches everything. [Two sets have the same size](/atom/set.size.same-size) if some map between them is both.'
techniques:
  - name: Trace it back
    says: 'If each thing has at most one origin, follow the origins back as far as they go. What you find at the end sorts the things into classes, and in each class the question is easy.'
  - name: Say what the solution must satisfy
    says: 'We look for the part $A$ of $X$ on which $f$ is used. Write down the equation that $A$ must satisfy, and show that it has a solution.'
  - name: Two estimates in place of an equality
    says: 'To show that two sizes are equal, show that neither is larger. Each of the two maps may be as wasteful as you like.'
neighbours:
  stronger:
    items:
      - atom: grp.order.knaster-tarski
        name: Maps that respect an order have a fixed point
        says: 'In a complete lattice every map that respects the order leaves something fixed. For the subsets of $X$ this is the main step of the second proof.'
  confused:
    items:
      - atom: set.size.same-size
        name: Of any two sets, one fits into the other
        says: 'Also true, but a different statement, and its proof needs the axiom of choice. Our theorem says what follows if *both* fit into each other. It needs no choice.'
      - atom: grp.homs.false-same-order-isomorphic
        name: Equal sizes make equal groups
        says: 'False. The map that the theorem gives respects no operation, not even if both given maps do.'
  next:
    items:
      - atom: set.size.continuum
        name: Sets with the size of the line
        says: 'The line, the plane, the subsets of $\mathbb N$, and the continuous functions from $\mathbb R$ to $\mathbb R$ all have the same size.'
      - atom: set.size.square
        name: Pairs from an infinite set
        says: 'With the axiom of choice: an infinite set has as many elements as there are pairs of its elements.'
      - atom: set.size.algebraic
        name: Most real numbers are transcendental
        says: 'There are only countably many roots of polynomials with integer coefficients, and there are more real numbers than that.'
---

## A plate with a rim

:::note
![plates]
*Everybody on the marked circles moves inwards by one circle.* The circles become smaller and smaller, and there is always a next one.
:::

Take two round plates of the same size. The first has its rim: all points whose distance from the centre is at most $1$. From the second the rim has been removed, so here the distance is less than $1$. Can the points of the two plates be paired, so that each point of one has exactly one partner on the other?

The second plate fits into the first; leave each point where it is. The first one fits into the second if one shrinks it to half its size. So each has room for the other. But neither map is a pairing: the first misses the rim, and the second misses everything outside the middle.

If plates had finitely many points, there would be nothing to do. Two finite sets that fit into each other are equally large. But here a set fits into a part of itself, and the argument is gone.

Let us try. Every point of the first plate shall stay where it is, if possible. For the points of the rim it is not possible. Let them use the other map, and go halfway to the centre. Now they take the places of the points at the distance $\frac12$. So these must move too, and they also go halfway, to the distance $\frac14$. And so on. The points at the distances $1, \frac12, \frac14, \frac18, \dots$ all move, and all the others stay. Everybody has a place, no place is taken twice, and none is empty. The disturbance has been carried inwards and never arrives anywhere.

This is the whole idea. Two wasteful maps are given. One uses the first, and wherever that leads to a conflict one uses the second. The theorem says that this always works out.

| Two sets of the same size | from the first into the second | back |
| --- | --- | --- |
| the plates with and without a rim | shrink | leave everything in place |
| the finite words in the letters a to z, and the numbers $1, 2, 3, \dots$ | read the letters as digits from $1$ to $26$ in the base $27$; let the empty word be $27$ | write $n$ times the letter a |
| the positive fractions and the numbers $1, 2, 3, \dots$ | send $\frac pq$ in lowest terms to $2^p3^q$ | $n$ is a fraction |
| the sets of natural numbers and the real numbers | a number with the digits $0$ and $1$ in the base $3$ | the places of all smaller rational numbers in a list |

::drills apply

## The move it allows

One never has to build a perfect pairing. Two wasteful maps are enough, and wasteful maps are easy.

There are as many real numbers as sets of natural numbers. To find a pairing directly is unpleasant. The binary digits almost give one, but $0.0111\dots$ and $0.1000\dots$ are the same number, and one has to repair this. With the theorem nothing has to be repaired.

*From sets to numbers.* Send a set $S$ of natural numbers to $\sum_{n \in S} \frac1{3^n}$. This is a number whose digits in the base $3$ are only $0$ and $1$, and two different sets give different numbers. That most real numbers are left out does not matter.

*From numbers to sets.* Number the rational numbers as $q_0, q_1, q_2, \dots$, and send a real number $x$ to the set of all $n$ with $q_n < x$. Between two different real numbers there is a rational one. So different numbers give different sets.

That is the proof. The two maps have nothing to do with each other.

::drills wasteful

## Two proofs

Let $f \colon X \to Y$ and $g \colon Y \to X$ be one-to-one. We may suppose that $X$ and $Y$ have no elements in common; otherwise paint the elements of $X$ red and those of $Y$ blue.

**Ancestors.** Call $x$ the parent of $f(x)$, and $y$ the parent of $g(y)$. Since the maps are one-to-one, each element has *at most one* parent. So one can trace back each element: its parent, the parent of the parent, and so on, now in $X$, now in $Y$. There are three possibilities. The line begins with an element of $X$ that has no parent, or it begins with an element of $Y$ that has none, or it has no beginning. An element and its parent are always of the same kind.

In the first kind each $y$ has a parent. So $f$ pairs the elements of $X$ of this kind with those of $Y$. In the second kind each $x$ has a parent, and $g$ makes the pairs. In the third kind everything has a parent, and both maps do it. Take $f$ for the first and the third kind, and $g$ backwards for the second. This is the pairing.

**An equation for a set.** We want to use $f$ on some part $A$ of $X$, and $g$ backwards on the rest. For this the rest must be exactly what $g$ makes out of the elements of $Y$ that $f(A)$ leaves over:
$$X \setminus A = g\left(Y \setminus f(A)\right) .$$
Is there such a set $A$? Put $\Phi(A) = X \setminus g(Y \setminus f(A))$. We need $\Phi(A) = A$. If $A$ grows, $f(A)$ grows, what is left over becomes smaller, and $\Phi(A)$ grows. Now let $A$ be the union of all sets $B \subseteq X$ with $B \subseteq \Phi(B)$. For each of them $B \subseteq \Phi(B) \subseteq \Phi(A)$. So $A \subseteq \Phi(A)$. Then also $\Phi(A) \subseteq \Phi(\Phi(A))$, so $\Phi(A)$ is one of the sets $B$, and $\Phi(A) \subseteq A$. Hence $\Phi(A) = A$. On $A$ use $f$, and on the rest use $g$ backwards. Since the maps are one-to-one, this is a pairing.

::proofs two-injections

:::note
*Which solution?* The equation may have several. The union of all $B$ is the largest one. It consists of the elements of the first and of the third kind.
:::

Both proofs cut $X$ into two parts and use one map on each. They differ in how they find the cut. The first asks each single element for its history. One can follow it, and in examples one finds the pairing in this way. For the plates only the points at the distances $1, \frac12, \frac14, \dots$ have a line that begins on the rim.

The second never looks at an element. It writes down what the cut must satisfy, and finds a solution as a union of attempts. No history is needed, no counting of steps, not even the natural numbers. The same thought shows in many other places that something exists that stays fixed.

| If one asks for … | ancestors | an equation for a set |
| --- | --- | --- |
| the partner of a given element | trace it back; if the line does not end, one may never know | is not given |
| the reason why it works out | in a line with a beginning one map fits exactly | the parts fit because of the equation |
| what is used | natural numbers, to count the steps | unions of sets |
| the axiom of choice | is not needed | is not needed |

::drills histories

## No word can be spared

The proof with ancestors, line by line. Take a condition away, and say which line falls first.

::bench set.size.schroeder-bernstein

The theorem gives a map between *sets*. It promises nothing more. A pairing of the points of the two plates cannot be continuous in both directions: the plate with its rim is compact, and the other one is not.

::drills careful

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write holes proof | A plane with holes
Let $C$ be a countable set of points of the plane. Show that the plane without $C$ has as many points as the line.

You may use that there are as many points in the plane as on the line, and that there are uncountably many real numbers.
+++ hint
Find a whole line that misses $C$.
+++
For each real number $a$ consider the vertical line of all points $(a, y)$. These lines have no points in common, and there are uncountably many. Each point of $C$ lies on only one of them. So some vertical line $L$ contains no point of $C$.

Now $L \subseteq \mathbb R^2 \setminus C \subseteq \mathbb R^2$. So $|\mathbb R| = |L| \le |\mathbb R^2 \setminus C|$ and $|\mathbb R^2 \setminus C| \le |\mathbb R^2| = |\mathbb R|$. By the theorem the sizes are equal.
:::

:::write disc-and-square proof | A disc and a square, in two pieces each
Show that one can cut a full disc into two parts $A$ and $A'$, and a full square into two parts $B$ and $B'$, so that $B$ is a copy of $A$ on a different scale, and $B'$ a copy of $A'$ on a different scale. The parts may look strange.
+++ hint
Shrink the disc until it fits into the square, and the square until it fits into the disc. What does the theorem’s proof do with these two maps?
+++
Let $X$ be the disc and $Y$ the square. Let $f \colon X \to Y$ shrink the disc and move it into the square, and let $g \colon Y \to X$ do the same for the square and the disc. Both are one-to-one, and they keep all shapes.

By the second proof there is a set $A \subseteq X$ with $X \setminus A = g(Y \setminus f(A))$. Put $A' = X \setminus A$, $B = f(A)$ and $B' = Y \setminus B$. Then $B = f(A)$ is a smaller copy of $A$. And $A' = g(B')$ is a smaller copy of $B'$, so $B'$ is a larger copy of $A'$.
:::
