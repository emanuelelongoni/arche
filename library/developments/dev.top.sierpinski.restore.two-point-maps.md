---
id: dev.top.sierpinski.restore.two-point-maps
title: What do maps to two points say?
status: draft
commission: the reading "what-maps-two-points-say" of the inquiry "opens" in docs/proposals/levels, lane topology of docs/commissions/first-readings/README.md
checks: dev.top.sierpinski.restore.two-point-maps/checks/
mathematics: dev.top.sierpinski.restore.two-point-maps/mathematics.yaml
assumes: []
---

You measure an unknown number $x$, each time more exactly. Each measurement gives you an open interval in which $x$ lies, and nothing else. The intervals become as short as you like, but never a single point. Which of these can you hope to find out for certain, one day?

- that $x > 0$;
- that $x = 0$.

If $x$ is greater than $0$, then a day comes when the interval is shorter than $x$. Then it cannot reach down to $0$, and you know. If $x$ is $0$, [that day never comes][^measure]. Each measurement says "$0$, or nearly", and you will wait for ever without knowing whether to wait longer. You can *refute* that $x = 0$. You cannot confirm it.

[^measure]: ![measure]
  Above, one more measurement decides. Below, no measurement will.

So there are questions with one answer that can be heard, and one that cannot. We shall see that this is what open sets are about.

::drills confirm

:::write guess line
If two properties can be confirmed, can one confirm that both hold? And with infinitely many properties? Guess in one line.
:::

## A space with one voice

Let $U$ be the set of all numbers that have a certain property. The property can be confirmed if for each $x$ in $U$ there is a length $r > 0$ such that all numbers nearer to $x$ than $r$ are in $U$. For then every interval around $x$ that is shorter than $r$ settles the matter. But that says that [$U$ is open][^open].

[^open]: A set of real numbers is open if it contains around each of its points an interval. In a *space* one declares which sets are open. The empty set and the whole have to be, and with them every union of open sets and the intersection of any two. A map is continuous if the points that it sends into an open set always form an open set. [Where this comes from](/read/dev.top.limits.continuity.open-sets-only).

Write $1$ for "confirmed" and $0$ for "nothing heard so far". The two answers are not of equal rank: $1$ is a definite event, and $0$ is not. This is what the space $S = \lbrace 0, 1 \rbrace$ says, whose open sets are $\varnothing$, $\lbrace 1 \rbrace$ and $S$. The point $1$ has an open set for itself, and $0$ has none.

:::atom top.sierpinski.classify | Open sets are maps
For every space $X$, taking $f$ to the set of all $x$ with $f(x) = 1$ is a bijection from the continuous maps $f : X \to S$ to the open sets of $X$.
:::

For $f$ to be continuous, three sets have to be open. The points sent into $\varnothing$ form the empty set, and those sent into $S$ form $X$. The third is the set where $f$ is $1$.

:::note
*The axioms, in this light.* If one of many properties holds, wait until one of them is confirmed. If two hold, wait for both. If infinitely many hold, there may be no day on which all of them have been confirmed. So any union of open sets is open, the intersection of two is open, and an infinite one need not be.
:::

## The list that was lost

Somebody has lost the list of the open sets of a space $X$. But the list of all continuous maps from $X$ to $S$ has been found. The space has three points $a$, $b$, $c$, and [these are the maps][^rows], written as the values at $a$, $b$, $c$:

$$000, \quad 010, \quad 110, \quad 011, \quad 111 .$$

[^rows]: ![rows]
  A row for each map. Dark is $1$.

:::pause
Restore the open sets.
+++
Read in each row where the ones are: $\varnothing$, $\lbrace b \rbrace$, $\lbrace a, b \rbrace$, $\lbrace b, c \rbrace$, and $X$.
:::

:::atom top.sierpinski.restore | Nothing is lost
The open sets of a space $X$ are exactly the sets on which the continuous maps $X \to S$ are $1$.
:::

One can even see from such a list whether it can be the list of a space. In the rows, a union is the larger value in each place, and an intersection the smaller. So the rows must contain the one with only zeros and the one with only ones, with any rows their largest values, and with any two their smallest values. That is all.

::drills rows

## The other key

It seems a matter of taste which of the two points is open. Let $R$ be the same two points with the open sets $\varnothing$, $\lbrace 0 \rbrace$ and $\lbrace 0, 1 \rbrace$. If one exchanges the names $0$ and $1$, then $R$ becomes $S$. But suppose that nobody tells you which key was used, and you read in a list of maps where the ones are.

:::pause no
Let $g : X \to R$ be continuous. Must the set where $g$ is $1$ be open?
+++
Now it is the set where $g$ is $0$ that is open. The ones form its complement, so they form a [*closed*](/atom/top.sep.closed-set) set, and this need not be open. For example, let $X$ be the line, and $g(x) = 1$ only for $x = 0$.
:::

With the right key nothing is lost here either. Reading the zeros gives [a bijection from the continuous maps $X \to R$ to the open sets](/atom/top.sierpinski.repair). And reading the ones gives all closed sets, each once. In the language of measurements: the closed sets are the properties that can be *refuted*, if they do not hold. A topology can be given by its open sets or by its closed sets, by what can be confirmed or by what can be refuted.

::drills key

## A detector

What are such maps good for, if they say only what the open sets say? They can be composed. Let $h : X \to Y$ be a map between two spaces. If $h$ is continuous, then so is $f \circ h$ for every continuous $f : Y \to S$. And if $h$ is not continuous, one of these maps notices it.

:::atom top.sierpinski.catch | Catching a discontinuity
Let $U$ be an open set in $Y$ such that the points that $h$ sends into $U$ do not form an open set. Let $f : Y \to S$ be $1$ on $U$ and $0$ elsewhere. Then $f$ is continuous, and $f \circ h$ is not.
:::

For $f \circ h$ is $1$ exactly at the points that $h$ sends into $U$. So to know the continuous maps into $Y$ it is enough to know the space $S$ and the continuous maps from $Y$ to $S$.

::drills detector

## Sets that move

Now something that is hard to say without the space $S$. Let an open set of $X$ change with time, or with any other parameter: to each point $z$ of a space $Z$ belongs an open set $A_z$ of $X$. When does $A_z$ change *continuously*?

The sets $A_z$ are maps $X \to S$. Fix a point $x$ of $X$ and ask of it only whether it is in $A_z$. That gives a map $Z \to S$, with the value $1$ if $x \in A_z$. We shall say that the family changes continuously, [as seen from each point][^pointwise], if all these maps are continuous.

[^pointwise]: The continuous maps $X \to S$ are made into a space so that this is exactly continuity of $z \mapsto A_z$: one takes the fewest open sets for which each evaluation $f \mapsto f(x)$ is continuous.

:::atom top.sierpinski.columns | One point at a time
The family $A_z$ changes continuously, as seen from each point, if and only if for every $x$ in $X$ the set of all $z$ with $x \in A_z$ is open in $Z$.
:::

[Draw $z$ to the right and $x$ upwards][^plane]. The family is then a region in the plane. That each $A_z$ is open is a condition on its vertical lines. That it changes continuously is a condition on its horizontal lines.

[^plane]: ![plane]
  The set $A_z$ of all $x < z$. Vertical: $A_z$ for one $z$. Horizontal: all $z$ with $x \in A_z$, for one $x$.

Let $X$ and $Z$ be the real line, and let $A_z$ be the set of all $x < z$. For a fixed $x$ we get all $z > x$, an open set. So this set grows continuously, as one would expect. But continuity with values in $S$ is one-sided. If $x$ belongs to $A_z$, it has to stay for all parameters near $z$. If it does not belong to $A_z$, it may be there at any parameter close by.

::drills moving

:::pause no
Suppose that all vertical and all horizontal lines meet a region in open sets. Must the region be open in the plane?
+++
Take away from the plane the points $(1, 1), (\tfrac12, \tfrac12), (\tfrac13, \tfrac13), \dots$ Each vertical and each horizontal line loses at most one point, so what it keeps is open in it. But every disc around $(0, 0)$ has lost some of its points, though $(0, 0)$ is still there. So to see the family from each point is less than to see it as a whole.
:::

:::write whole-proof proof | The lost list, with nothing in front of you
Let $X$ be a set with a topology, and let $S = \lbrace 0, 1 \rbrace$ have the open sets $\varnothing$, $\lbrace 1 \rbrace$ and $S$. Prove that $U \subseteq X$ is open if and only if there is a continuous map $f : X \to S$ such that $U$ is the set where $f$ is $1$. Then show the following: if two topologies on one set $X$ have the same continuous maps to $S$, they are equal.
+++ hint
There is only one map that can belong to $U$.
+++
Let $f$ be continuous. The set $\lbrace 1 \rbrace$ is open in $S$, so the set where $f$ is $1$ is open. Conversely let $U$ be open, and let $f$ be $1$ on $U$ and $0$ elsewhere. The points that $f$ sends into $\varnothing$, $\lbrace 1 \rbrace$ and $S$ form $\varnothing$, $U$ and $X$. All three are open, so $f$ is continuous.

If two topologies have the same continuous maps to $S$, then by the first part a set is open for one exactly if it is open for the other.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Think of an open set as a property that can be confirmed when it holds, and of a closed set as one that can be refuted when it fails.
- Asymmetric questions want an asymmetric space of answers.
- To test a map, compose it with simple maps for which one knows what continuity means.
- What is said about a family for each point separately need not be true of the whole.
:::

## Problems

:::write two-colours proof | Two colours of equal rank
Let $D = \lbrace 0, 1 \rbrace$ be the space in which all four subsets are open. Which subsets of $X$ correspond to the continuous maps $X \to D$? Can the open sets of the real line be restored from them? You may use that $\varnothing$ and the whole line are the only sets of real numbers that are both open and closed.
+++ hint
Now two sets have to be open, one for each value.
+++
A map $f : X \to D$ is continuous exactly if the set $U$ where it is $1$ and the set where it is $0$ are both open. So these maps correspond to the sets $U$ that are open and closed.

On the line there are only two of them, so there are only the two constant maps. The set with the open sets $\varnothing$ and the whole line only has the same two maps. So the open sets of the line cannot be restored. In a finite space with all subsets open, they can.
:::

:::write orders proof | The same for orders
Let $\le$ be a relation on a set $X$ such that $x \le x$, and such that $x \le y$ and $y \le z$ imply $x \le z$. Call a map $f : X \to \lbrace 0, 1 \rbrace$ *rising* if $x \le y$ implies $f(x) \le f(y)$. Show that the relation can be restored from its rising maps: $x \le y$ holds if and only if $f(x) \le f(y)$ for every rising $f$. Which subsets of $X$ belong to the rising maps, and are they the open sets of a topology?
+++ hint
For a given $x$, look at the map that is $1$ at all $y$ with $x \le y$, and $0$ elsewhere.
+++
If $x \le y$, then $f(x) \le f(y)$ for every rising $f$, by definition. Conversely, let $f_x(y)$ be $1$ if $x \le y$ and $0$ otherwise. This map is rising: if $y \le z$ and $f_x(y) = 1$, then $x \le y \le z$, so $f_x(z) = 1$. If now $f(x) \le f(y)$ for every rising $f$, then $1 = f_x(x) \le f_x(y)$, so $x \le y$.

The set where $f$ is $1$ contains with a point all larger ones, and each set with this property belongs to a rising map. The empty set and $X$ are of this kind, and so are all unions and all intersections of such sets. So they are the open sets of a topology, in which even infinite intersections of open sets are open.
:::
