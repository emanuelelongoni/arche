---
id: top.orbits.limit-set-basics
status: draft
reading:
  - id: dev.top.orbits.limit-set.short-steps-for-ever
    says: How the limit set is found when one asks what an orbit approaches, and an orbit whose steps tend to $0$ and that never settles.
  - id: dev.top.orbits.watched-quantity.kept-and-falling
    says: How a quantity that falls tells what the limit set is.
says: |-
  Let $T : X \to X$ be a continuous map of a space with a distance, and $x$ a point. The *limit set* $\omega(x)$ consists of all points to which the orbit $x, T(x), T(T(x)), \dots$ comes as near as one likes at times as late as one likes.

  (a) $\omega(x)$ is closed. **The step maps it into itself**, and it does not depend on the first steps.

  (b) If the orbit converges to a point, this point is fixed.

  (c) **If $X$ is compact, $\omega(x)$ is not empty, and the step maps it *onto* itself.** However small $\varepsilon > 0$ is, from some time on the orbit stays nearer than $\varepsilon$ to $\omega(x)$.
needs: 'What it means that a map is [continuous](/atom/ana.near.sequences), said with sequences. A space is *compact* here if every sequence in it has a subsequence that converges in it. On the line these are the closed bounded sets.'
techniques:
  - name: Take a limit along late times
    says: 'A sequence of points of the orbit at later and later times converges to $p$. Take one more step everywhere: the new points converge to $T(p)$. In a compact space one can also take one step less, after passing to a subsequence.'
  - name: Find the end without following the orbit
    says: 'Make a list of the closed sets that the step maps onto themselves. The limit set is one of them. Then use what you know about the orbit to strike out the others.'
neighbours:
  same:
    items:
      - name: What all late parts have in common
        says: 'For each $N$ take the points of the orbit from the time $N$ on, together with their limits. The points that belong to all these sets are exactly those of $\omega(x)$.'
  stronger:
    items:
      - atom: top.orbits.finite-limit-set
        name: A finite limit set is a cycle
        says: 'If $X$ is compact and $\omega(x)$ is finite, it is a single cycle, and the orbit of $x$ approaches the orbit of one of its points for ever. If it is one point, the orbit converges.'
  weaker:
    items:
      - atom: top.orbits.tail-and-cycle
        name: Finite sets
        says: 'In a finite set, with the distance $1$ between any two points, coming near is being there. The limit set is the cycle.'
  elsewhere:
    items:
      - atom: top.orbits.flow
        name: Flows
        how: only alike
        says: 'With a time that runs through all positive numbers one defines $\omega(x)$ in the same words, and the proofs change little.'
  confused:
    items:
      - atom: top.orbits.false-small-steps
        name: Steps that tend to nothing
        says: 'They do not make the orbit converge. A point can go round and round with shorter and shorter steps, and its limit set is a whole circle.'
      - name: A limit set consists of points that come back
        says: 'For a finite limit set this is so. In general a point of $\omega(x)$ may itself never come back near to its own place.'
  next:
    items:
      - atom: top.orbits.watched-quantity
        name: A quantity that falls
        says: 'If a continuous function never grows along the orbits, it is constant on each limit set.'
      - atom: top.orbits.one-orbit-everywhere
        name: One orbit everywhere
        says: 'When is there a point whose orbit comes near every place?'
---

## A photograph with a very long exposure

:::note
![cylinder]
*A walk down to the rim.* The steps become shorter, but they never add up to a finite way. The limit set is the whole rim.
:::

At night a camera stands with an open shutter in front of a machine that moves a small light from place to place, always by the same rule. The picture shows all places where the light has been. But suppose that you want to know how the machine behaves *in the long run*. Then the first minutes are a nuisance. You open the shutter after an hour, and the marks of the first hour are gone. You open it after a year. Is there anything that every such picture shows, however late one begins?

If the light converges to a place, this place is in all pictures (if one draws the limits as well). If the light goes round in a cycle, they all show the cycle. In other cases it may be a curve, or a whole disc. And if the light runs away, there may be nothing at all. What all these pictures have in common is the *limit set*.

| The step | The start | The limit set |
| --- | --- | --- |
| $x \mapsto \frac x2$ on the line | any | the point $0$ |
| $x \mapsto 1 - x^2$ on $[0, 1]$ | $0.5$ | the two points $0$ and $1$ |
| $x \mapsto x + \sqrt2$ on the circle of the length $1$ | any | the whole circle |
| $x \mapsto 2x$ on the same circle | the number with the binary digits $1$ at the places $1, 4, 9, 16, \dots$ | $0, \frac12, \frac14, \frac18, \dots$ |
| $x \mapsto x + 1$ on the line | any | empty |

In every row but the last the space, or a closed part of it in which the orbit stays, is compact. Check that the step maps each of the sets onto itself.

::drills find-the-end

## The move it allows

A limit is easier to talk about than a sequence, because one can *put it into the rule*. Suppose that the orbit has the limit $p$. Then $T(p) = p$, and this is an equation. Without a limit one still has $\omega(x)$, and it satisfies an equation too: $T(\omega(x)) = \omega(x)$.

For example, let $T(x) = x^2$ on $[0, 1]$, and let a start $x < 1$ be given. The orbit falls, so all points of $\omega(x)$ are at most $x$. Let $q$ be the greatest of them. It exists, since $\omega(x)$ is closed and not empty. As the step maps $\omega(x)$ onto itself, $q = r^2$ for some $r$ in $\omega(x)$. Now $r \le q$, so $q = r^2 \le q^2$. With $q < 1$ this leaves only $q = 0$. So the orbit tends to $0$. Here one could have seen this more simply. But the argument used of the rule only that $T(x) < x$ for $0 < x < 1$ and that $T$ never decreases.

**Look at the limit set in place of the orbit, and use that nothing in it is lost under the step.** The greatest point, the point farthest from a given one, the point with the least energy: they all exist in $\omega(x)$, though the orbit need not have them.

::drills use-the-set

## The proof, line by line

This is the part of (c) that is most easily overlooked: in a compact space every point of $\omega(x)$ is reached from a point of $\omega(x)$. Take a condition away, and say which line falls first.

::bench top.orbits.limit-set-basics

:::pause
Prove the last sentence of (c): for each $\varepsilon > 0$ all points of the orbit from some time on have a distance less than $\varepsilon$ from $\omega(x)$.
+++
Suppose that there are infinitely many times at which the distance from every point of $\omega(x)$ is at least $\varepsilon$. As $X$ is compact, the points of these times have a subsequence with a limit $q$. The times go to infinity, so $q$ belongs to $\omega(x)$. But some of the points are nearer to $q$ than $\varepsilon$.
:::

## What it does not say

- *It does not say that the orbit follows one point of $\omega(x)$ for ever.* It is near the set at all late times, but it may be near other points of it than any single orbit in the set would visit. If $\omega(x)$ is finite, there is such a point.
- *It does not say that near starts have near limit sets.* Under $x \mapsto x^2$ on $[0, 1]$ the start $1$ has the limit set $\lbrace 1 \rbrace$, and all others have $\lbrace 0 \rbrace$.
- *It does not say how soon.*

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write minimal proof | Nothing smaller
Let $X$ be compact. Call a closed set $K$ that is not empty and with $T(K) \subseteq K$ *minimal* if it contains no other set of this kind. Show that $K$ is minimal exactly if every point $x$ of $K$ has the limit set $\omega(x) = K$. Which finite sets are minimal?
+++ hint
Where does $\omega(x)$ lie if $x$ belongs to $K$?
+++
Let $K$ be closed and not empty with $T(K) \subseteq K$, and let $x$ belong to $K$. The orbit of $x$ stays in $K$. As $K$ is closed, $\omega(x)$ lies in $K$. It is closed and not empty, and the step maps it into itself.

So if $K$ is minimal, $\omega(x) = K$.

Conversely, let $\omega(x) = K$ for every $x$ in $K$. Let $L \subseteq K$ be closed and not empty with $T(L) \subseteq L$. Take $x$ in $L$. As before, $\omega(x)$ lies in $L$. So $K \subseteq L$, and $L = K$.

A finite minimal set is the limit set of one of its points, so it is a cycle. And a cycle is minimal, since every point of it gets to all others. In general a minimal set need not be finite: for $x \mapsto x + \sqrt2$ on the circle it is the whole circle.
:::

:::write connected proof | Small steps cannot jump
Let $X$ be compact and $T$ continuous, and suppose that the distance from $T^n(x)$ to $T^{n+1}(x)$ tends to $0$. Show that $\omega(x)$ does not fall into two closed parts $A$ and $B$ that are not empty and have no common point.
+++ hint
Two such parts have a positive distance. Where is the orbit when it passes from the one to the other?
+++
Suppose that it does. $A$ and $B$ are closed in a compact space, so there is $\delta > 0$ such that each point of $A$ has a distance of at least $3\delta$ from each point of $B$. By (c) from some time on every point of the orbit is nearer than $\delta$ to a point of $A$ or to a point of $B$. It cannot be both, since then two points of $A$ and $B$ would be less than $2\delta$ apart.

The orbit comes near points of $A$ and near points of $B$ at arbitrarily late times. So there are arbitrarily late times $n$ at which $T^n(x)$ is near $A$ and $T^{n+1}(x)$ near $B$. The step between them is longer than $3\delta - 2\delta = \delta$. This contradicts that the steps tend to $0$.
:::
