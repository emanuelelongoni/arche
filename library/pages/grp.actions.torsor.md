---
id: grp.actions.torsor
status: draft
reading:
  - id: dev.grp.actions.torsor.points-without-origin
    says: How to calculate with points when nobody has said where zero is.
  - id: dev.grp.actions.torsors.fibre-of-multiplication
    says: A family of torsors, one over each element of a set of products.
says: |-
  Let $G$ be a group. A *$G$-torsor* is a non-empty set $X$ on which $G$ acts, such that for any two points $x, y \in X$ there
  is **exactly one** $g \in G$ with $g \cdot x = y$. This $g$ is called the *difference* of $y$ from $x$.
needs: 'What it means that a group *acts* on a set: $e \cdot x = x$ and $g \cdot (h \cdot x) = (gh) \cdot x$.'
techniques:
  - atom: tech.trivialise-uniform-fibres
    name: Choose a point, compute, and forget it again
    says: 'With an origin, a torsor is the group, and one can calculate. What does not depend on the origin is a statement about
      the torsor. Always ask at the end: what if I had chosen another?'
  - atom: tech.determine-an-equivariant-map-at-one-point
    name: One value determines the map
    says: A map between torsors that respects the action is known as soon as one knows where one point goes.
  - atom: tech.undo-one-solution
    name: One solution and the differences
    says: Find a single solution by any means. The others are what the group makes of it.
neighbours:
  same:
    items:
      - atom: grp.actions.regular-action
        name: A regular action
        says: 'One orbit, and only $e$ leaves any point where it is. The first says “at least one $g$”, the second “at most
          one”. The word *torsor* is used when one thinks of the set, and not of the action.'
      - name: A non-empty $X$ for which $(g, x) \mapsto (g \cdot x, x)$ is a bijection from $G \times X$ to $X \times X$
        says: 'The same in one line: for each pair of points there is one way, and only one, from the first to the second.'
  stronger:
    items:
      - atom: grp.actions.transitive-action
        name: A transitive action
        says: 'At least one $g$ for each pair, not exactly one. Then $X$ looks like the left cosets of a stabiliser. In a torsor the
          stabiliser is $\lbrace e \rbrace$.'
      - atom: grp.actions.family-of-torsors
        name: A family of torsors
        says: One torsor over each point of a set. If one chooses an origin in each, the family becomes a product.
  weaker:
    items:
      - atom: grp.actions.eg-cosets-and-transporters-are-torsors
        name: A left coset $aH$
        says: 'A torsor for $H$, when $h$ moves $x$ to $xh^{-1}$. Only the coset $H$ itself contains $e$.'
  elsewhere:
    items:
      - atom: grp.actions.eg-linear-equation-as-a-torsor
        name: The solutions of a linear equation that has one
        how: a case of this
        says: The solutions of the equation with right side $0$ form a group, and it moves the solutions by adding.
      - atom: grp.linear.ordered-bases-are-a-torsor
        name: The ordered bases of $F^n$
        how: a case of this
        says: Exactly one invertible matrix carries one ordered basis to another. The standard basis is an origin that
          coordinates have chosen for us.
      - atom: grp.actions.eg-expressions-of-a-product-form-a-torsor
        name: The ways to write $g$ as $hk$
        how: a case of this
        says: If there is one, $H \cap K$ moves them, and any two differ by exactly one element.
  confused:
    items:
      - name: The group itself
        says: 'Every torsor is in bijection with $G$, but no bijection is singled out. In a group one element is special, and
          one can multiply two elements. In a torsor one cannot.'
      - atom: grp.actions.free-action
        name: A free action
        says: 'At most one $g$ for each pair of points. The even numbers move all whole numbers freely by adding, but none carries $0$ to $1$.'
---

## Differences without a zero

:::note
![origin]
*The same points, two sets of names.* Each choice of an origin gives every point a name. The arrow between two points needs none.
:::

What time is it? The question has no answer until someone has said when the day begins. But “how long from now until the train leaves?” has one. Moments cannot be added. Durations can, and a duration added to a moment gives a moment.

Many sets behave like the moments.

| The points | What carries one to another | Which question has no answer |
| --- | --- | --- |
| the functions $F$ with $F' = f$, for a continuous $f$ on $\mathbb{R}$ | adding a constant | which $F$ is *the* one? |
| the solutions of $Ax = b$, if there is one | adding a solution of $Ax = 0$ | where is zero? |
| the ordered bases of $\mathbb{R}^n$ | an invertible matrix | which is the first basis? |
| the elements of a left coset $aH$ | an element of $H$ | which element gives the coset its name? |

In each line there is a group on the right, and it moves the set on the left: from any point to any other, in exactly one way. That is a torsor.

:::write which-sense short | What makes sense without an origin?
Points of a line are given by numbers, but someone may move the zero. Which of these are points, which are differences, and which are neither: $y - x$, $\ x + y$, $\ \tfrac12(x + y)$, $\ x + y - z$?
+++ hint
Add the same number $c$ to $x$, $y$ and $z$. What happens to the result?
+++
$y - x$ stays the same: it is a difference. $\tfrac12(x + y)$ and $x + y - z$ change by $c$, as points do: they are points. $x + y$ changes by $2c$. It is neither, and to speak of it one has to say where zero is.
:::

::drills origin

## Why this is the right definition

:::note
*What should be kept, and what forgotten?* The definition keeps everything about $G$ except the place of $e$. Test this by taking away each of its words.
:::

One wants a set that is like $G$, except that nobody has said which point is $e$. Then two things should hold. Differences exist: something carries $x$ to $y$. And they are well defined: only one thing does.

| Leave out … | and one gets |
| --- | --- |
| “exactly one”, and say “at least one” | $S_3$ moving three points. There are two ways from $1$ to $2$, so “the difference” means nothing. |
| “exactly one”, and say “at most one” | copies of $G$ side by side, perhaps many, with no way from one to another |
| “non-empty” | the empty set. An equation with no solution would have a torsor of solutions. |
| “torsor”, and choose a point | $G$ once more, with that point as $e$ |

The last line deserves a proof, since it says that nothing was lost.

:::claim origin | An origin turns a torsor into its group
Let $X$ be a $G$-torsor and $x_0 \in X$. Then $g \mapsto g \cdot x_0$ is a bijection $G \to X$. If one takes $x_1 = a \cdot x_0$ in place of $x_0$, the point that was called $g$ is now called $ga^{-1}$. But the element that carries one point to another is the same for both origins.
+++
For each $x \in X$ exactly one $g$ has $g \cdot x_0 = x$. That is the bijection. Next, $g \cdot x_0 = ga^{-1} \cdot (a \cdot x_0) = (ga^{-1}) \cdot x_1$, so the new name is $ga^{-1}$. Last, if two points are called $g$ and $g'$, then $g'g^{-1}$ carries the first to the second. With the new names it is $(g'a^{-1})(ga^{-1})^{-1} = g'a^{-1}ag^{-1} = g'g^{-1}$.
:::

Names change on the right, and the group moves points on the left. That is why the two do not disturb each other.

::drills which

## Calculating with differences

:::note
![triangle]
Going from $x$ to $z$ by way of $y$.
:::

Write $\delta(y, x)$ for the element that carries $x$ to $y$. One does not need coordinates to calculate with it. To show that some $g$ *is* $\delta(y, x)$, show that it carries $x$ to $y$: there is no other. So

$$\delta(z, y)\,\delta(y, x) = \delta(z, x), \qquad \delta(x, y) = \delta(y, x)^{-1} .$$

::drills differences

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write maps proof | There are no bad maps
Let $X$ and $Y$ be $G$-torsors, and let $f : X \to Y$ respect the action: $f(g \cdot x) = g \cdot f(x)$. Show that $f$ is a bijection.
+++ hint
Fix one point $x_0$. Every point of $X$ is $g \cdot x_0$ for exactly one $g$.
+++ hint
And every point of $Y$ is $g \cdot f(x_0)$ for exactly one $g$.
+++
Let $x_0 \in X$ and $y_0 = f(x_0)$. For $y \in Y$ exactly one $g$ has $g \cdot y_0 = y$. The points of $X$ are the $g \cdot x_0$, each for one $g$, and $f(g \cdot x_0) = g \cdot y_0$. So exactly one point of $X$ goes to $y$.
:::

:::write midpoint short | One solution is enough
Two people have solved the same linear equation and found different solutions $x$ and $y$. A third says: “then $2x - y$ is one too, and $x + y$ is in general not.” Is this right?
+++ hint
Apply $A$ to both.
+++
Yes. If $Ax = b$ and $Ay = b$, then $A(2x - y) = 2b - b = b$. But $A(x + y) = 2b$, which is $b$ only if $b = 0$. In the language of torsors: $2x - y = x + (x - y)$ is a point moved by a difference. For $x + y$ one would need an origin.
:::
