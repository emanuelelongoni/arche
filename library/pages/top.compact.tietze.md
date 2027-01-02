---
id: top.compact.tietze
status: draft
reading:
- id: dev.top.compact.tietze.two-thirds
  says: How a rough guess, corrected for ever, becomes an extension, and what goes wrong for unbounded functions.
- id: dev.top.functions.normal-tests.contour-lines
  says: Where the first functions on a normal space come from.
says: |-
  Let $A$ be a closed subset of a [normal](/atom/top.functions.normal-tests) space $X$.

  (a) Every continuous function from $A$ to $[-1, 1]$ is the restriction of a continuous function from $X$ to $[-1, 1]$.

  (b) Every continuous function from $A$ to $\mathbb R$ is the restriction of a continuous function from $X$ to $\mathbb R$.

  All spaces with a distance and all compact Hausdorff spaces are normal.
needs: '[Urysohn''s lemma](/atom/top.functions.normal-tests): a function between two disjoint closed sets. And that a [uniform
  limit](/atom/ana.exchange.continuous) of continuous functions is continuous. The proof for spaces with a distance works
  on every space.'
techniques:
- atom: top.compact.tietze
  name: Guess and correct
  says: Find a rough solution whose error is at most a fixed part of the old one. Treat the error in the same way, and add
    everything up. The same idea proves the open mapping theorem of functional analysis.
- atom: top.compact.tietze
  name: Press together, extend, stretch
  says: Send the line into an interval, solve the bounded problem, and keep away from the ends before you go back.
- atom: top.compact.tietze.proof-by-sublevel-sets
  name: Extend the sublevel sets
  says: Extend not the function but the sets on which it is at most $r$. Then no series is needed.
neighbours:
  same:
    items:
    - atom: top.functions.normal-tests
      name: Normality
      says: If (b) holds for all closed sets of a space, the space is normal.
  weaker:
    items:
    - atom: top.functions.normal-tests
      name: Two values
      says: Let $A$ consist of two disjoint closed sets, and the function be $0$ on the one and $1$ on the other. This is
        Urysohn's lemma.
    - name: Closed sets of the line
      says: 'There one can draw the extension: straight across each gap.'
  elsewhere:
    items:
    - name: The formula of McShane and Whitney
      how: the same question with a slope that is kept
      says: If $|f(a) - f(b)| \le L \, d(a, b)$ on any nonempty subset $A$ of a space with a distance, then $\inf_a (f(a)
        + L \, d(x, a))$ is an extension with the same $L$. Here $A$ need not be closed.
    - name: Continuous linear functionals
      how: the same question for linear functions
      says: On a subspace of a normed space they extend with the same norm. This is the theorem of Hahn and Banach.
  confused:
    items:
    - name: Extending from a dense subset
      says: Then there is at most one extension to a Hausdorff space, and often none. Here $A$ is closed, and there are in
        general many extensions.
    - atom: top.loops.no-retraction
      name: Extending a map to a circle or to a sphere
      says: This may be impossible. The identity of the circle does not extend to the disc.
  next:
    items:
    - atom: top.functions.bounded-compact
      name: Bounded functions and compactness
      says: A space with a distance on which all continuous functions are bounded is compact.
    - atom: top.functions.convex-choice
      name: Choices from convex sets
      says: One prescribes at each point a convex set of allowed values.
---

## A first use

A thermometer has been read along the coast and on some islands, and the values change continuously along the coast. Is there a temperature for the whole sea that fits, and that nowhere leaves the range of the values that were read? Coast and islands together form a closed set in the plane. *So there is one, by the theorem.* It does not tell which one is right, and there are always many.

The theorem is used most often where one would not think of temperatures. For example, let a space with a distance contain a sequence of different points $x_1, x_2, \dots$ of which no subsequence converges. These points form a closed set, and on it every function is continuous. So there is a continuous function on the whole space with $f(x_n) = n$, or with any other values.

:::pause
Is there a continuous function on the plane that is $\sin t$ at each point $(t, \frac1t)$ with $t > 0$, and $\cos t$ at each point $(t, 0)$ with $t \ge 0$?
+++
Yes. Both curves are closed in the plane, and they do not meet. So together they are a closed set, and the function on it is continuous. The curves come nearer and nearer to each other, and still their values may differ.
:::

## Closed, normal, real

| Without | an example that fails |
| --- | --- |
| $A$ closed | $\sin \frac1x$ on the set of all $x > 0$, to be extended to the line |
| $X$ normal | the two values $0$ and $1$ on two disjoint closed sets that cannot be separated |
| real values | the identity of the circle, to be extended to the disc with values in the circle |

For the values, one can replace $\mathbb R$ by $\mathbb R^n$, by a cube or by a closed disc: extend each coordinate, and push back what leaves the figure.

::drills does-it-extend

## How it can be proved

- *Guess and correct.* Let $|f| \le 1$ on $A$. Take a function on $X$ with values from $-\frac13$ to $\frac13$ that is $\frac13$ where $f \ge \frac13$ and $-\frac13$ where $f \le -\frac13$. The error is at most $\frac23$. Do the same with the error, and add up. The $n$-th correction is at most $\frac13 (\frac23)^{n - 1}$, so the sum is continuous.
- *Extend sets instead of values.* A continuous function is known if one knows the sets on which it is at most $r$, for all fractions $r$. These sets are extended one after the other, each into the room between those before it.
- *In a space with a distance* there are formulas. One of them is a quotient of distances with a greatest lower bound in it.

For unbounded functions one presses the line into the open interval from $-1$ to $1$ first. The extension may reach the ends, and so it is multiplied by a function that is $1$ on $A$ and $0$ where the ends are reached.

::drills size-of-an-extension

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write inside-a-disc proof | Values in a disc
Let $A$ be closed in a normal space $X$, and let $D$ be the closed disc of radius $1$ in the plane. Show that every continuous map from $A$ to $D$ extends to a continuous map from $X$ to $D$. Then show the same for maps to an *open* disc.
+++ hint
Extend the coordinates. What do you do with values outside the disc?
+++
Extend both coordinates by the theorem to a map $g$ from $X$ to the plane. Let $p$ be the map of the plane to $D$ that leaves the points of $D$ where they are and sends every other point $v$ to $\frac v{|v|}$. It is continuous, since $p(v) = \frac v{\max(1, |v|)}$. Then $p \circ g$ is an extension with values in $D$.

For the open disc first find an extension $g$ to the closed disc. The set $B$ of all $x$ with $|g(x)| = 1$ is closed, and it does not meet $A$. So there is a continuous function $u$ from $X$ to $[0, 1]$ that is $1$ on $A$ and $0$ on $B$. The map $u g$ agrees with $g$ on $A$, and $|u g| < 1$ everywhere.
:::

:::write with-a-slope proof | An extension with the same slope
Let $X$ be a space with a distance, $A$ a nonempty subset, not necessarily closed, and $L \ge 0$. Let $f$ be a real function on $A$ with $|f(a) - f(b)| \le L \, d(a, b)$ for all $a, b \in A$. Show that
$$F(x) = \inf_{a \in A} \bigl( f(a) + L \, d(x, a) \bigr)$$
is an extension of $f$ to $X$ with $|F(x) - F(y)| \le L \, d(x, y)$ for all $x$ and $y$. Why does this not contradict the example $\sin \frac1x$?
+++ hint
First show that the numbers of which one takes the greatest lower bound are bounded below.
+++
Fix $b \in A$. For all $a \in A$ we have $f(a) + L \, d(x, a) \ge f(b) - L \, d(a, b) + L \, d(x, a) \ge f(b) - L \, d(x, b)$. So the greatest lower bound exists. If $x = b$ lies in $A$, this says $F(b) \ge f(b)$, and with $a = b$ one gets $F(b) \le f(b)$. So $F = f$ on $A$. For any $x$, $y$ and $a$ we have $f(a) + L \, d(x, a) \le f(a) + L \, d(y, a) + L \, d(x, y)$. Taking greatest lower bounds gives $F(x) \le F(y) + L \, d(x, y)$, and the same with $x$ and $y$ exchanged.

For $\sin \frac1x$ there is no such $L$. Between $x > 0$ near $0$ and other points near $0$ the values differ by up to $2$, while the distance is as small as one likes.
:::
