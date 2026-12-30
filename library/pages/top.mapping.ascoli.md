---
id: top.mapping.ascoli
status: draft
reading:
- id: dev.top.mapping.ascoli.notes-in-a-grid
  says: From lists of eleven numbers to the theorem, with two proofs and the reason why its conditions are necessary.
- id: dev.top.mapping.attempts.two-buckets
  says: 'What a convergent subsequence is good for: laws of change with more than one future.'
says: |-
  Let $K$ be a nonempty compact space, let $Y$ be a space with a distance $d$, and let $F$ be a set of continuous maps from $K$ to $Y$. As the distance of two maps take the greatest distance of their values.

  The closure of $F$ is compact if and only if

  (i) for each place $x$ and each error $\varepsilon > 0$ there is an open set $U$ around $x$ with $d(f(y), f(x)) < \varepsilon$ for all $y \in U$ and **all** $f \in F$, and

  (ii) for each place $x$ the values $f(x)$ with $f \in F$ lie in a compact subset of $Y$.

  Then each sequence in $F$ has a subsequence that converges uniformly to a continuous map. A set with (i) is called **equicontinuous**, and $U$ a *common margin*. For values in $\mathbb R^n$, (ii) says that the values at each place are bounded.
needs: '[Compact spaces](/atom/top.compact.three-forms), and uniform convergence as convergence for the [greatest distance](/atom/top.mapping.compact-films).'
techniques:
- name: Go by way of finitely many places
  says: To compare two maps of the set at $x$, go to a noted place, change the map there, and go back. The two outer steps
    are small by the common margin.
- name: Take the diagonal
  says: Choose subsequences one inside the other for a list of places, and then the $k$th member of the $k$th. So one has
    convergence at all places of the list.
- name: Get the margin from a bound
  says: A common bound for derivatives, or for integrands, gives a common margin. A bound for the functions themselves gives
    none.
- atom: top.family.tube
  name: Exchange the roles of maps and places
  says: The value depends continuously on the map and the place together. So if the maps form a compact set, one neighbourhood
    of a place serves for all of them.
neighbours:
  same:
    items:
    - atom: top.compact.three-forms
      name: Three forms of compactness
      says: The greatest distance makes the maps a metric space. In a complete metric space a set has a compact closure exactly
        if finitely many balls of each size cover it. For real functions on a compact space the two conditions say this.
  weaker:
    items:
    - atom: ana.contract.arzela-ascoli
      name: The theorem for sequences on a metric space
      says: It gives a convergent subsequence, by a diagonal. It does not say that the conditions are necessary.
  elsewhere:
    items:
    - atom: ana.conformal.montel
      name: Montel's theorem
      how: the common margin comes for free
      says: Complex differentiable functions that are bounded together near each point have common margins for nothing, by
        Cauchy's formula. So bounds alone are enough there.
    - atom: top.finite.box
      name: The box with infinitely many edges
      how: only alike
      says: In a space of sequences with a finite sum of squares, a closed bounded set is compact if the late coordinates
        are small for all its points together. Here too one condition has to hold in common.
  confused:
    items:
    - name: Every map of the set is uniformly continuous
      says: On a compact metric space this is always true. Each map has its own margin then. The theorem needs one for all.
    - name: Convergence at each place
      says: A sequence can converge at each place without any uniformly convergent subsequence, for example $x^k$ on $[0,
        1]$. With common margins on a compact space the two are the same.
  next:
    items:
    - atom: ana.contract.peano
      name: Peano's theorem
      says: A law of change that is only continuous has a solution for a short time.
    - atom: top.mapping.isometry-group
      name: The symmetries of a compact metric space
      says: They have a common margin for nothing, so they form a compact group.
---

## A first use

Cooks compare the ways in which an oven warms up. Each way is a function: at the time $x$ between $0$ and $1$ it has the temperature $f(x)$. All ovens stay between $0$ and $300$ degrees. After a thousand ovens, will there be two whose curves never differ by more than $20$ degrees? And will an endless list of ovens contain curves that come closer and closer to one curve?

The bounds do not answer this. An oven could switch from $0$ to $300$ and back as often as it likes, faster and faster. But if no oven can change by more than, say, $1000$ degrees per unit of time, the answer to the second question is yes. For the first one a thousand ovens need not be enough, but some larger number is, and it can be named beforehand. *The bound for the speed serves for all ovens at once*, and this is what the theorem asks.

:::pause
Which of the two conditions is violated by the ovens that switch faster and faster?
+++
The first one. The temperatures stay in the compact interval from $0$ to $300$. But at each time and for the error $20$ there is no margin that serves for all ovens, for the later ones have changed long before.
:::

## Examples

| Set of functions on $[0, 1]$ | common margin | values at each place | closure |
| --- | --- | --- | --- |
| nowhere steeper than $1$, with $f(0) = 0$ | yes | bounded | compact |
| nowhere steeper than $1$ | yes | not bounded | not compact |
| $x^k$ for $k \ge 1$ | not at $1$ | bounded | not compact |
| $\sin(kx)$ for $k \ge 1$ | nowhere | bounded | not compact |
| $\frac1k \sin(kx)$ for $k \ge 1$ | yes | bounded | compact, with the limit $0$ |
| $\int_0^x g(s) \, ds$ for all continuous $g$ with $\lvert g \rvert \le 1$ | yes | bounded | compact |

In the last line the closure contains functions that are no such integrals, for example $\lvert x - \frac12 \rvert - \frac12$. *A closure can be compact without the set being closed.*

::drills margin-or-bound

## The proof on the bench

Here is the proof for a sequence $f_1, f_2, \dots$ of maps from a nonempty compact space $K$ to a metric space $Y$. Take away a condition and see which line falls first.

::bench top.mapping.ascoli

## Why the conditions are necessary

Let $\Phi$ be a compact set of maps. Fix a place $x$ and an error $\varepsilon$. The pairs $(y, f)$ with $d(f(y), f(x)) < \varepsilon$ form an open set in $K \times \Phi$, since the value is continuous in both together. It contains all pairs $(x, f)$. As $\Phi$ is compact, there is one open $U$ around $x$ such that it contains all pairs $(y, f)$ with $y \in U$. This $U$ is a common margin. The values $f(x)$ with $f \in \Phi$ are a continuous image of $\Phi$, so they form a compact set.

So a common margin is not an additional comfort. *Wherever functions crowd together uniformly, there is one.*

::drills what-follows

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write best-function proof | A best function exists
Let $F$ be the set of all functions $f$ from $[0, 1]$ to $\mathbb R$ with $f(0) = 0$ and $|f(x) - f(y)| \le |x - y|$ for all $x$ and $y$.

(a) Show that $F$ is compact for the greatest distance.

(b) Let $h$ be any continuous function on $[0, 1]$. Show that among all $f \in F$ there is one for which $\int_0^1 (f(x) - h(x))^2 \, dx$ is as small as possible.

(c) Show that there is only one such $f$.
+++ hint
In (b) a continuous function on a compact set has a least value.
+++ hint
In (c) look at the mean of two best functions.
+++
(a) All $y$ with $|y - x| < \varepsilon$ form a common margin. The values lie in $[-1, 1]$. So the closure of $F$ is compact. The conditions pass to limits, so $F$ is closed.

(b) If $f_n \to f$ uniformly, then $(f_n - h)^2 \to (f - h)^2$ uniformly, and the integrals converge. So the integral is a continuous function on the compact set $F$, which is not empty. It has a least value.

(c) Let $f$ and $g$ be two best ones, with the least value $m$. Their mean belongs to $F$. For real numbers $a$ and $b$ we have $\left( \frac{a + b}2 \right)^2 = \frac{a^2 + b^2}2 - \left( \frac{a - b}2 \right)^2$. With $a = f - h$ and $b = g - h$ the integral for the mean is $m - \frac14 \int_0^1 (f - g)^2 \, dx$. It is not less than $m$. So the integral of $(f - g)^2$ is $0$, and $f = g$, since both are continuous.
:::

:::write place-by-place proof | When place by place is enough
Let $K$ be a compact space, and let $f_1, f_2, \dots$ be maps from $K$ to a metric space $Y$ with a common margin at each place for each error. Suppose that $f_n(x) \to f(x)$ for each $x \in K$. Show that $f$ is continuous and that the convergence is uniform. Where does the proof fail for $x^n$ on $[0, 1]$?
+++ hint
First carry the margin over to $f$.
+++
Let $\varepsilon > 0$. For each $x$ let $U_x$ be a common margin for the error $\varepsilon$. For $y \in U_x$ we have $d(f_n(y), f_n(x)) < \varepsilon$ for all $n$. In the limit $d(f(y), f(x)) \le \varepsilon$. So $f$ is continuous.

Finitely many of the $U_x$ cover $K$, for the places $x_1, \dots, x_m$. There is $N$ with $d(f_n(x_i), f(x_i)) < \varepsilon$ for all $n \ge N$ and all $i$. Let $y \in K$, say $y \in U_{x_i}$. Then
$$d(f_n(y), f(y)) \le d(f_n(y), f_n(x_i)) + d(f_n(x_i), f(x_i)) + d(f(x_i), f(y)) < 3 \varepsilon$$
for all $n \ge N$. So the convergence is uniform.

For $x^n$ there is no common margin at $1$. All other places have one.
:::
