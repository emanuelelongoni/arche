---
id: ana.measure.radon-nikodym
status: draft
reading:
  - id: dev.ana.density.decomposition.one-of-two-coins
    says: Two coins and a list, and a proof that finds the density and the part without a density at once.
says: |-
  Let $\mu$ and $\nu$ be finite measures on the same measurable sets of $X$. Suppose that $\nu(A) = 0$ for every $A$ with $\mu(A) = 0$.

  Then $\nu$ has a **density** for $\mu$: there is a measurable function $h : X \to [0, \infty)$ with
  $$\nu(A) = \int_A h\,d\mu \quad \text{for all measurable } A .$$
  Two such functions are equal $\mu$-almost everywhere.
needs: 'The [integral](/atom/ana.measure.monotone) of a measurable function with values in $[0, \infty]$. A measure is finite if the whole space has a finite measure.'
techniques:
  - name: Look for the sets of measure zero
    says: 'You want to write a measure as an integral. Do not search for the function. Show only that sets without $\mu$ have no $\nu$. The theorem gives the function.'
  - name: Compare with the sum
    says: 'Two things of unknown relative size are to be compared. Compare the one with both together. The ratio then lies between $0$ and $1$.'
  - name: Average over what you know
    says: 'You know only some of the measurable sets, for instance those that depend on the first throws. To replace $f$ by a function that uses only them, take the density of $A \mapsto \int_Af\,d\mu$ on these sets.'
neighbours:
  stronger:
    items:
      - atom: ana.density.decomposition
        name: Lebesgue’s decomposition
        says: 'Without the condition there is a rest: $\nu$ is a part with a density and a part that sits on a set of $\mu$-measure $0$.'
      - atom: ana.density.signed
        name: Measures with a sign
        says: 'The measure $\nu$ may also take negative values. Then so does the density: split $\nu$ into its two parts, and use the theorem for each.'
  weaker:
    items:
      - name: Countably many points
        says: 'If $X$ is countable and each point is measurable, $h(x) = \frac{\nu(\{x\})}{\mu(\{x\})}$ where $\mu(\{x\}) > 0$, and $0$ elsewhere.'
  elsewhere:
    items:
      - atom: ana.density.derivative
        name: Densities as limits
        how: finds the density
        says: 'In $\mathbb R^n$ the density for the volume is, almost everywhere, the limit of the ratios on small balls.'
      - atom: ana.lebesgue.absolutely-continuous
        name: Absolutely continuous functions
        how: the same on the line
        says: 'A continuous increasing function is the integral of its derivative exactly if its growth gives nothing to sets of length $0$.'
      - atom: ana.measure.riesz
        name: Each measurement is a product
        how: what the proof rests on
        says: 'In a complete space with a scalar product each continuous linear map to the numbers is the product with a fixed vector.'
  confused:
    items:
      - name: No point has a mass, so there is a density
        atom: ana.density.false-no-point
        says: 'The growth of the staircase gives $0$ to each point, and $1$ to Cantor’s set, which has the length $0$.'
      - name: The density is given at each point
        says: 'It may be changed on any set of $\mu$-measure $0$. A single value means nothing.'
---

## A weight at each place

:::note
![weight]
*The weight.* The mass of $\nu$ over a piece is the area below $h$, if $\mu$ is the length.
:::

A wire has a mass, and it is not equally thick everywhere. For each piece $A$ let $\mu(A)$ be its length and $\nu(A)$ its mass. If the mass is spread along the wire, one describes it by a function, so many grams for each centimetre. One gets the mass of a piece if one adds up this function along it.

When is there such a function? A bead that sits at one point has a mass and no length. No number of grams for each centimetre can give this. More generally, if a set has no length but a mass, there is no such function. The theorem says that nothing else can go wrong.

| $\mu$ | $\nu$ | density |
| --- | --- | --- |
| counts the points of $\{1, \dots, 6\}$ | the chances of a die that is not fair | the chance of each point |
| the length on $[0, 1]$ | the chance that $U^2$ lies in $A$, for an even choice $U$ in $[0, 1]$ | $\frac1{2\sqrt y}$ |
| the length on $[0, 1]$ | $1$ if $\frac12 \in A$, and $0$ if not | none |
| the length on $[0, 1]$ | the growth of Cantor’s staircase on $A$ | none |

::drills find-density

## Why it is true, line by line

One does not compare $\nu$ with $\mu$, but with the sum $\sigma = \mu + \nu$. Then the density lies between $0$ and $1$, and one finds it with geometry.

::bench ana.measure.radon-nikodym

## One density after the other

:::pause
Let $\nu$ have the density $h$ for $\mu$, and let $\rho$ have the density $k$ for $\nu$. Which density has $\rho$ for $\mu$? When has $\mu$ a density for $\nu$, and which one?
+++
For a function $k$ that is $1$ on a set $B$ and $0$ elsewhere $\int_Ak\,d\nu = \nu(A \cap B) = \int_Akh\,d\mu$. So this holds for sums of multiples and, by increasing limits, for all measurable $k \ge 0$. So $\rho$ has the density $kh$. One writes $\frac{d\rho}{d\mu} = \frac{d\rho}{d\nu}\,\frac{d\nu}{d\mu}$, and it looks like the chain rule.

The set where $h = 0$ has the $\nu$-measure $0$. If $\mu$ has a density for $\nu$, then this set has the $\mu$-measure $0$ too. Conversely, if $h > 0$ $\mu$-almost everywhere, then $\frac1h$ is a density of $\mu$ for $\nu$, since $\int_A\frac1h\,d\nu = \int_A\frac1h\,h\,d\mu = \mu(A)$.
:::

::drills after

## The best guess

A random number $f$ is to be guessed, and one knows only part of what decides it. For instance, one has seen the first throw of two. The sets that one can recognise with this knowledge form a smaller family $\mathcal B$ of measurable sets.

Let $f \ge 0$ be integrable. On the sets of $\mathcal B$ alone let $\nu(B) = \int_Bf\,d\mu$. It gives nothing to sets of $\mu$-measure $0$. So it has a density $g$, *and $g$ is measurable for $\mathcal B$*: one can calculate it from what one knows. It has the same average as $f$ on each set that one can recognise. This is the **conditional expectation** of $f$.

:::pause
Two fair dice are thrown, and $f$ is the sum of the two numbers. One sees only the first number $a$. What is $g$?
+++
On the set where the first number is $a$ the function $g$ has one value, and the average of $f$ is $a + \frac{1 + 2 + \cdots + 6}6 = a + \frac72$. So $g = a + \frac72$.
:::

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write small-sets proof | Small for the one, small for the other
Let $\mu$ and $\nu$ be finite measures on the same measurable sets. Show that $\nu(A) = 0$ for all $A$ with $\mu(A) = 0$ if and only if for each $\varepsilon > 0$ there is $\delta > 0$ such that $\mu(A) \le \delta$ implies $\nu(A) \le \varepsilon$. Is this still true if $\nu$ is not finite?
+++ hint
If there is no $\delta$ for some $\varepsilon$, choose sets with $\mu(A_n) \le 2^{-n}$ and look at the points that lie in infinitely many of them.
+++
If the condition with $\varepsilon$ and $\delta$ holds and $\mu(A) = 0$, then $\nu(A) \le \varepsilon$ for each $\varepsilon > 0$.

Conversely suppose that for some $\varepsilon > 0$ there are sets $A_n$ with $\mu(A_n) \le 2^{-n}$ and $\nu(A_n) > \varepsilon$. Let $B_m = A_m \cup A_{m+1} \cup \cdots$, and let $B$ be the intersection of all $B_m$. Then $\mu(B) \le \mu(B_m) \le 2^{1-m}$ for each $m$, so $\mu(B) = 0$. The sets $B_m$ decrease and $\nu$ is finite. So $\nu(B) = \lim\nu(B_m) \ge \varepsilon$. This contradicts the assumption.

For infinite $\nu$ it is false. Let $\mu$ be the length on $[0, 1]$ and $\nu(A) = \int_A\frac{dx}x$. Then $\nu(A) = 0$ if $\mu(A) = 0$, but $\nu$ is infinite on each interval $(0, \delta)$.
:::

:::write infinite proof | Not too large
(a) Let $\mu$ be the length on $[0, 1]$ and let $\nu(A)$ be the number of points of $A$. Show that $\mu(A) = 0$ if $\nu(A) = 0$, and that $\mu$ has no density for $\nu$.

(b) Let $X$ be a union of countably many sets on which both $\mu$ and $\nu$ are finite. Show that the theorem still holds.
+++ hint
For (a) look at sets with a single point.
+++
(a) Only the empty set has no points, and it has the length $0$. Suppose that $\mu(A) = \int_Ah\,d\nu$. For $A = \{x\}$ this gives $0 = h(x)$. So $h = 0$, and $\mu = 0$, which is false. The counting measure is not finite, and $[0, 1]$ is not a countable union of finite sets.

(b) One may take these sets $X_1, X_2, \dots$ disjoint, by removing from each the ones before it. On $X_k$ the theorem gives a density $h_k$. Let $h = h_k$ on $X_k$. For each measurable $A$, by increasing limits, $\nu(A) = \sum_k\nu(A \cap X_k) = \sum_k\int_{A \cap X_k}h\,d\mu = \int_Ah\,d\mu$. Two densities agree $\mu$-almost everywhere on each $X_k$, so they agree almost everywhere.
:::
