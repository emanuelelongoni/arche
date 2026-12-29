---
id: dev.ana.density.decomposition.one-of-two-coins
title: When has one measure a density for another?
status: draft
commission: the reading "when-has-one-measure-a-density" of the inquiry "averages" in docs/proposals/levels
checks: dev.ana.density.decomposition.one-of-two-coins/checks/
mathematics: dev.ana.density.decomposition.one-of-two-coins/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Two coins lie in a drawer. One is fair. The other shows heads with the chance $\frac35$. Somebody has taken one of them, has thrown it ten times, and shows you the list. There are seven heads on it.

Which coin was it? You cannot know. But you can say how much better the one coin explains the list than the other. The bent coin produces this list with the chance $0.6^7 \cdot 0.4^3$, and the fair one with the chance $0.5^{10}$. The ratio is about $1.8$.

Now let the list be endless.

:::write guess line
Can you tell now which coin it was? And what becomes of the ratio?
:::

::live ana-averages/coins

## A weight for each list

Look at all lists of $n$ throws. The fair coin gives each of them the chance $2^{-n}$. The bent coin, with the chance $p$ for heads, gives $p^k(1 - p)^{n - k}$ to a list with $k$ heads. The ratio is

$$L_n = 2^n p^k (1 - p)^{n - k} .$$

If one knows the fair coin and this ratio, one knows the bent coin too. The chance of any set $A$ of lists for the bent coin is the sum of $L_n \cdot 2^{-n}$ over the lists in $A$. One says that the bent coin has the **density** $L_n$ for the fair one.

Now in general. Let $\mu$ and $\nu$ be two measures on a set $X$, with the same measurable sets. A measurable function $h \ge 0$ is a density of $\nu$ for $\mu$ if

$$\nu(A) = \int_A h\,d\mu \quad \text{for all measurable } A .$$

It says how much one has to weigh $\mu$ at each place to get $\nu$. We look at finite measures only.

:::pause
Name a condition that is clearly necessary for a density. Then find two measures on the line for which there is none.
+++
If $\mu(A) = 0$, then $\int_Ah\,d\mu = 0$, whatever $h$ is. So $\nu$ must give nothing to each set to which $\mu$ gives nothing.

Let $\mu$ be the length on $[0, 1]$, and let $\nu$ be the measure that gives $1$ to each set that contains $\frac12$, and $0$ to the others. Then $\mu\left(\left\{\frac12\right\}\right) = 0$ and $\nu\left(\left\{\frac12\right\}\right) = 1$.
:::

::drills weights

## Endless lists

What happens to the two coins when the list has no end? [The part of heads tends to the chance of the coin](/atom/ana.measure.strong-law), for almost all lists. So let $F$ be the set of all endless lists for which this part tends to $\frac12$. The fair coin gives $F$ the chance $1$, and the bent coin gives it the chance $0$.

:::pause
Has the bent coin a density for the fair one on endless lists? What does the ratio $L_n$ do for a list of the fair coin?
+++
It has no density. The complement of $F$ has the chance $0$ for the fair coin and $1$ for the bent one.

For a list of the fair coin $\frac kn$ tends to $\frac12$. So
$$\sqrt[n]{L_n} = 2\,p^{k/n}(1 - p)^{1 - k/n} \to 2\sqrt{p(1 - p)} .$$
This is less than $1$ for $p \ne \frac12$. So $L_n \to 0$ for almost all lists of the fair coin.
:::

This is remarkable. For each $n$ the average of $L_n$ over all lists of the fair coin is $1$. And yet $L_n$ tends to $0$ almost everywhere. [The mass escapes upwards][^escape], to rarer and rarer lists on which $L_n$ is huge. At the end nothing is left of the weight. The two measures live on two sets that have nothing in common.

[^escape]: ![escape]
  The ratio $L_n$ for the fair coin and $p = \frac35$, on a scale of factors. The path goes up and down, but in the long run it falls.

So after finitely many throws there is a weight for each list. After endlessly many there is certainty, and the weight has disappeared. Is it always one or the other? Or are there mixtures?

## Compare with the sum

Let $\mu$ and $\nu$ be any two finite measures. How could one find a density, if there is one? The function $h$ may be unbounded, and this makes the search hard. There is a trick that one does not forget. *Do not compare $\nu$ with $\mu$. Compare it with $\mu + \nu$.*

:::pause
Suppose that $\nu$ has the density $h$ for $\mu$. Which density has it for $\mu + \nu$?
+++
We look for $u$ with $\nu(A) = \int_A u\,d\mu + \int_A u\,d\nu = \int_A(u + uh)\,d\mu$. This is right if $u(1 + h) = h$, so for
$$u = \frac h{1 + h} .$$
It lies between $0$ and $1$, however large $h$ is.
:::

The new density $u$ says [which part of the mass][^share] at a place belongs to $\nu$. A part lies between $0$ and $1$. So the search has become bounded, and one can use geometry.

[^share]: ![share]
  At each place the light column is the mass of $\mu$ and the dark one the mass of $\nu$. The number $u$ is the part of the dark one in both together. At the last place there is only $\nu$, and $u = 1$.

Look at the space $H$ of all real functions $g$ for which $\int g^2\,d(\mu + \nu)$ is finite. [It is complete](/atom/ana.measure.lp), and it has the scalar product $\langle g, k\rangle = \int gk\,d(\mu + \nu)$. The map

$$g \mapsto \int g\,d\nu$$

is linear. It is continuous too: by the inequality of Cauchy and Schwarz

$$\left|\int g\,d\nu\right| \le \int|g|\,d(\mu + \nu) \le |g|\,\sqrt{(\mu + \nu)(X)} .$$

:::atom ana.measure.riesz | Each measurement is a product
Let $H$ be a Hilbert space, and let $\ell$ be a linear and continuous map from $H$ to the numbers. Then there is exactly one $u \in H$ with $\ell(g) = \langle g, u\rangle$ for all $g \in H$.
:::

So there is a function $u$ with

$$\int g\,d\nu = \int gu\,d(\mu + \nu) \quad \text{for all } g \in H .$$

If one takes for $g$ the function that is $1$ on $A$ and $0$ elsewhere, this says that $u$ is a density of $\nu$ for $\mu + \nu$. Nobody has constructed it. It is there since a complete space with a scalar product has no holes.

:::pause
Show that one may take $0 \le u \le 1$. (Look at the set where $u > 1$, and at the set where $u < 0$.)
+++
Let $A$ be the set where $u > 1$. Then $\nu(A) = \int_Au\,d(\mu + \nu) \ge (\mu + \nu)(A) \ge \nu(A)$. So all these are equal, and $\int_A(u - 1)\,d(\mu + \nu) = 0$. Since $u - 1 > 0$ on $A$, the set $A$ has measure $0$. On the set where $u < 0$ the integral of $u$ is $\nu$ of this set, so at least $0$. Hence this set has measure $0$ too. On these two sets we may change $u$ as we like.
:::

## One proof for both

Now go back from $u$ to $h$. From $u = \frac h{1 + h}$ we get $h = \frac u{1 - u}$. This makes sense where $u < 1$. And where $u = 1$?

::live ana-averages/split

:::pause
Let $N$ be the set where $u = 1$. How large is $\mu(N)$?
+++
We have $\nu(N) = \int_N1\,d(\mu + \nu) = \mu(N) + \nu(N)$. So $\mu(N) = 0$. On $N$ there is nothing of $\mu$, and everything there belongs to $\nu$.
:::

There it sits, the part of $\nu$ that has no density. Outside of $N$ the function $h = \frac u{1 - u}$ is finite, and it is a density: for a measurable $A$ outside of $N$ we have $\int_A(1 - u)\,d\nu = \int_Au\,d\mu$. If one gives both sides the additional weight $\frac1{1 - u}$, this becomes $\nu(A) = \int_A\frac u{1 - u}\,d\mu$.

:::atom ana.density.decomposition | Lebesgue’s decomposition
Let $\mu$ and $\nu$ be finite measures on the same measurable sets of $X$. There are a measurable set $N$ with $\mu(N) = 0$ and a measurable function $h \ge 0$ such that
$$\nu(A) = \int_Ah\,d\mu + \nu(A \cap N) \quad \text{for all measurable } A .$$
The function $h$ is unique up to a set of $\mu$-measure $0$, and $N$ is unique up to a set that has measure $0$ for both.
:::

The first part has a density. The second part lives on a set that $\mu$ does not see. It is called *singular*. For the coins with finitely many throws the second part is $0$. For endless throws the first part is $0$.

:::atom ana.measure.radon-nikodym | The theorem of Radon and Nikodym
Let $\mu$ and $\nu$ be finite measures on the same measurable sets. If $\nu(A) = 0$ whenever $\mu(A) = 0$, then $\nu$ has a density for $\mu$.
:::

This is now one line: $\mu(N) = 0$, so $\nu(N) = 0$, and the singular part is $0$. The condition that was clearly necessary is also sufficient.

::drills decompose

## Mass without points

Let $\mu$ be the length on $[0, 1]$. The easiest singular measure sits on one point. One is tempted to think that this is the only obstacle: *if $\nu$ gives nothing to any single point, then it has a density.*

:::pause
Throw a fair coin endlessly, and write a digit for each throw: $0$ for tails and $2$ for heads. Read the list as a number in base three. How large is the chance for a single number? In which set do all these numbers lie, and how long is it?
+++
Each single list has the chance $0$, and different lists give different numbers. So no point has mass. The numbers lie in Cantor’s set. After $n$ digits it is covered by $2^n$ intervals of length $3^{-n}$, so its length is at most $\left(\frac23\right)^n$ for all $n$, and so it is $0$. The whole mass lives on a set of length $0$.
:::

:::atom ana.density.false-no-point | A false conclusion
Let $\nu$ be a finite measure on the line that gives nothing to each single point. *Then it has a density for the length.* This is false.
:::

[A measure can be spread so finely][^cantor] that no point has mass, and so tightly that its place has no length.

[^cantor]: ![cantor]
  The mass is halved at each step, and the length is only a third.

## Small balls find it

The theorem says that $h$ exists. It does not say how to calculate it. For the volume in space one can. [Averages over small balls](/read/dev.ana.lebesgue.differentiation.grain-of-dust) find a function at almost every point. So they find $h$, if there is no singular part. And if there is one?

:::atom ana.density.derivative | Mass by volume
Let $\nu$ be a finite measure on the Borel sets of $\mathbb R^n$, and let $h$ be the density of its first part for the volume. Then for almost every $x$ the ratio
$$\frac{\nu(B(x, r))}{|B(x, r)|}$$
tends to $h(x)$ for $r \to 0$.
:::

So at almost every point the singular part leaves no trace. The reason is again that disjoint balls cannot hold more than there is. Let $\sigma$ be the singular part, which lives on $N$. The complement of $N$ lies in an open set $U$ with $\sigma(U) < \varepsilon$. A point outside of $N$ at which the ratio for $\sigma$ stays above $t$ has small balls inside $U$ around it that hold more than $t$ times their volume. By the greedy choice such points have at most the volume $\frac{3^n\varepsilon}t$. This is true for all $\varepsilon$.

This is how physicists define a density, as mass by volume for small pieces. The theorem says that this works at almost all points, for any distribution of mass.

::drills by-volume

## Gains and losses

Sometimes a set function takes both signs, like the gains and losses of a business. Let $\sigma$ give a real number to each measurable set, such that the numbers of disjoint sets $A_1, A_2, \dots$ add up to the number of their union.

:::atom ana.density.signed | Gains here, losses there
For such a $\sigma$ there is a measurable set $P$ with $\sigma(A) \ge 0$ for all measurable $A \subseteq P$ and $\sigma(A) \le 0$ for all measurable $A$ outside of $P$. So $\sigma$ is the difference of two finite measures that live on disjoint sets.
:::

If $\sigma = \nu - \mu$ for two finite measures, we have the set $P$ already: it is the set where $u \ge \frac12$, that is, where $\nu$ has at least as much of the mass as $\mu$. In general one looks for [a set of largest value](/atom/ana.density.signed#proof).

This is also the answer to a practical question. You see one list of ten throws and must decide for one of the two coins. If you want the sum of the two chances of a mistake to be as small as possible, decide for the bent coin exactly if $L_{10} \ge 1$, that is, if $u \ge \frac12$.

:::recall guess
This was your guess about the endless list.
:::

:::write whole-proof proof | The decomposition, with nothing in front of you
Let $\mu$ and $\nu$ be finite measures on the same measurable sets of $X$. Show that there are a measurable set $N$ with $\mu(N) = 0$ and a measurable function $h \ge 0$ such that $\nu(A) = \int_Ah\,d\mu + \nu(A \cap N)$ for all measurable $A$. You may use that in a Hilbert space each continuous linear map to the numbers is the product with a vector.
+++ hint
Compare $\nu$ with $\mu + \nu$, in the space of functions with an integrable square.
+++
Let $\varrho = \mu + \nu$, and let $H$ be the Hilbert space of the real functions with an integrable square for $\varrho$. The map $g \mapsto \int g\,d\nu$ is linear on $H$, and $\left|\int g\,d\nu\right| \le \int|g|\,d\varrho \le \sqrt{\varrho(X)}\,|g|$. So there is $u \in H$ with $\int g\,d\nu = \int gu\,d\varrho$ for all $g \in H$.

For $A = \{u > 1\}$ and $g = 1_A$ we get $\varrho(A) \ge \nu(A) = \int_Au\,d\varrho$, so $\int_A(u - 1)\,d\varrho \le 0$, and $\varrho(A) = 0$. For $A = \{u < 0\}$ we get $0 \le \nu(A) = \int_Au\,d\varrho$, so $\varrho(A) = 0$. We change $u$ on these sets and have $0 \le u \le 1$.

The formula says $\int g(1 - u)\,d\nu = \int gu\,d\mu$ for all bounded measurable $g \ge 0$, and by increasing limits for all measurable $g \ge 0$. Let $N = \{u = 1\}$. With $g = 1_N$ we get $0 = \mu(N)$. Let $h = \frac u{1 - u}$ outside of $N$ and $h = 0$ on $N$. For a measurable $A$ let $g = \frac1{1 - u}$ on $A \setminus N$ and $g = 0$ elsewhere. Then
$$\nu(A \setminus N) = \int_{A \setminus N}\frac u{1 - u}\,d\mu = \int_Ah\,d\mu .$$
Add $\nu(A \cap N)$ on both sides.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A density of $\nu$ for $\mu$ says how to weigh $\mu$ to get $\nu$. There is one exactly if $\nu$ gives nothing to the sets to which $\mu$ gives nothing.
- In general $\nu$ splits into a part with a density and a part that lives on a set of $\mu$-measure $0$.
- The trick is to compare with the sum. Then the density lies between $0$ and $1$. Where it is $1$, there is the singular part.
- Two different coins can be weighed against each other after finitely many throws. After endlessly many they live on different sets.
- In space the density is the limit of mass by volume, at almost every point.
:::

## Problems

:::write chain proof | Weights are multiplied
Let $\lambda$, $\mu$ and $\nu$ be finite measures on the same measurable sets. Let $\mu$ have the density $f$ for $\lambda$, and let $\nu$ have the density $h$ for $\mu$. Show that $\nu$ has the density $hf$ for $\lambda$. When has $\lambda$ a density for $\mu$, and which one?
+++ hint
First show $\int g\,d\mu = \int gf\,d\lambda$ for all measurable $g \ge 0$.
+++
For $g = 1_A$ the formula $\int g\,d\mu = \int gf\,d\lambda$ is the definition of the density. So it holds for sums of multiples of such functions, and by increasing limits for all measurable $g \ge 0$. With $g = 1_Ah$ we get $\nu(A) = \int_Ah\,d\mu = \int_Ahf\,d\lambda$.

If $\lambda$ has a density for $\mu$, then $\lambda(Z) = 0$ for the set $Z = \{f = 0\}$, since $\mu(Z) = \int_Zf\,d\lambda = 0$. Conversely let $\lambda(Z) = 0$. With $g = \frac1f$ on $A \setminus Z$ and $0$ elsewhere, $\int_{A \setminus Z}\frac1f\,d\mu = \lambda(A \setminus Z) = \lambda(A)$. So $\frac1f$, with the value $0$ on $Z$, is a density. The condition is that $f > 0$ almost everywhere for $\lambda$.
:::

:::write zero-one proof | Never a mixture
The two coins now change from throw to throw. In throw number $k$ the first coin is fair, and the second shows heads with the chance $\frac12 + a_k$, where $0 \le a_k \le \frac14$. All throws are independent. Let $P$ and $Q$ be the two measures on endless lists. For $n$ throws let $L_n$ be the density of $Q$ for $P$, and let $c_n = \int\sqrt{L_n}\,dP$.

(a) Show that $c_n = \prod_{k \le n}\frac{\sqrt{1 + 2a_k} + \sqrt{1 - 2a_k}}2$.

(b) Suppose that $\sum a_k^2 = \infty$. Show that $c_n \to 0$, and conclude that there is a set of lists with the chance $1$ for $P$ and $0$ for $Q$.
+++ hint
For (a) the density is a product of factors that belong to independent throws. For (b) look at the event $\{L_n \ge 1\}$ and compare its chances.
+++
(a) In throw $k$ the ratio of the chances is $1 + 2a_k$ for heads and $1 - 2a_k$ for tails, and $L_n$ is the product of these ratios. The integral of a product of functions of independent throws is the product of the integrals. For one throw $\int\sqrt{\cdot}\,dP$ is $\frac12\sqrt{1 + 2a_k} + \frac12\sqrt{1 - 2a_k}$.

(b) The square of this factor is $\frac{1 + \sqrt{1 - 4a_k^2}}2 \le 1 - a_k^2$, since $\sqrt{1 - s} \le 1 - \frac s2$. So $c_n^2 \le \prod_{k \le n}(1 - a_k^2) \le e^{-\sum_{k \le n}a_k^2} \to 0$.

Let $A_n = \{L_n \ge 1\}$. Then $P(A_n) \le \int\sqrt{L_n}\,dP = c_n$. On the complement $L_n \le \sqrt{L_n}$, so $Q(A_n^c) = \int_{A_n^c}L_n\,dP \le c_n$. Choose $n_1 < n_2 < \cdots$ with $c_{n_j} \le 2^{-j}$. Let $B$ be the set of the lists that lie in infinitely many $A_{n_j}$. Then $P(B) \le \sum_{j \ge i}2^{-j}$ for each $i$, so $P(B) = 0$. A list outside of $B$ lies in $A_{n_j}^c$ for all large $j$. For each $i$ the set of lists that lie in $A_{n_j}^c$ for all $j \ge i$ has at most the chance $Q(A_{n_j}^c) \le 2^{-j}$ for each $j \ge i$, so the chance $0$. Countably many such sets have together the chance $0$. So $Q(B^c) = 0$. The complement of $B$ is the set that we want.
:::

:::write conditional proof | A mean for each piece of knowledge
Let $P$ be a probability measure on $X$, and let $\mathcal B$ be a smaller family of measurable sets, closed under complements and countable unions, with $X$ in it. Let $f \ge 0$ be an integrable function. Show that there is a function $m$, measurable for $\mathcal B$, with $\int_Bm\,dP = \int_Bf\,dP$ for all $B \in \mathcal B$. What is $m$ if $\mathcal B$ consists of $\varnothing$, $X$, one set $B$ with $0 < P(B) < 1$ and its complement?
+++ hint
Define a second measure on $\mathcal B$.
+++
For $B \in \mathcal B$ let $\nu(B) = \int_Bf\,dP$. This is a finite measure on $\mathcal B$. If $P(B) = 0$, then $\nu(B) = 0$. So by the theorem of Radon and Nikodym, used for the measures $P$ and $\nu$ on $\mathcal B$, there is a density $m \ge 0$ that is measurable for $\mathcal B$. This is the claim.

In the example a function that is measurable for $\mathcal B$ is constant on $B$ and on its complement. So $m = \frac1{P(B)}\int_Bf\,dP$ on $B$, the mean of $f$ over $B$, and in the same way on the complement. One calls $m$ the *conditional expectation* of $f$: the best guess of $f$ if one only knows which sets of $\mathcal B$ one is in.
:::
