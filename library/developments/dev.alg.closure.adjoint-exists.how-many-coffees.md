---
id: dev.alg.closure.adjoint-exists.how-many-coffees
title: When can a map be undone as well as possible?
status: draft
commission: the reading "best-answer" of the inquiry "two-orders" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.closure.adjoint-exists.how-many-coffees/checks/
mathematics: dev.alg.closure.adjoint-exists.how-many-coffees/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A coffee costs three euros. You have $y$ euros. How many coffees can you buy?

For $12$ euros there are $4$. For $14$ euros there are also $4$, and something is left over. The map from coffees to prices, $x \mapsto 3x$, cannot be inverted, for no number of coffees costs $14$ euros. And yet nobody at the counter is confused. The question has [a best answer][^stairs]: the largest $x$ with $3x \le y$.

Now the owner changes the prices. Each *order* costs one euro extra, however many coffees it contains. So $x$ coffees cost $3x + 1$ euros.

:::write guess line
Does the question "how many can I order for $y$ euros?" still have a best answer for every $y = 0, 1, 2, \dots$? What has changed? Guess.
:::

[^stairs]: ![stairs]
  To the right the euros, upwards the best answer. At a light point nothing is left over.

## The best answer

Let $L$ and $Q$ be [ordered sets][^order], and let $f : L \to Q$ be a map. We ask, for each $y$ in $Q$: *which is the greatest $x$ with $f(x) \le y$?* If there is one for every $y$, call it $g(y)$.

[^order]: In an ordered set two elements need not be comparable. A *supremum* of a set $S$ is an upper bound that lies below all other upper bounds. In a *complete lattice* every subset has a supremum and an infimum. [More about best bounds](/read/dev.grp.order.complete-lattice.wall-of-lamps).

If $f$ respects the order, "$g(y)$ is the greatest $x$ with $f(x) \le y$" can be said in one line:

$$f(x) \le y \quad \text{exactly when} \quad x \le g(y) .$$

:::pause
Show that the line says just this. Let $f$ respect the order.
+++
Let the line hold. With $x = g(y)$ the right side is true, so $f(g(y)) \le y$: the answer $g(y)$ is allowed. And each allowed $x$ satisfies $x \le g(y)$. So $g(y)$ is the greatest one.

Conversely, let $g(y)$ be the greatest allowed element. If $f(x) \le y$, then $x \le g(y)$. And if $x \le g(y)$, then $f(x) \le f(g(y)) \le y$, since $f$ respects the order.
:::

This is a [Galois connection](/read/dev.alg.closure.from-relation.who-speaks-what) once more, only that now both maps respect the order. (For $g$: if $y \le y'$, then $f(g(y)) \le y \le y'$, so $g(y) \le g(y')$.) One calls $f$ the *lower adjoint* and $g$ the *upper adjoint*. Nothing about $g$ is a matter of taste: if there is a $g$, then there is only one.

For the coffees, $3x \le y$ holds exactly when $x \le \lfloor \frac{y}{3} \rfloor$, where $\lfloor \ \rfloor$ means rounding down. *To divide by $3$ and round down is the best answer to multiplying by $3$.*

:::aloud
$\lfloor r\rfloor$ | the floor of r
:::

::drills answer

::live alg-closure/coffee

## What a map must respect

Suppose that $f$ respects the order, and that there is a best answer $g(y)$ for every $y$. Then $f$ has a remarkable property: it turns suprema into suprema.

:::pause
Let $s$ be the supremum of a subset $S$ of $L$. Show that $f(s)$ is the supremum of all $f(x)$ with $x$ in $S$. Take any $y$ in $Q$, and ask when $f(s) \le y$.
+++
$f(s) \le y$ holds exactly when $s \le g(y)$. This holds exactly when $x \le g(y)$ for all $x$ in $S$, since $s$ is the supremum. And this holds exactly when $f(x) \le y$ for all $x$ in $S$.

So the elements $y$ above $f(s)$ are exactly the upper bounds of the $f(x)$. This says that $f(s)$ is the smallest upper bound.
:::

So if a map respects the order and destroys some supremum, then some $y$ has no best answer. This also explains the owner's new prices. Which supremum is destroyed by $x \mapsto 3x + 1$? Take the smallest set there is, the *empty* one. Its supremum is the least element, $0$ coffees. It ought to go to the least element, $0$ euros, but it goes to $1$. And in fact, with $y = 0$ euros one cannot even order nothing.

:::recall guess
What had you thought about the extra euro?
:::

And the other way round? If $f$ respects all suprema, is there a best answer? There is just one candidate, for a greatest element of a set is always its supremum. Take *all* $x$ with $f(x) \le y$, and form their supremum.

:::atom alg.closure.adjoint-exists | When every question has a best answer
Let $L$ be a complete lattice, $Q$ an ordered set and $f : L \to Q$ a map. There is a map $g : Q \to L$ such that $f(x) \le y$ holds exactly when $x \le g(y)$, if and only if $f$ turns the supremum of each subset of $L$ into the supremum of its image.

Then $g(y)$ is the supremum of all $x$ with $f(x) \le y$, and it is itself one of them.
:::

(The numbers of coffees $0, 1, 2, \dots$ become a complete lattice if one adds an element $\infty$ above all of them. Then $\infty$ is added to the prices too, and $f(\infty) = \infty$.)

*Why is the supremum itself allowed?* First, $f$ respects the order: if $x \le x'$, then $x'$ is the supremum of $\{x, x'\}$, so $f(x')$ is the supremum of $\{f(x), f(x')\}$. Now let $S$ be the set of all $x$ with $f(x) \le y$, and let $s$ be its supremum. Then $f(s)$ is the supremum of the $f(x)$ with $x$ in $S$. All these are at most $y$. So $f(s) \le y$. This is the whole point: *a supremum of allowed elements is allowed.*

:::pause
Where was it used that $L$ is complete? Look at the map that sends each fraction to itself, as a real number, $f : \mathbb{Q} \to \mathbb{R}$. Ask for the greatest fraction $x$ with $f(x) \le \sqrt 2$.
+++
There is none. $\sqrt2$ is no fraction, and between each fraction below $\sqrt2$ and $\sqrt2$ there is another one. The map $f$ destroys no supremum that exists among the fractions, for a smaller real bound would leave room for a smaller fraction. But the supremum that should be the answer does not exist there.
:::

::drills suprema

## Best answers that you have used already

*Images.* Let $h : X \to Y$ be a map between sets. For $A \subseteq X$ let $h(A)$ be its image, and ask: which is the largest $A$ whose image lies in $B$? It is the inverse image:

:::aloud
$h(A)$ | h of A
$h^{-1}(B)$ | h inverse of B
:::

$$h(A) \subseteq B \quad \text{exactly when} \quad A \subseteq h^{-1}(B) .$$

So the image is a lower adjoint, and therefore $h(A \cup A') = h(A) \cup h(A')$. We need not check this. For $\cap$ it can fail, and nobody had promised it: if $h(1) = h(2)$, take $\{1\}$ and $\{2\}$.

Now ask for a best answer *to the inverse image*: which is the largest $C \subseteq Y$ with $h^{-1}(C) \subseteq A$?

:::pause
Describe it. Which $y$ may belong to $C$?
+++
Each $y$ whose preimages all lie in $A$. Those $y$ without any preimage belong to it too, for they bring nothing into $h^{-1}(C)$. So $C$ is the set of all $y$ such that every $x$ with $h(x) = y$ lies in $A$.
:::

So the inverse image [stands in the middle][^middle]. It is the best answer to one map, and it has a best answer itself. As an upper adjoint it respects intersections (turn both orders round, and suprema become infima), and as a lower adjoint it respects unions. *This is the reason why [the inverse image behaves better than the image](/read/dev.set.maps.there-and-back.questions-at-a-distance).*

[^middle]: ![middle]
  A map $h$ from five points to four. On the left the dark points are $A$, the hollow ones are not in $A$. On the right the points whose preimages all lie in $A$ have a ring. The last of them has no preimage.

*If ... then.* Fix two sets $A, B \subseteq X$. Which is the largest $C \subseteq X$ such that $C \cap A \subseteq B$? An element outside $A$ does no harm, and an element of $A$ must lie in $B$. So $C$ consists of the $x$ for which this is true: *if $x$ is in $A$, then $x$ is in $B$.* "If $A$, then $B$" is a best answer as well: it is the weakest condition that gives $B$ together with $A$.

::drills known

::live alg-closure/middle

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If a map cannot be undone, ask for the greatest $x$ with $f(x) \le y$.
- "$f(x) \le y$ exactly when $x \le g(y)$" says that $g(y)$ is this best answer. There is at most one such $g$.
- A map that respects the order and has a best answer for every $y$ respects suprema, the one of the empty set included. If the map starts at a complete lattice, the converse is true: take the supremum of all that is allowed.
- Rounding down, inverse images and "if, then" are best answers.
- The inverse image respects unions and intersections because it stands in the middle.
:::

:::write whole-proof proof | When there is a best answer, from memory
Let $L$ be a complete lattice, $Q$ an ordered set, and let $f : L \to Q$ turn suprema into suprema. Show that for each $y$ in $Q$ there is a greatest $x$ with $f(x) \le y$. Conclude that $f(x) \le y$ holds exactly when $x \le g(y)$, where $g(y)$ is this element.
+++ hint
First show that $f$ respects the order: if $x \le x'$, then $x'$ is the supremum of $\{x, x'\}$.
+++
If $x \le x'$, then $x'$ is the supremum of $\{x, x'\}$. So $f(x')$ is the supremum of $\{f(x), f(x')\}$, and $f(x) \le f(x')$.

Let $S$ be the set of all $x$ with $f(x) \le y$, and $s$ its supremum. It exists, also if $S$ is empty. Then $f(s)$ is the supremum of $f(S)$, and $y$ is an upper bound of $f(S)$. So $f(s) \le y$. Hence $s$ belongs to $S$ and is its greatest element. Put $g(y) = s$.

If $f(x) \le y$, then $x$ is in $S$, and $x \le g(y)$. If $x \le g(y)$, then $f(x) \le f(g(y)) \le y$.
:::

## Problems

:::write round-twice proof | Rounding twice
Let $m$ and $n$ be positive integers.

1. Show that $\Big\lfloor \frac{\lfloor y/m \rfloor}{n} \Big\rfloor = \Big\lfloor \frac{y}{mn} \Big\rfloor$ for all $y = 0, 1, 2, \dots$, without calculating with remainders.
2. For real numbers $r$ let $\lfloor r \rfloor$ be the greatest integer that is at most $r$. Show $\lfloor \frac{\lfloor r \rfloor}{n} \rfloor = \lfloor \frac{r}{n} \rfloor$ for all real $r$.
3. Let $\lceil r \rceil$ be the smallest integer that is at least $r$. To which map is $r \mapsto \lceil r \rceil$ an adjoint, and on which side?
+++ hint
To which map is $y \mapsto \lfloor y/m \rfloor$ the best answer? What happens if one does two such maps one after the other?
+++
1. For $x = 0, 1, 2, \dots$ each of the following holds exactly when the next one does: $x \le \lfloor \lfloor y/m \rfloor / n \rfloor$; $nx \le \lfloor y/m \rfloor$; $mnx \le y$; $x \le \lfloor y/(mn) \rfloor$. So below the two numbers stand exactly the same $x$, and the numbers are equal.
2. In the same way, for all integers $x$: $x \le \lfloor \lfloor r \rfloor / n \rfloor$ holds exactly when $nx \le \lfloor r \rfloor$, exactly when $nx \le r$ (since $nx$ is an integer), exactly when $x \le \lfloor r/n \rfloor$. So the two are equal.
3. Let $j$ send each integer to itself as a real number. Then $\lceil r \rceil \le z$ holds exactly when $r \le j(z)$, for integers $z$. So rounding up is the lower adjoint of $j$. Rounding down is its upper adjoint: $j(z) \le r$ holds exactly when $z \le \lfloor r \rfloor$. Here $j$ stands in the middle.
:::

:::write open-if proof | "If, then" with open sets
Call a subset $U$ of the real line $X = \mathbb{R}$ *open* if around each of its points it contains an interval of positive length with this point in the middle. (Whoever knows topological spaces may take any space for $X$ in parts 1 and 3.) Let $L$ be the set of the open subsets, ordered by inclusion. Fix an open set $A$.

1. Show that for each open $B$ there is a largest open set $C$ with $C \cap A \subseteq B$.
2. Take $B = \varnothing$, and call the answer $\neg A$. Find $\neg A$ and $\neg \neg A$ if $A$ is the line without the point $0$.
3. If one admits all subsets and not only open ones, $\neg A$ is the complement, and $\neg \neg A = A$ is always true. What is always true for open sets?
+++ hint
In $L$ the supremum of a family is its union. Does $C \mapsto C \cap A$ respect it?
+++
1. $L$ is a complete lattice, and suprema are unions, since unions of open sets are open. If $C$ is open, then $C \cap A$ is open too: around a common point each of the two sets contains an interval with this point in the middle, and the shorter one lies in both. So $f(C) = C \cap A$ is a map from $L$ to $L$. It respects unions: $\big(\bigcup C_i\big) \cap A = \bigcup (C_i \cap A)$. For the empty family both sides are empty. So there is a best answer, the union of all open $C$ with $C \cap A \subseteq B$.
2. $\neg A$ is the largest open set that has no point in common with $A$. For $A = \mathbb{R} \setminus \{0\}$ only the subsets of $\{0\}$ are possible, and of these only $\varnothing$ is open. So $\neg A = \varnothing$, and $\neg \neg A = \mathbb{R}$, which is more than $A$.
3. $A \subseteq \neg \neg A$. For $A$ is an open set that has no point in common with $\neg A$, and $\neg\neg A$ is the largest one. So if one reads $\neg$ as "not", then among open sets "not not $A$" need not give back $A$.
:::
