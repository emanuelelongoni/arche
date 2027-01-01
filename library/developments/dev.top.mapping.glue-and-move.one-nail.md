---
id: dev.top.mapping.glue-and-move.one-nail
title: May one glue first and move afterwards?
status: draft
commission: the reading "may-one-glue-first" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.glue-and-move.one-nail/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Hang an endless string on one nail, so that all the whole numbers $0, \pm 1, \pm 2, \dots$ of the string touch it. Between them hang [infinitely many loops][^nail]. As a space, a *bouquet* of infinitely many circles, this is the line with all whole numbers [glued to one point](/read/dev.top.built.quotient-map.the-superfluous-point) $p$. Call it $S$, and let $q$ be the map that sends each number to its point of $S$.

[^nail]: ![nail]
  A few of the loops. An open set around the nail contains a beginning and an end of each loop, and these pieces may be shorter and shorter from loop to loop. If the loops themselves became smaller and smaller in the plane, almost all of them would lie wholly inside each disc around the nail. Here none of them has to lie wholly inside an open set.

The string has a temperature that changes with time. Let $f(x, t)$ be the temperature at the place $x$ of the string at the moment $t$. Let it be continuous on the plane of all $(x, t)$, in place and time together. We call such a function a *film*. All whole numbers touch the same nail, so at each moment they have the same temperature. Therefore each point $s$ of $S$ has at each moment one temperature $F(s, t)$, with

$$F(q(x), t) = f(x, t).$$

At each single moment $F$ is continuous on $S$, since [a continuous map that takes the same value at glued points passes to the glued space](/read/dev.top.built.quotient-map.the-superfluous-point). But this speaks of single moments only.

:::write guess line | A film on the string, a film on the loops
Is $F$ continuous on $S$ in place and time together? If you doubt it, where would you look for trouble?
:::

## Infinitely many loops want a say

There can be trouble only at the nail. Everywhere else $S$ looks like a piece of the line. So take the point $p$ and a moment $t_0$, and let a small error $\varepsilon$ be given. We need an open set $V$ around $p$ and a span of time around $t_0$, such that $F$ stays within $\varepsilon$ of $F(p, t_0)$ on $V$ during the whole span.

Near the number $n$ one loop ends and the next one begins. We give both pieces the same width and speak of the place $n$. Each whole number $n$ is willing to help. As $f$ is continuous at $(n, t_0)$, there are a width $\delta_n > 0$ and a duration $r_n > 0$, such that $f(x, t)$ stays within the error if $|x - n| < \delta_n$ and $|t - t_0| < r_n$. The widths are no problem at all. An open set around $p$ may be as narrow as it likes near each whole number, so take all the widths $\delta_n$ as they come. *But the durations are a problem.* The span of time must be one for all the loops. If the numbers $r_n$ come closer and closer to $0$, no span remains.

:::pause no
Can one save the plan by taking the span with the length $r = \min(r_0, r_1, r_{-1}, r_2, \dots)$?
+++
Not like this. Infinitely many positive numbers need not have a smallest one, and nothing may be left below all of them except $0$, as for $1, \frac12, \frac13, \dots$ With finitely many loops the plan works.
:::

One could now look for better durations. There is a way that needs none.

## The same film from the side

So far we have cut the film into moments. Each moment gives a function of the place. [Cut it the other way][^sides]. Stand at the place $x$, and write down the temperature there for all times. This is the *history* of $x$, the function

$$h_x : \mathbb R \to \mathbb R, \qquad h_x(t) = f(x, t).$$

[^sides]: ![sides]
  A film on the string. The horizontal cut is one moment, the vertical cut is the history of one place. The histories of $0$, $1$ and $2$ are the same function.

The histories live in the set $C(\mathbb R, \mathbb R)$ of all continuous functions of time. On this set there is [exactly one right topology](/read/dev.top.mapping.wishes.turning-line). In it a family of functions, with any space of parameters, depends continuously on the parameter if and only if it is a film. Near means here: nearly the same during a long time. Usually time is the parameter. *But nothing forbids us to take the place as the parameter and the moments as places.* Then $f$ is a film with the parameter $x$, and it says that $h_x$ depends continuously on $x$.

:::pause
Which places of the string have the same history as the place $0$, whatever the film is? And what does this give for $S$?
+++
All whole numbers, and no other place. At each moment the whole numbers have the temperature of the nail. The film $f(x, t) = \sin^2(\pi x)$ is $0$ at all of them and positive everywhere else, so no other place must have this history. Hence $x \mapsto h_x$ is a continuous map on the line that takes the same value at glued points. It passes to the glued space. There is a continuous map $k : S \to C(\mathbb R, \mathbb R)$ with $k(q(x)) = h_x$.
:::

The map $k$ sends each point $s$ of $S$ to its history $t \mapsto F(s, t)$, and it is continuous. Now use the right topology a second time, in the other direction. A continuous family of functions of time is a film. So $F(s, t)$ is continuous in $s$ and $t$ together. *That is the whole proof.* The nail was never mentioned, and no $\varepsilon$ was needed.

:::recall guess
$F$ is continuous. The only place where one could doubt it is the nail, where infinitely many loops have to agree on one span of time.
:::

What did we use? Of the string and its gluing only that maps pass to the glued space. Of the temperatures nothing. Of time we used that there is a right topology on the functions of time. This is so if time is a *locally compact Hausdorff* space, which means that different moments can be kept apart by open sets, and each moment has a *compact neighbourhood*, a compact set that contains an open set around it. The line has this property, and so has every interval.

:::atom top.mapping.glue-and-move | Gluing first and moving afterwards
Let $q : X \to S$ be a quotient map and $T$ a locally compact Hausdorff space. If $F$ is a function on $S \times T$ with values in any space, and $F(q(x), t)$ is continuous on $X \times T$, then $F$ is continuous. In other words, $(x, t) \mapsto (q(x), t)$ is again a quotient map.
:::

The theorem goes back to J. H. C. Whitehead. For its second sentence one needs only [a target with two points][^two].

[^two]: Let $V$ be a set in $S \times T$, and suppose that the points of $X \times T$ behind it form an open set. Let $F$ be $1$ on $V$ and $0$ elsewhere. In the space with the points $0$ and $1$ in which all sets but $\lbrace 0 \rbrace$ are open, a function is continuous if and only if the set where it is $1$ is open. So the first sentence says that $V$ is open.

:::pause
We have not found durations, but now we know that they exist. Find them. For a given $\varepsilon$, how do you choose one span of time that serves all loops?
+++
First listen to the nail alone. Its temperature is continuous in time, so there is an $r > 0$ such that the nail changes by less than $\frac\varepsilon2$ for $|t - t_0| \le r$. Now the span is fixed, and it is compact, since the end points belong to it. So for each $n$ there is one width $\delta_n$, such that during the *whole* span the place $x$ differs by less than $\frac\varepsilon2$ from the nail if $|x - n| < \delta_n$. This is [what finitely many neighbourhoods do for a compact set](/read/dev.top.mapping.compact-films.bright-ridge). The span comes first, and the widths afterwards.
:::

::drills glue-and-move

## Time with holes

In the last answer the compact span did the work. What if time has no compact spans? Let only fractions be moments, $T = \mathbb Q$. Then the general proof is silent, because [on functions on the fractions there is no right topology](/read/dev.top.mapping.locally-compact.tents-over-holes). Does the theorem fail as well?

We need durations $r_n$ that shrink. So let the string near the number $n$ be calm for a time that is the shorter the greater $n$ is. The moments $\sqrt2, \frac{\sqrt2}2, \frac{\sqrt2}3, \dots$ tend to $0$, and none of them is a fraction. *At the place $n$ something may go wrong at the moment $\frac{\sqrt2}n$, since that moment never comes.* For $n \ge 1$ and $|u| \le \frac12$ let

$$f(n + u, \, t) = (1 - 2|u|) \cdot \frac{|u|}{|u| + \bigl| t - \frac{\sqrt2}n \bigr|},$$

and let $f(x, t) = 0$ for all $x \le \frac12$. The denominator is never $0$, for $t$ is a fraction. Halfway between two whole numbers both formulas give $0$. So $f$ is continuous for all real $x$ and all fractions $t$. At all whole numbers it is $0$ at all moments. So the nail always has the temperature $0$, and $f$ gives a function $F$ on $S \times \mathbb Q$.

But first fix a place $n + u$ with a small $u \ne 0$. Then choose a fraction $t$ so close to the missing moment that $\bigl| t - \frac{\sqrt2}n \bigr|$ is small even compared with $|u|$. The last factor is then close to $1$, and the temperature is close to $1 - 2|u|$. Name a neighbourhood of the nail and the moment $0$.

::live top-mapping/nail

You always lose. A neighbourhood contains a span $|t| < r$ and a width $\delta_n > 0$ for each $n$. The answer first takes a whole number $n \ge 1$ with $\frac{\sqrt2}n < r$. Then it takes a place $n + u$ inside your width, with $0 < u < \frac14$, and at last a fraction $t$ with $|t| < r$, so close to $\frac{\sqrt2}n$ that the temperature is greater than $\frac12$. In the same order we saw that [there is no right topology on the functions on the fractions](/read/dev.top.mapping.locally-compact.tents-over-holes). The neighbourhood is named first, with an $r > 0$ such that all fractions between $-r$ and $r$ are among its moments. Then $n$ is chosen, such that the missing number $\frac{\sqrt2}n$ lies in this real interval. Only the fraction near it, which is chosen last, is a moment. So $F$ is not continuous at $(p, 0)$, though $F(q(x), t)$ is continuous on $\mathbb R \times \mathbb Q$. So the following claim is false.

:::atom top.mapping.false-glue-and-move | May one always glue first?
Let $q : X \to S$ be a quotient map and $T$ a topological space. Then $(x, t) \mapsto (q(x), t)$ is a quotient map from $X \times T$ to $S \times T$. *This is false*, for example for the string on the nail and the fractions as moments.
:::

:::pause no
Can the same formula do harm if all real numbers are moments, with some temperature written in at the places $n$ and the moments $\frac{\sqrt2}n$?
+++
No. At the missing moment the formula gives $1 - 2|u|$ beside the place $n$, and so nearly $1$. But at the place $n$ itself the nail has the temperature $0$ just before and just after it. No value at this one point makes the function continuous. So $f$ is not a film any more, and the theorem says nothing about it.
:::

The histories still make sense, now in $C(\mathbb Q, \mathbb R)$ with [the compact-open topology][^open]. Every film passes there too, so $s \mapsto k_s$ is a continuous family of functions of time. *And here it is not a film.* We have known that such families must exist on the fractions. This one is quite explicit.

[^open]: In it each neighbourhood of a function $g$ contains a basic one. This consists of all functions that satisfy finitely many conditions of the form: this compact set of moments goes into that open set of temperatures. During a compact set of moments each loop is calm close enough to the nail.

::drills holes-in-time

## What it is good for

To deform a glued space, one deforms the old space in such a way that glued points stay glued. *Then one need not look at the glued space at all.* Take infinitely many [spokes][^spokes], copies of $[0, 1]$ with the numbers $n = 1, 2, 3, \dots$, and glue all their ends $0$ to one hub. Let $q$ be the map to this glued space. Let the point $x$ of each spoke be at $(1 - t)x$ at the moment $t$. The end $0$ stays at $0$ all the time. So the following is a film into the glued space with all its spokes, and it takes the same value at glued points:

$$\bigl( (n, x), \, t \bigr) \; \longmapsto \; q \bigl( n, \, (1 - t)x \bigr).$$

By the theorem it is a film on the glued space. In one unit of time the wheel shrinks into its hub.

[^spokes]: ![spokes]
  Infinitely many spokes at one hub, drawn as far as there is room. In the glued space an open set around the hub may have its own width on each spoke, which no picture in the plane can show. The hub has no compact neighbourhood, but this does not matter. We use that time is a locally compact Hausdorff space, and we ask nothing of this kind of the wheel.

[The hub has no compact neighbourhood][^hub], and [no distance gives this topology][^nodistance]. Still nothing had to be computed. This is one reason to take the time of a deformation from $[0, 1]$, and it is how one deforms spaces that are put together from infinitely many discs of all dimensions, glued along their rims (*cell complexes*). A deformation with a time from $[0, 1]$ is called a *homotopy*.

[^hub]: In a neighbourhood $K$ of the hub choose on each spoke a point other than the hub. Every set of chosen points is closed in the wheel, since it has at most one point on each spoke. So for each $n$ the wheel without all chosen points except that on the spoke $n$ is open. These sets cover $K$, but finitely many of them contain only finitely many of the chosen points.

[^nodistance]: Suppose that a distance does. On the spoke number $n$ take a point $x_n \ne 0$ whose distance from the hub is less than $\frac1n$. These points tend to the hub. But the set of all points of the wheel except the $x_n$ is open, since it is open on each spoke, and it contains the hub.

The theorem can also be used twice. The torus is the product of two circles, and a circle is an interval with its ends glued. Glue in one direction, and then in the other. You will do this in the last problem.

## Two ways to freeze

We have cut a film in two ways, by moments and by places. Let us put this into one general statement. Let $X$, $Z$ and $Y$ be spaces, and let $g$ be a continuous map from $X \times Z$ to $Y$. Give $C(X, Y)$ the compact-open topology. Freeze $z$. Then a map $x \mapsto g(x, z)$ remains, an element of $C(X, Y)$, and it depends continuously on $z$. So $g$ gives an element of $C(Z, C(X, Y))$. If $X$ is a locally compact Hausdorff space, each element comes from exactly one $g$. That is [the exponential law](/read/dev.top.mapping.wishes.turning-line), $y^{xz} = (y^x)^z$. So far it compares two *sets* of continuous maps, $C(X \times Z, Y)$ and $C(Z, C(X, Y))$.

But both of these are spaces too, if we give them the compact-open topology as well. Two films $g$ can be near each other, and the two families of maps that belong to them, with parameters in $Z$, can be near each other. *Is it the same nearness?* For $Z = [0, 1]$ these families are paths in a space of maps. To compare compact sets and open sets on both sides is a long exercise, since on the right-hand side the open sets are themselves made of maps. There is a shorter way. A right topology is known as soon as one knows which families are continuous. So let us ask for the families on both sides.

Let $W$ be any space of parameters, and suppose that $X$ and $Z$ are locally compact Hausdorff spaces. Then $X \times Z$ is one too, since a product of two compact neighbourhoods is a compact neighbourhood. So all the topologies here are right.

- A family of elements of $C(X \times Z, Y)$ with the parameter $w$ is continuous if and only if its value is continuous in $(x, z)$ and $w$ together.
- A family of elements of $C(Z, C(X, Y))$ is continuous if and only if the element of $C(X, Y)$ is continuous in $z$ and $w$ together. This is a family with the parameter $(z, w)$, and it is continuous if and only if the value is continuous in $x$ and $(z, w)$ together.

Both times the condition is that $Y$ receives a continuous map of the three variables $x$, $z$, $w$. *So the two spaces have the same continuous families.*

:::pause
How does it follow that the two spaces are homeomorphic? Which families do you choose?
+++
Take as the space of parameters the set $C(X \times Z, Y)$ itself, and the family that sends each $g$ to $g$. It is continuous. So it is also continuous on the other side, and there it is the map from $C(X \times Z, Y)$ to $C(Z, C(X, Y))$ that we study. Then take $C(Z, C(X, Y))$ as the space of parameters in the same way. This gives the inverse map.
:::

:::atom top.mapping.exponential-homeomorphism | Freezing one variable or the other
Let $X$ and $Z$ be locally compact Hausdorff spaces and $Y$ any space. Send $g$ to the family that belongs to $z$ the map $x \mapsto g(x, z)$. This is a homeomorphism from $C(X \times Z, Y)$ to $C(Z, C(X, Y))$, for the compact-open topologies.
:::

For $X = Z = [0, 1]$ a path in the space of paths is the same as a map on the square, and paths of paths are near each other exactly if the maps on the square are. One may also exchange the roles of $X$ and $Z$. For the map $(z, x) \mapsto (x, z)$ is a homeomorphism from $Z \times X$ to $X \times Z$, so it gives one from $C(X \times Z, Y)$ to $C(Z \times X, Y)$. Now use the theorem on both sides. So $C(Z, C(X, Y))$ and $C(X, C(Z, Y))$ are homeomorphic too. In the proof for the string we made the same exchange for one single film, and there the old space could be arbitrary.

::drills two-ways

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A film has two kinds of cuts, the moments and the histories. If one is hard to glue, try the other.
- If a film has at each moment the same value at glued points, these have the same history. Then the film passes to the glued space, if time is a locally compact Hausdorff space.
- To deform a glued space, deform the old one and keep glued points together.
- If time has holes, the theorem can fail. Infinitely many loops then need spans of time that shrink to nothing.
- Spaces of maps can be compared by their continuous families. In this way $C(X \times Z, Y)$ and $C(Z, C(X, Y))$ are homeomorphic for locally compact Hausdorff spaces $X$ and $Z$.
:::

## Problems

:::write memory proof | From memory
Let $q : X \to S$ be a quotient map, let $T$ be a locally compact Hausdorff space, and let $F$ be a function on $S \times T$ with values in a space $Y$. Suppose that $F(q(x), t)$ is continuous on $X \times T$. Prove that $F$ is continuous. Say at each step which half of the right topology you use.
+++ hint
In which space of maps do the histories live?
+++
For $x$ in $X$ let $h_x$ be the map $t \mapsto F(q(x), t)$ from $T$ to $Y$. It is continuous. Give $C(T, Y)$ the compact-open topology. The map $(t, x) \mapsto F(q(x), t)$ is a film with the parameter $x$. *Every film passes*, so $x \mapsto h_x$ is continuous. If $q(x) = q(x')$, then $h_x = h_{x'}$. So there is a map $k : S \to C(T, Y)$ with $k \circ q = h$, and it is continuous because $q$ is a quotient map. As $q$ is surjective, $k_s(t) = F(s, t)$ for all $s$ and $t$. Since $T$ is a locally compact Hausdorff space, *only films pass*. So the continuous family $k$ is a film, and $F$ is continuous.
:::

:::write open-gluing proof | A clock at any time
A map is *open* if it sends open sets to open sets. Let $q : X \to S$ be continuous, surjective and open. Show that $(x, t) \mapsto (q(x), t)$ is a quotient map from $X \times T$ to $S \times T$ for *every* space $T$. Now let $q$ wind the line around the circle, so that $x$ and $x + 1$ are glued. Does a film on the line whose moments are the fractions, with $f(x + 1, t) = f(x, t)$, give a film on the circle? And why does this not contradict the string on the nail?
+++ hint
It is enough to look at the products of an open set of $X$ and an open set of $T$.
+++
Let $V$ be a set in $S \times T$, and let the points behind it form an open set $O$. Let $(s, t)$ be in $V$, and choose $x$ with $q(x) = s$. Then $(x, t)$ is in $O$. So there are open sets $A$ around $x$ and $B$ around $t$ with $A \times B \subseteq O$. The set $q(A) \times B$ is open, since $q$ is open. It contains $(s, t)$ and lies in $V$. So $V$ is open. The map is continuous and surjective, so it is a quotient map.

The map to the circle is open. If $A$ is an open set of the line, the points behind $q(A)$ form the union of all shifts $A + n$ by whole numbers, and this is open. So the film on the line gives a film on the circle, also with fractions as moments. The map to the string on the nail is not open. Take the open interval of all $x$ with $-\frac12 < x < \frac12$. The points behind its image are this interval and all whole numbers, and this set is not open, for it contains $1$ but no other number near $1$. On the circle one width around $x$ serves for all the copies $x + n$, and the loops on the nail are free to have their own.
:::

:::write torus proof | Glue twice
Let $q : X \to S$ and $q' : X' \to S'$ be quotient maps. Suppose that $X'$ and $S$ are locally compact Hausdorff spaces. Show that $(x, x') \mapsto (q(x), q'(x'))$ is a quotient map from $X \times X'$ to $S \times S'$. What does it say if both maps glue the ends of $[0, 1]$? Then show that it can fail if $S$ is not locally compact and $X'$ is not either.
+++ hint
Do one gluing after the other. In which space do you stand in between?
+++ hint
For the last part one of the two maps may glue nothing at all.
+++
Go in two steps, from $X \times X'$ to $S \times X'$ by $(x, x') \mapsto (q(x), x')$, and then to $S \times S'$ by $(s, x') \mapsto (s, q'(x'))$. In the first step $X'$ plays the part of time, and it is a locally compact Hausdorff space. In the second step $S$ does. So both steps are quotient maps by the theorem, and [the composite of two quotient maps is one](/atom/top.built.quotient-map).

If both maps glue the ends of $[0, 1]$, then $S = S'$ is a circle, and all the spaces are compact Hausdorff spaces. So the product of two circles is the square with both pairs of opposite sides glued, which is the torus.

For the last part let $q$ be the map from the line to the string on the nail, and let $q'$ be the map from $\mathbb Q$ to itself that moves nothing. Then the product is $(x, t) \mapsto (q(x), t)$ on $\mathbb R \times \mathbb Q$, and it is not a quotient map. No fraction has a compact neighbourhood in $\mathbb Q$. The nail has none in $S$ either. Let $K$ be a set that contains an open set $V$ around $p$, and choose in $V$ on each loop number $n$ a point $x_n$ other than the nail. The points behind any set of points $x_n$ form a closed set of the line, since each loop contains at most one of them. So all sets of points $x_n$ are closed in $S$. Then the sets $S \setminus \lbrace x_m : m \ne n \rbrace$ are open and cover $K$, but each of them contains only one of the points $x_n$. So finitely many of them do not cover $K$, and $K$ is not compact.
:::
