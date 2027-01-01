---
id: dev.top.mapping.wishes.turning-line
title: Is there one right way to say that maps are close?
status: draft
commission: the reading "which-topology-do-maps-deserve" of the inquiry "function-spaces" in docs/proposals/levels
mathematics: dev.top.mapping.wishes.turning-line/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Turn the line $y = tx$ slowly into the horizontal, $t \to 0$. Nobody would call this a jump. The value $tx$ is continuous in the place $x$ and the time $t$ together, so this is [a film](/read/dev.top.mapping.compact-films.bright-ridge).

And yet, for $t \ne s$ the difference between $tx$ and $sx$ is somewhere on the line as large as one likes. Let us measure the distance of two functions on the line by the least upper bound of the numbers $\min(1, |f(x) - g(x)|)$ for all $x$. Then any two different pictures have the distance $1$. *Measured everywhere at once, the turning line would jump at every moment.* To look at each place alone was too generous, because it overlooks a flash. Here the difference over the whole line is too strict.

:::write guess line | Near the horizontal
You have to say which functions on the line are near the function $0$, so that the turning line gets near it, but a flash does not. What would you prescribe?
:::

## What would be right?

Let $X$ and $Y$ be topological spaces, and let $C(X, Y)$ be the set of all continuous maps from $X$ to $Y$. A *film* with the parameters $Z$ is a continuous map $f$ from $X \times Z$ to $Y$. Its picture at $z$ is the map $f_z$ in $C(X, Y)$.

A topology on $C(X, Y)$ decides which families $z \mapsto f_z$ are continuous. These should be exactly the films, whatever the space $Z$ is. This consists of two demands.

- *It lets every film pass:* if $f$ is a film, then $z \mapsto f_z$ is continuous.
- *It lets only films pass:* if $z \mapsto f_z$ is continuous, then $f$ is a film.

We call a topology *right* if it does both. One might think that with many open sets one is on the safe side. But call *every* set of maps open. Then the set that contains only the function $0$ is open, and the turning line belongs to it at one single time. So this film does not pass. With few open sets, on the other hand, too much passes. The two demands pull [in opposite directions][^row].

[^row]: ![row]
  Four topologies for the real functions on the line, each with more open sets than the one before. The first lets a flash pass. The last two stop the turning line. The third belongs to the distance $\sup_x \min(1, |f(x) - g(x)|)$. The fourth has still more open sets, for the constants $1, \frac12, \frac13, \dots$ tend to $0$ in the third and not in the fourth.

:::pause
Which of the two demands does a topology keep if one takes some of its open sets away? Which if one adds some?
+++
A map *into* a space is continuous if the preimages of the open sets are open. With fewer open sets it is easier to be continuous. So with fewer open sets every film still passes, and with more open sets still only films pass.
:::

## At most one

If two people each find a right topology, have they found the same? To compare the two topologies we may use any space of parameters.

*Not every space of parameters is good enough.* Suppose that we allow only times from $0$ to $1$. Let $X$ be a single point and $Y$ the space of the fractions. A map from $X$ to $Y$ is just a fraction. A film over $[0, 1]$ is a continuous motion on the fractions, and it has to stand still. For if it took two different values, it would take every number between them, by the intermediate value theorem on the line, and some of these are not fractions. So for its usual topology the space of the fractions is right for times, and it is also right if we call every set of fractions open. Time does not see the difference.

Which space of parameters knows most about $C(X, Y)$? *It is $C(X, Y)$ itself.* As the parameter take the map $f$, and as the picture at the parameter $f$ take $f$. The value of this universal family at the place $x$ and the parameter $f$ is $f(x)$. The map $(x, f) \mapsto f(x)$ is called the *evaluation*. Whether it is continuous, and so a film, depends on the topology that we give to $C(X, Y)$.

:::atom top.mapping.one-topology | At most one topology is right
Let $X$ and $Y$ be topological spaces.

(a) A topology on $C(X, Y)$ lets only films pass if and only if the evaluation $(x, f) \mapsto f(x)$ is continuous on $X \times C(X, Y)$.

(b) If the topology $\mathcal S$ lets every film pass and the topology $\mathcal T$ lets only films pass, then each set that is open for $\mathcal S$ is open for $\mathcal T$.

(c) So at most one topology on $C(X, Y)$ is right.
:::

For (a), let a topology let only films pass. The family $f \mapsto f$ is continuous, so its film is continuous, and this is the evaluation. Conversely, let the evaluation be continuous, and let $z \mapsto f_z$ be continuous. Then $(x, z) \mapsto (x, f_z) \mapsto f_z(x)$ is continuous, step by step. So it is a film.

:::pause
Now prove (b). Which film will you send through $\mathcal S$?
+++
Take $Z = C(X, Y)$ with the topology $\mathcal T$. By (a) the evaluation is a film with these parameters, and its picture at $f$ is $f$. The topology $\mathcal S$ lets it pass. So $f \mapsto f$ is continuous from $C(X, Y)$ with $\mathcal T$ to $C(X, Y)$ with $\mathcal S$. This says that every set that is open for $\mathcal S$ is open for $\mathcal T$. If both topologies are right, one can exchange their roles, and this gives (c).
:::

The [product topology](/read/dev.top.built.initial.every-open-set-has-a-price) was singled out in the same way, by the maps into it, and there too the space was tested on itself.

::drills right-or-not

## Which sets must be open?

We do not yet know whether there is a right topology on the functions on the line. But we can find sets that must be open in it. Ask a picture a question with the answer yes or no, for example: "Does your graph over $[1, 2]$ lie below the height $1$?" More generally let $K$ be a set of places and $U$ an open set of values. The map $f$ *grants the wish* $(K, U)$ if $f(K) \subseteq U$, that is, if $f(x) \in U$ for all $x \in K$. For which parameters $z$ does the picture $f_z$ of a film grant it?

::live top-mapping/wishes

If $K$ is compact, *a yes stays a yes for a while*. For let $f_{z_0}(K) \subseteq U$. The set of all $(x, z)$ with $f_z(x) \in U$ is open and contains $K \times \lbrace z_0 \rbrace$. By [the tube lemma](/read/dev.top.tube.projection.light-from-above) it contains $K \times W$ for an open set $W$ around $z_0$. So the parameters whose pictures grant the wish form an open set. For the wish that the whole line goes to $(-1, 1)$ this fails: the turning line grants it only at the time $0$.

Now take a topology that lets only films pass. For it the evaluation is a film, so we may apply this to the evaluation. *In every topology that lets only films pass, the set of all $f$ with $f(K) \subseteq U$ is open*, for all compact $K$ and all open $U$. So we have no choice. These sets have to be open. Let us take them, and no more than they force. The open sets are then [the unions of finite intersections](/read/dev.top.nearness.base-criterion.a-few-sets) of such sets. This is the *compact-open topology*.

:::atom top.mapping.wishes | The topology of the wishes
Let $X$ and $Y$ be topological spaces.

(a) The compact-open topology on $C(X, Y)$ lets every film pass.

(b) Its open sets are open in every topology that lets only films pass.

(c) If $X$ is a Hausdorff space in which each point has a compact neighbourhood, the compact-open topology is right, and it is the only right one.
:::

We have just proved (a) and (b). For (a), the preimage of each of the generating sets is open, and for a continuous map this is enough.

:::recall guess
First fix finitely many wishes with compact sets of places, all granted by $0$. The functions that grant all of them form a neighbourhood of $0$, and each neighbourhood of $0$ contains one of this kind. An example is the single wish that $[-5, 5]$ goes to $(-\frac1{10}, \frac1{10})$. The turning line grants it for $|t| < \frac1{50}$. A flash that runs to a place $x_0$ is seen in each compact neighbourhood of $x_0$ at times as late as one likes. So there is no moment from which on it grants the wish that this neighbourhood stays low.
:::

## Are the wishes enough?

What is left is (c), that only films pass. By the first theorem we have to show that the evaluation is continuous. Let $f(x)$ lie in an open set $U$. We need an open set of places around $x$ and a wish that $f$ grants, such that for all these places and all maps that grant the wish the value lies in $U$.

The set $f^{-1}(U)$ of all places that $f$ sends to $U$ is open and contains $x$. Suppose that inside it there is an open set $V$ around $x$ [whose closure $K$ is compact and still lies in $f^{-1}(U)$][^inside]. Then $f$ grants the wish $(K, U)$. If $h$ grants it too and $y$ is in $V$, then $h(y) \in U$. That is all.

[^inside]: ![inside]
  The place $x$, the open set $V$ around it, and its closure $K$, inside the open set of all places that $f$ sends to $U$.

So does each point have such a small compact neighbourhood? We only know that it has *some* compact neighbourhood, and that may be large.

:::atom top.family.shrink | Compact neighbourhoods may be chosen small
Let $X$ be a Hausdorff space in which each point has a compact neighbourhood. For each point $x$ of an open set $O$ there is an open set $V$ around $x$ whose closure is compact and lies in $O$.
:::

:::pause
Prove it by means of [one new point](/read/dev.top.finite.new-point.over-the-top). The space $X^* = X \cup \lbrace \infty \rbrace$ is a compact Hausdorff space, and $O$ is open in it. What can you say about the complement of $O$ in $X^*$?
+++
It is closed in a compact space, so it is compact, and it does not contain $x$. In a Hausdorff space [a point and a compact set can be separated](/read/dev.top.separation.compact.enough-opens): there are disjoint open sets $V$ around $x$ and $V'$ around the complement of $O$. The closure of $V$ in $X^*$ does not meet $V'$, so it lies in $O$. It is closed in $X^*$, so it is compact. *The new point has kept $V$ from being too large.*
:::

With this lemma (c) is proved. Spaces in which each point has a compact neighbourhood are called *locally compact*. The line is locally compact, and so is each space $\mathbb R^n$. So for functions on them there is exactly one right topology. For functions on some other spaces [there is none](/read/dev.top.mapping.locally-compact.tents-over-holes).

## The same with a distance

If the values have a distance $d$, wishes can be said more simply. Prescribe a compact set $K$ of places and an error $\varepsilon > 0$. Near $f$ are the maps $g$ with $d(g(x), f(x)) < \varepsilon$ for all $x \in K$.

:::atom top.mapping.uniform-on-compacts | Near on compact sets
Let $X$ be a topological space, and let $Y$ be a metric space.

(a) For each compact $K$ in $X$ and each $\varepsilon > 0$ the maps that differ from $f$ by less than $\varepsilon$ everywhere on $K$ form a neighbourhood of $f$ in the compact-open topology, and each neighbourhood of $f$ contains one of this kind.

(b) A sequence of maps converges to $f$ if and only if on each compact subset of $X$ it converges uniformly to $f$.

(c) If $X$ is compact and not empty, the topology is that of the greatest distance.
:::

*One wish contains an error.* Let $f(K) \subseteq U$. If nothing lies outside of $U$, or if $K$ is empty, every $\varepsilon$ will do. Otherwise the distance from the closed set outside of $U$ is a continuous function, and it is positive on the compact set $f(K)$. So it has a least value $\varepsilon > 0$ there. A map that differs from $f$ by less than $\varepsilon$ on $K$ grants the wish too. For finitely many wishes, but at least one, take the union of the sets $K$ and the smallest $\varepsilon$. If there is no wish at all, take the empty set and any $\varepsilon$.

:::pause
Conversely, an error contains finitely many wishes. Let $K$ and $\varepsilon$ be given. How do you find wishes that $f$ grants, and that force $g$ to stay within the error $\varepsilon$ on all of $K$?
+++
Cover $K$ by finitely many compact sets on each of which $f$ hardly moves. They may overlap. The set $f(K)$ is compact, so finitely many open balls with the radius $\frac\varepsilon4$ around points $f(p_1), \dots, f(p_m)$ with $p_i \in K$ cover it. Let $K_i$ consist of the points of $K$ that $f$ sends to the *closed* ball with the radius $\frac\varepsilon4$ around $f(p_i)$. It is closed in $K$, so it is compact. Wish that $K_i$ goes into the open ball $U_i$ with the radius $\frac\varepsilon2$ around $f(p_i)$. The map $f$ grants these wishes. If $g$ grants them and $x$ is in $K_i$, then $g(x)$ and $f(x)$ are less than $\frac\varepsilon2$ and at most $\frac\varepsilon4$ away from $f(p_i)$. So their distance is less than $\varepsilon$.
:::

For the turning line and $K = [-r, r]$ the greatest difference between $tx$ and $sx$ is $|t - s| \, r$. So it passes at each moment, as it should.

::drills on-compact-sets

## Continuous without a single compact set

Move the graph of a function $f$ on the line to the left by $s$. The result is the function $x \mapsto f(x + s)$. Does it depend continuously on $f$ and $s$ together? One could now choose compact sets and errors. *But one need not look inside the topology at all.* As the parameter take the pair $(f, s)$. The value at the place $x$ is $f(x + s)$. This is the evaluation of $f$ at $x + s$, and it is continuous in $x$, $f$ and $s$ together, since the evaluation is continuous for the locally compact Hausdorff space $\mathbb R$. So we have a film, and the right topology lets each film pass. This is the proof.

*For the compact-open topology, a map into a space of maps is continuous if it is the family of a film.* The same holds for every topology that lets every film pass. With all sets open it can fail, as the turning line shows. The converse needs a topology that lets only films pass. If the topology is right, for example the compact-open topology for a locally compact Hausdorff space $X$, the films on $X \times Z$ and the continuous maps from $Z$ to $C(X, Y)$ correspond to each other one to one. This is called the *exponential law*, because of $y^{xz} = (y^x)^z$. With it one can [pass a film to a glued space](/read/dev.top.mapping.glue-and-move.one-nail).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A topology on a set of maps is right if the continuous families are exactly the films, for all spaces of parameters.
- At most one topology is right. To see this, take the set of maps as its own space of parameters. If only films pass, the evaluation is a film.
- A film grants the wish "this compact set goes into this open set" for an open set of parameters. The compact-open topology is generated by these wishes.
- On a locally compact Hausdorff space it is right. For values in a metric space it means uniform convergence on each compact set.
- To prove that a map into a space of maps with the compact-open topology is continuous, look for a film.
:::

## Problems

:::write memory proof | From memory
Let $X$ and $Y$ be topological spaces. Prove that there is at most one topology on $C(X, Y)$ for which the continuous maps from $Z$ to $C(X, Y)$ are exactly the families $z \mapsto f_z$ of films, for all spaces $Z$. Then say where your proof would break down if only $Z = [0, 1]$ were allowed.
+++ hint
Which film has every map as one of its pictures?
+++
Let $\mathcal S$ and $\mathcal T$ be two such topologies. Take $Z = C(X, Y)$ with $\mathcal T$. The identity from $Z$ to $C(X, Y)$ with $\mathcal T$ is continuous, so by the assumption on $\mathcal T$ it belongs to a film, namely $(x, f) \mapsto f(x)$ on $X \times Z$. By the assumption on $\mathcal S$ the family of this film is continuous as a map from $Z$ to $C(X, Y)$ with $\mathcal S$. This family is again $f \mapsto f$. So each open set of $\mathcal S$ is open for $\mathcal T$. With the roles exchanged we get equality.

The proof uses the set of maps as the space of parameters. With $[0, 1]$ alone it cannot begin.
:::

:::write composition proof | One after the other
Let $X$ and $Y$ be locally compact Hausdorff spaces, and let $W$ be any space. All sets of maps have the compact-open topology.

(a) Show that $(f, g) \mapsto g \circ f$ is a continuous map from $C(X, Y) \times C(Y, W)$ to $C(X, W)$. Do not mention a compact set.

(b) Let $f_n \to f$ in $C(\mathbb R, \mathbb R)$, and let $x_n \to x$. Show that $f_n(x_n) \to f(x)$.
+++ hint
Which film has the picture $g \circ f$ at the parameter $(f, g)$?
+++
(a) The evaluations $(x, f) \mapsto f(x)$ and $(y, g) \mapsto g(y)$ are continuous, since $X$ and $Y$ are locally compact Hausdorff spaces. So $(x, f, g) \mapsto (f(x), g) \mapsto g(f(x))$ is continuous. This is a film on $X$ with the parameters $(f, g)$, and its picture at $(f, g)$ is $g \circ f$. The compact-open topology on $C(X, W)$ lets every film pass. So the family $(f, g) \mapsto g \circ f$ is continuous.

(b) The evaluation is continuous on $\mathbb R \times C(\mathbb R, \mathbb R)$, and $(x_n, f_n) \to (x, f)$. So the values converge. This property of a sequence is called *continuous convergence*.
:::

:::write distance proof | A distance, but no norm
On $C(\mathbb R, \mathbb R)$ let
$$\rho(f, g) = \sum_{n \ge 1} 2^{-n} \min \Bigl( 1, \; \max_{|x| \le n} |f(x) - g(x)| \Bigr).$$

(a) Show that $\rho$ is a distance and that it gives the compact-open topology.

(b) Show that no norm on the vector space $C(\mathbb R, \mathbb R)$ gives this topology.
+++ hint
In (a), a compact set of numbers lies in some $[-n, n]$. How large can the sum of the later terms be?
+++ hint
In (b), let the open unit ball of the norm contain all functions that are small on $[-r, r]$. Some of these are as large as you like elsewhere.
+++
(a) Each term is symmetric and satisfies the triangle inequality, so the sum does. If $\rho(f, g) = 0$, then $f = g$ on each $[-n, n]$, so $f = g$.

Let $K \subseteq [-n, n]$ be compact and $0 < \varepsilon < 1$. If $\rho(f, g) < 2^{-n} \varepsilon$, the $n$th term shows that $|f - g| < \varepsilon$ on $[-n, n]$, and so on $K$. Conversely let $\varepsilon > 0$, and choose $n$ with $2^{-n} < \frac\varepsilon2$. If $|f - g| < \frac\varepsilon2$ on $[-n, n]$, the first $n$ terms have a sum less than $\frac\varepsilon2$, and all later terms together have at most the sum $2^{-n} < \frac\varepsilon2$. So $\rho(f, g) < \varepsilon$. Hence the balls of $\rho$ and the neighbourhoods "error $\varepsilon$ on $K$" contain each other.

(b) Suppose that a norm gives this topology. Its open unit ball is a neighbourhood of $0$. So there are $r$ and $\varepsilon > 0$ such that each function with $|f| < \varepsilon$ on $[-r, r]$ has a norm less than $1$. Let $g$ be a continuous function that is $0$ on $[-r, r]$ and is not $0$ everywhere. Then all multiples $cg$ are $0$ on $[-r, r]$, so the norm of $cg$ is less than $1$ for each number $c$. But this norm is $|c|$ times the norm of $g$, and the norm of $g$ is not $0$. For large $c$ this is a contradiction.
:::
