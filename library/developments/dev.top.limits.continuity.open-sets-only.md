---
id: dev.top.limits.continuity.open-sets-only
title: What is left of distance when only the open sets are kept?
status: draft
commission: the reading "what-open-sets-keep" of the inquiry "opens" in docs/proposals/levels, written as one of four sample readings (docs/proposals/courses/README.md)
checks: dev.top.limits.continuity.open-sets-only/checks/
mathematics: dev.top.limits.continuity.open-sets-only/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

How far is it from $(0,0)$ to $(3,4)$? [Three travellers answer][^three]. A crow says $5$. A taxi, which must follow the streets, says $7$. The king of a chessboard, who may step diagonally, says $4$. The streets run along the two axes, so the taxi adds the two changes of the coordinates. The king's number is the larger of the two changes. Let these two rules hold for all points of the plane, also between the squares.

[^three]: ![three]
  One pair of points, three distances.

They will not agree on all lengths. But let a point wander through the plane, and ask whether it comes to rest at $p$. Now they always give the same answer. For the king's number is at most the crow's, the crow's is at most the taxi's, and the taxi's is at most twice the king's. When one of the three tends to $0$, so do the others.

Here is a fourth, a lazy clerk. The clerk measures like the crow, but writes $1$ for everything farther than $1$. For the clerk no two points of the plane are farther than $1$ apart. All the same, the clerk agrees with the others about every arrival, because arriving is a matter of small distances only.

::drills travellers

:::note
*Look for what they share.* Four people contradict each other all day and agree on one kind of question. Then there is something that all four can see.
:::

:::write guess line
What do the four have in common, if it is not a number? Guess in one line.
:::

## What arriving asks

Take any set with a [distance][^metric] $d$. For $r > 0$, the *ball* $B(p, r)$ is the set of all points $x$ with $d(x, p) < r$.

[^metric]: A *metric*: $d(x,y) \ge 0$, and it is $0$ exactly when $x = y$; $d(x,y) = d(y,x)$; and $d(x,y) \le d(x,z) + d(z,y)$.

A sequence $x_1, x_2, \dots$ converges to $p$ if each ball around $p$, however small, contains all $x_n$ from some $n$ on. So the distance speaks only through its balls, and [the balls of our travellers look different][^balls].

[^balls]: ![balls]
  The points nearer than $1$, for the taxi, for the crow and for the king.

The shape does not matter. [Every disc contains a square with the same centre, and every square a disc][^nested]. A sequence that ends up in each square therefore ends up in each disc. What matters is not which sets are balls. It is which sets *contain* one.

[^nested]: ![nested]

Let us say that a set $U$ *surrounds* the point $p$ if it contains some ball around $p$. On this all four agree, for the clerk's balls of radius at most $1$ are the crow's. And let us call a set *open* if it surrounds each of its points. A disc without its rim is open. With its rim it is not, for it does not surround a point on the rim.

:::aloud
$d(x, p) < r$ | the distance from x to p is less than r
$B(p, r)$ | the ball around p with radius r
:::

:::pause
Is a ball open? It surrounds its centre, by definition. Does it surround its other points?
+++
Yes, and [the triangle inequality shows it][^inner]. Let $q$ be in $B(p, r)$, and let $s = r - d(q, p)$, which is positive. If $d(x, q) < s$, then $d(x, p) \le d(x, q) + d(q, p) < r$. So $B(q, s)$ lies in $B(p, r)$.
:::

[^inner]: ![inner]
  The nearer $q$ is to the rim, the smaller the ball. There is always one.

::live top-limits/ball-in-ball

Now the distance can leave the sentence.

> A sequence converges to $p$ exactly when every open set that contains $p$ contains all its terms from some place on.

For an open set that contains $p$ contains a ball around $p$, and the balls around $p$ are themselves open sets that contain $p$.

::drills surround

## Continuity without epsilon

Let $f : X \to Y$ be a map between two sets with distances. It is continuous at $p$ if for every $\varepsilon > 0$ there is a $\delta > 0$ such that $d(x, p) < \delta$ implies $d(f(x), f(p)) < \varepsilon$. That is a sentence about balls: *whatever ball around $f(p)$ you name, $f$ sends some whole ball around $p$ into it.*

Suppose this holds at every point, and let $V$ be an open set in $Y$. [Where does $f$ land in $V$?][^strip] On the set $f^{-1}(V)$ of all $x$ with $f(x) \in V$. If $p$ is one of these, then $V$ contains a ball around $f(p)$, and so $f$ sends a ball around $p$ into $V$. This ball lies in $f^{-1}(V)$. So $f^{-1}(V)$ surrounds each of its points: it is open.


:::aloud
$\varepsilon,\ \delta$ | epsilon, delta
$f^{-1}(V)$ | f inverse of V, also when f has no inverse map
:::
[^strip]: ![strip]
  $f(x) = x^2$, and the numbers between $1$ and $4$. The places that land there form two open intervals.

Conversely, suppose that $f^{-1}(V)$ is open for each open $V$. Given $p$ and $\varepsilon$, let $V$ be the ball $B(f(p), \varepsilon)$. A ball is open, so $f^{-1}(V)$ is open, and it contains $p$, so it contains a ball around $p$. Its radius is the $\delta$ we were asked for.

> $f$ is continuous exactly when $f^{-1}(V)$ is open for every open $V$.

::live top-limits/own-curve

The new sentence is shorter, and it is easier to use. Suppose $f : X \to Y$ and $g : Y \to Z$ are continuous, and $W$ is open in $Z$. Then $(g \circ f)^{-1}(W) = f^{-1}(g^{-1}(W))$ is open. So $g \circ f$ is continuous, and nobody had to choose a $\delta$.

:::aloud
$g \circ f$ | g after f
:::

::drills backwards

## What do we have to keep?

Let us now throw the distance away and keep only the list of open sets. Which properties of this list did we rely on? Three can be read off from the word "surrounds".

- The empty set and the whole set are open.
- A union of open sets is open, however many there are. A point of the union lies in one of them, and that one already surrounds it.
- The intersection of two open sets is open. If one contains a ball of radius $r$ around $p$ and the other a ball of radius $s$, both contain the ball with the smaller radius.

The last argument takes the smaller of two numbers, or the smallest of finitely many. [Infinitely many positive numbers][^shrink] need not have a smallest one.

[^shrink]: ![shrink]
  The numbers between $-\frac1n$ and $\frac1n$ form an open set for each $n$. Only $0$ lies in all of these sets, and $\{0\}$ is not open.

::drills infinitely

We could now go on proving theorems about distances. Or we could take what we have found and make it the beginning.

:::atom top.limits.continuity | Topology
A *topology* on a set $X$ is a family of subsets of $X$, called the *open* sets, such that

- the empty set and $X$ are open;
- every union of open sets is open;
- the intersection of finitely many open sets is open.

A set with a topology is a *topological space*. A map $f : X \to Y$ between topological spaces is *continuous* if $f^{-1}(V)$ is open in $X$ for every open set $V$ in $Y$.
:::

Each distance gives a topology. The crow, the taxi, the king and the clerk give the same one. In the same way we turn our sentence on sequences into a definition: $x_1, x_2, \dots$ *converges* to $p$ if every open set that contains $p$ contains all $x_n$ from some $n$ on.

:::note
*A theorem becomes a definition.* We proved that continuity can be said with open sets. Now we say it so where there is no distance. The old theorem guarantees that nothing has changed in the old places.
:::

## What is lost

[Squeeze the whole line into an interval][^squeeze] by

$$h(x) = \frac{x}{1 + |x|} .$$

[^squeeze]: ![squeeze]
  Above, the numbers from $-6$ to $6$. Below, where $h$ sends them. All others find room outside, short of $\pm1$.

It maps the real numbers one to one onto the numbers between $-1$ and $1$. It is continuous, and so is the way back, $y \mapsto \frac{y}{1 - |y|}$. Both are quotients of continuous functions, and no denominator is $0$. A map that is one to one and onto, and continuous in both directions, is called a *homeomorphism*. It matches the points of two spaces, and it matches their open sets. Whoever sees only open sets cannot tell the line from the interval.

But the line is unbounded, and the interval is not. In the line every sequence whose terms crowd together, every [Cauchy sequence][^cauchy], converges. In the interval $\tfrac12, \tfrac23, \tfrac34, \dots$ crowd together at an end that is not there. So "bounded" and "complete" are not words about open sets.

[^cauchy]: For every $\varepsilon > 0$, any two terms from some place on are closer than $\varepsilon$. A space with a distance is *complete* if each Cauchy sequence in it converges.

:::pause
Can this happen on one and the same set? Find a second distance on the real numbers that has the usual open sets, and for which $1, 2, 3, \dots$ is a Cauchy sequence.
+++
Measure in the interval: let $d_h(x, y) = |h(x) - h(y)|$. Since $h$ matches the open sets, nothing changes for them. But the distance of $m$ and $n$ is now $\left|\frac1{1+m} - \frac1{1+n}\right|$, which is small when both are large. The terms crowd together, and as before they converge to nothing.
:::

*Whether* a sequence converges can be seen from the open sets. That it *ought* to converge cannot. This is worth remembering when a theorem asks for a complete space, as [the theorem on contractions](/atom/ana.contract.banach) does. It says, among other things, that certain sequences converge. Its hypotheses speak of a distance, and must.

::drills lost

## What is gained

What we threw away was a burden in one respect: now there can be open sets where there is no distance. Take a set with two points, $S = \{0, 1\}$, and [declare open][^two] the sets

$$\varnothing,\qquad \{1\},\qquad S .$$

[^two]: ![two]
  The space $S$. There is a set around $1$ alone, but none around $0$ alone.

The three rules hold. No distance gives this topology: if $r$ is the distance from $0$ to $1$, then $B(0, r) = \{0\}$ would be open. And $S$ behaves strangely. Every open set that contains $0$ contains $1$. So the sequence $1, 1, 1, \dots$ converges to $1$, and it converges to $0$ too.

::drills two-points

Is this a monster that a better definition would keep out? Let us ask what it is good for. What is a continuous map $f$ from a space $X$ to $S$? We have to look at three sets. Of these $f^{-1}(\varnothing) = \varnothing$ and $f^{-1}(S) = X$ are open in any case. One condition is left: the set where $f$ is $1$ must be open.

:::atom top.sierpinski.classify | Open sets are maps
For every space $X$, taking a map $f : X \to S$ to the set $f^{-1}(\{1\})$ is a bijection from the continuous maps $X \to S$ to the open subsets of $X$. The inverse takes an open set $U$ to the map that is $1$ on $U$ and $0$ elsewhere.
:::

So an open set of $X$ *is* a continuous map from $X$ to one particular space. The monster is the space that knows what "open" means. Even continuity can be tested by it.

:::atom top.sierpinski.audit | Two points are enough
Let $X$ and $Y$ be spaces. A map $g : X \to Y$ is continuous if and only if $f \circ g$ is continuous for every continuous $f : Y \to S$.
:::

:::pause
Why?
+++
The set where $f \circ g$ is $1$ is $g^{-1}(f^{-1}(\{1\}))$. When $f$ runs through the continuous maps from $Y$ to $S$, the set $f^{-1}(\{1\})$ runs through all open sets $V$ of $Y$. So the condition says that $g^{-1}(V)$ is open for every open $V$.
:::

That is an answer to our question. Of the distance there remains, for each space, the collection of its continuous maps to $S$. To know a thing by its maps to others, or from others, is a thought that goes far beyond spaces. [Products](/atom/cat.products.binary) can be understood in this way, and much else.

:::write whole-proof proof | Continuity, with nothing in front of you
Let $X$ and $Y$ have distances, and let $f : X \to Y$ be a map. Prove that $f$ is continuous at every point, in the sense of $\varepsilon$ and $\delta$, if and only if $f^{-1}(V)$ is open for every open $V$ in $Y$. Mark the place where you use that a ball is open.
+++ hint
Say the condition with $\varepsilon$ and $\delta$ as a sentence about balls.
+++ hint
For the way back, which open set $V$ should you choose, when $p$ and $\varepsilon$ are given?
+++
Let $f$ be continuous at every point, let $V$ be open, and let $p \in f^{-1}(V)$. Some ball $B(f(p), \varepsilon)$ lies in $V$. There is $\delta > 0$ such that $f$ sends $B(p, \delta)$ into $B(f(p), \varepsilon)$, and so into $V$. Hence $B(p, \delta)$ lies in $f^{-1}(V)$. This holds for each point $p$ of $f^{-1}(V)$, so it is open.

Conversely let $p$ and $\varepsilon > 0$ be given, and let $V = B(f(p), \varepsilon)$. **A ball is open,** so $f^{-1}(V)$ is open. It contains $p$, so it contains some $B(p, \delta)$. That is, $d(x, p) < \delta$ implies $d(f(x), f(p)) < \varepsilon$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When several descriptions disagree and still give the same answers, ask what the answers depend on. That is the thing to define.
- A good definition is often an old theorem, used where the theorem could not be stated before.
- A map carries points forwards, and it pulls sets back. Test a map by pulling open sets back.
- After forgetting something, ask twice: which words have lost their meaning, and what can now exist that could not before.
- The smallest strange example may be the one that explains the definition.
:::

## Problems

:::write closed proof | The other half
Call a set *closed* if its complement is open. Show that a map $f : X \to Y$ between spaces is continuous if and only if $f^{-1}(F)$ is closed for every closed $F$ in $Y$.
+++ hint
Compare $f^{-1}(Y \setminus V)$ with $f^{-1}(V)$.
+++
A point $x$ lies in $f^{-1}(Y \setminus V)$ exactly when $f(x) \notin V$, which means that $x \notin f^{-1}(V)$. So $f^{-1}(Y \setminus V) = X \setminus f^{-1}(V)$. Now the closed sets are the sets $Y \setminus V$ with $V$ open, and $X \setminus f^{-1}(V)$ is closed exactly when $f^{-1}(V)$ is open. So the two conditions say the same.
:::

:::write gentle-clerk proof | A clerk who never lies
Another clerk writes $d'(x, y) = \frac{d(x,y)}{1 + d(x,y)}$ for the distance $d(x, y)$, so that different distances stay different. Show that $d'$ is a metric, and that it has the same open sets as $d$.
+++ hint
The function $\frac{t}{1+t}$ increases for $t \ge 0$. What does this say about $\frac{b+c}{1+b+c}$?
+++ hint
For $0 < r < 1$, the ball of radius $r$ for $d'$ is a ball for $d$. Of which radius?
+++
Only the triangle inequality needs work. Let $a = d(x,y)$, $b = d(x,z)$, $c = d(z,y)$, so $a \le b + c$. Since $\frac{t}{1+t} = 1 - \frac1{1+t}$ increases,

$$\begin{aligned} \frac{a}{1+a} &\le \frac{b+c}{1+b+c} \\ &= \frac{b}{1+b+c} + \frac{c}{1+b+c} \\ &\le \frac{b}{1+b} + \frac{c}{1+c} . \end{aligned}$$

For $0 < r < 1$ we have $\frac{t}{1+t} < r$ exactly when $t < \frac{r}{1-r}$. So the ball of radius $r$ for $d'$ is the ball of radius $\frac{r}{1-r}$ for $d$. Conversely the ball of radius $s$ for $d$ is the ball of radius $\frac{s}{1+s}$ for $d'$. A ball of radius $1$ or more for $d'$ contains the ball of radius $\frac12$, so radii below $1$ are enough. So a set surrounds a point for $d$ exactly when it does for $d'$.
:::

:::write limits proof | How many limits?
Suppose that for any two different points of $X$ there are two open sets without a common point, one around each. Show that a sequence in $X$ converges to at most one point. Then take an infinite set $X$, and let the open sets be $\varnothing$ and the sets that leave out only finitely many points. Check that this is a topology. Where does a sequence of points that are all different converge to?
+++ hint
If a sequence converged to $p$ and to $q$, where would its terms be from some place on?
+++
Suppose that a sequence converges to $p$ and to $q \ne p$. Take open sets $U \ni p$ and $V \ni q$ with no point in common. From some place on all terms lie in $U$, and from some place on they all lie in $V$. Then some term lies in both, which cannot be.

In the second space $\varnothing$ is open by decree, and $X$ leaves out nothing. A union of open sets is empty, or it leaves out no more than one of its non-empty members does. An intersection of two open sets is empty, or it leaves out finitely many points together with finitely many. So this is a topology. Let $x_1, x_2, \dots$ be all different, and let $p$ be *any* point. An open set $U$ that contains $p$ leaves out finitely many points, so finitely many of the $x_n$. So all $x_n$ from some $n$ on lie in $U$. The sequence converges to every point of $X$.
:::
