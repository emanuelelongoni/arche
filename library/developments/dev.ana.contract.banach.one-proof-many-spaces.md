---
id: dev.ana.contract.banach.one-proof-many-spaces
title: How many theorems is one contraction?
status: draft
commission: the reading "how-many-theorems-one-contraction" of the inquiry "contraction" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.contract.banach.one-proof-many-spaces/checks/
mathematics: dev.ana.contract.banach.one-proof-many-spaces/mathematics.yaml
assumes: []
---

Lay a drawing on a copier that makes everything half as large. Make three copies. Paste two of them side by side on a new sheet and the third above them, in the middle. Lay this sheet on the copier, and do it all again. And again.

You began with a cat, let us say. After one round there are three small cats, after two rounds nine. After seven rounds there are $2187$ of them, and on a usual sheet of paper each is less than two millimetres wide. What do you see? And what would you see if you had begun with a letter, or with a single dot?

[You see the same][^copies]. The cat, the letter and the dot all turn into one picture, which nobody has drawn. The machine forgets what you gave it. (Only if you give it a blank sheet, it stays blank.)

[^copies]: ![copies]
  Three starts, and the sheet after one, two and five rounds.

:::write guess line
Two people begin with different drawings. Why do their sheets soon look alike? Guess in one line.
:::

The picture that comes into being has a remarkable property: one more round does not change it. It consists of three copies of itself, each half as large. If $K$ is the picture and $T$ is one round, then

$$K = T(K).$$

Is that a description of $K$? The unknown stands on both sides of its own equation. It looks like a circle, and yet it determines the picture completely. This page asks when an equation of this form does so. You know [one answer][^known]. We will now see how far it reaches, if $x$ may be anything at all.

[^known]: If a step on a complete space that is not empty shortens all distances by one factor $q < 1$, [it leaves exactly one point alone](/read/dev.ana.contract.banach.repeating-a-step), and every walk arrives there.

## A picture is a point

For us a *picture* is a set of points of the plane that is not empty, bounded and closed. Think of the places where there is ink. To speak of contractions we need a distance between two pictures $K$ and $L$. Take the smallest number $r$ such that

- each point of $K$ has a point of $L$ within the distance $r$, and
- each point of $L$ has a point of $K$ within the distance $r$.

This is a [distance][^hausdorff], and it is $0$ only if $K = L$.

[^hausdorff]: It is named after Felix Hausdorff. Both lines are needed: a dot in the middle of a full disc satisfies the first with $r = 0$. That the distance $0$ gives $K = L$ uses that the pictures are closed.

:::pause
$K$ and $L$ have the distance $r$. How far apart are $T(K)$ and $T(L)$ at most?
+++
Halving halves all distances. Take a point of $T(K)$. It lies in one of the three copies. In *the same* copy of $L$ there is a point within the distance $\tfrac r2$. The same holds the other way round. So the distance is at most $\tfrac r2$.
:::

So $T$ is a contraction with the factor $\tfrac12$. This is why the machine forgets: with each round the difference between two sheets is halved. And two pictures that $T$ leaves alone would be at a distance that is at most half of itself. There is at most one.

Is there one? Begin with the full sheet $Q$, all black. [After one round][^sheets] the ink is still inside $Q$. Apply $T$ again: $T(T(Q))$ is inside $T(Q)$, and so on. Each sheet lies inside the one before. Let $K$ be what they all have in common. It is [not empty][^nested], and it is closed.

[^sheets]: ![sheets]
  $Q$, $T(Q)$, $T^2(Q)$ and $T^3(Q)$. A drawing inside $Q$ gives after $n$ rounds one small drawing in each of the $3^n$ squares, and nothing outside. The start decides only what is *in* the squares.

[^nested]: Choose a point in each sheet. Since they lie in $Q$, some of them, infinitely many, come close to one point. It lies in every sheet, because every sheet is closed and contains all the chosen points from some place on.

:::pause
Why is $T(K) = K$?
+++
$K$ lies in each sheet, so $T(K)$ lies in each sheet from the second on. So $T(K)$ is part of $K$.

Now let $x$ be in $K$. Each sheet $T^{n+1}(Q)$ consists of three copies of $T^n(Q)$. One of the three copies contains $x$ for infinitely many $n$, and hence for all $n$, since the sheets shrink. Go back from $x$ to the point of which it is the copy. This point lies in $T^n(Q)$ for all $n$, so it lies in $K$. And $x$ is its copy.
:::

Nothing depends on the number three, or on halving. The maps need not even keep the shape.

> Let $S_1, \dots, S_m$ be maps of the plane to itself, with $m \ge 1$ and one $q < 1$ such that $|S_i(x) - S_i(y)| \le q\,|x - y|$ for all $x$, $y$ and $i$. Then there is exactly one picture $K$ with $K = S_1(K) \cup \cdots \cup S_m(K)$. From every picture the walk comes as close to $K$ as you like.

(Instead of the sheet take a disc round $0$ whose radius $R$ is so large that $|S_i(0)| \le (1 - q)R$ for all $i$. Then $|S_i(x)| \le qR + (1 - q)R = R$ for all $x$ in the disc: all the maps keep us in it. And if several points of a sheet go to $x$, they form closed sets inside each other, which again have a point in common.)

[This fern][^fern] is given by four maps, and that is $24$ numbers. How does one find such numbers? By an estimate that you know: $d(Y, K) \le \frac{d(Y, T(Y))}{1 - q}$ for *every* $Y$. Take a real leaf $Y$, and cover it with smaller, slanted copies of itself. If the cover misses the leaf by little, then the leaf is nearly left alone. So the picture $K$ that the machine makes misses the leaf by little, too.

[^fern]: ![fern]
  A fern found by Michael Barnsley. Each frame holds a copy of the whole. The fourth map presses everything into the lowest piece of the stem.

::drills copies

## Undoing a lens

The camera of a telephone bends straight lines, and a program makes them straight again. A point $p$ of the scene lands at the place $f(p)$ of the photograph. The program knows $y = f(p)$ and wants $p$.

Let us measure from the middle of the photograph, and [let the lens][^lens] pull each point a little towards it:

$$f(p) = p - \tfrac19\,|p|^2\,p \qquad\text{for } |p| \le 1 .$$

[^lens]: ![lens]
  A net of straight lines, and what the lens makes of it. (It is drawn three times as strong as in the formula.)

We could solve an equation of degree three. For a real lens that would not help us, because its formula is worse. Do not solve anything. Write only

$$p = y + \tfrac19\,|p|^2\,p .$$

This says: $p$ is $y$, moved by the shift that belongs to $p$. We do not know the shift, since we do not know $p$. But we can take the shift that belongs to our last guess. The unknown stands on both sides, and the right side is a step $T(p) = y + \varphi(p)$, with $\varphi(p) = \tfrac19|p|^2p$.

What do two guesses $p$ and $p'$ do? The $y$ drops out: $T(p) - T(p') = \varphi(p) - \varphi(p')$. And [$\varphi$ has the factor $\tfrac13$][^third] as long as $|p|$ and $|p'|$ are at most $1$.

[^third]: $|p|^2p - |p'|^2p' = |p|^2(p - p') + (|p|^2 - |p'|^2)\,p'$. The first part is at most $|p - p'|$ long, and the second at most $(|p| + |p'|)\,|p - p'| \le 2\,|p - p'|$.

One thing remains. The lens is described only for $|p| \le 1$. If a guess leaves this disc, the walk is over. So we must have *room*.

> **Room for the walk.** Let $X$ be a complete space, $a$ a point of it, $r > 0$, and $B$ the ball of all points at a distance of at most $r$ from $a$. Let $T : B \to X$ shorten all distances by one factor $q < 1$. If the first step from $a$ is at most $(1 - q)\,r$ long, then $T$ leaves exactly one point of $B$ alone.

For $p$ in $B$ the distance of $T(p)$ from $a$ is [at most][^room] $d(T(p), T(a)) + d(T(a), a) \le qr + (1 - q)r = r$. So $T$ does not lead out of $B$. And $B$ is closed, so nothing is missing in it.

[^room]: ![room]
  $T$ brings the large ball into the small one, whose radius is $qr$ and whose centre is $T(a)$.

For the lens let $a = 0$ and $r = 1$. The first step goes from $0$ to $y$. So for each $y$ with $|y| \le \tfrac23$ there is exactly one $p$ in the disc with $f(p) = y$, and a few steps find it: from $y = \tfrac12$ on a line through the middle one gets $0.5$, $0.5139$, $0.5151$, $0.5152$.

## Without an edge

What have we used? Only that $f$ is *the identity minus something with a factor below $1$*. The simplest case is a matrix. Let $C$ be a square matrix with $|Cp| \le q\,|p|$ for all $p$, and $q < 1$. Which $p$ has $p - Cp = y$? Again $p = y + Cp$. The step is defined for all points of $\mathbb R^n$, so there is room enough, and there is exactly one solution. Walk to it from $0$:

$$y,\qquad y + Cy,\qquad y + Cy + C^2y,\qquad \dots$$

You have seen this with a number in the place of the matrix: $\frac1{1 - c} = 1 + c + c^2 + \cdots$ for $|c| < 1$. Nothing in the reason has changed.

:::atom lin.positive.neumann | Inverting a matrix near the identity
Let $\|\cdot\|$ be a norm on the complex $n$ by $n$ matrices with $\|AB\| \le \|A\|\,\|B\|$ for all $A$ and $B$. If $\|C\| < 1$, then $1 - C$ is invertible, the series $1 + C + C^2 + \cdots$ converges, and
$$(1 - C)^{-1} = \sum_{k=0}^\infty C^k .$$
:::

:::pause
Let $C = \begin{pmatrix} 0 & \frac12 \\ \frac13 & 0 \end{pmatrix}$. Find the inverse of $1 - C$ with this series, without solving equations.
+++
$C^2 = \tfrac16$, that is, $\tfrac16$ times the identity. So the series is $(1 + C)\left(1 + \tfrac16 + \tfrac1{36} + \cdots\right) = \tfrac65\,(1 + C)$. Check: $(1 - C)(1 + C) = 1 - C^2 = \tfrac56$.
:::

What is near the identity can be undone. Then also what is near *any* invertible matrix $A$: we have $A - D = A\,(1 - A^{-1}D)$, and this is invertible if $C = A^{-1}D$ is small in our sense. [The same holds][^operators] for linear maps of spaces of functions.

[^operators]: In [this form](/atom/ana.contract.perturbation) the statement also says how much the inverse changes. By the way, $C$ need not be small. It is enough if [some power of it](/read/dev.ana.contract.converse.what-fixed-points-know) is.

::drills linear

## Every smooth map is nearly linear

Now let $f$ be a map from an open part of $\mathbb R^n$ to $\mathbb R^n$ whose derivative is continuous. Let $A = Df(a)$ be its derivative at a point $a$, and let $A$ be invertible. Close to $a$ the map $f$ is nearly $A$, up to a shift. Can it be undone there?

We want $f(p) = y$, where $y$ is close to $f(a)$. For a guess $p$ the error is $y - f(p)$. If $f$ were linear, the correction $A^{-1}(y - f(p))$ would repair it at once. So [let the step be][^slope]

$$T(p) = p + A^{-1}\bigl(y - f(p)\bigr) .$$

[^slope]: ![slope]
  All the slanted lines are parallel. *Newton* would take a new slope at each guess. Here the slope at $a$ is kept.

It leaves $p$ alone exactly if $f(p) = y$. What do two guesses do? The derivative of $T$ at $p$ is $1 - A^{-1}Df(p)$. At $a$ this is $0$. Since $Df$ is continuous, there is a ball of some radius $r > 0$ round $a$ in which it is at most $\tfrac12$: it makes no vector longer than half its length. So [$T$ has the factor $\tfrac12$][^segment] in this ball. And the first step from $a$ has the length $|A^{-1}(y - f(a))|$, which is at most $\tfrac r2$ if $y$ is close to $f(a)$. There is room.

[^segment]: Go from $p$ to $p'$ on a straight line. It stays in the ball. On the way $T$ moves at most half as fast as you do.

:::atom ana.contract.inverse-function | The inverse function theorem
Let $U$ be an open subset of $\mathbb R^n$, with $n \ge 1$, let $f : U \to \mathbb R^n$ be continuously differentiable, and let $a$ be a point of $U$ at which $Df(a)$ is invertible. There are open sets $W$ in $U$ with $a \in W$, and $V$ with $f(a) \in V$, such that $f$ maps $W$ bijectively onto $V$. The inverse map $g : V \to W$ is continuously differentiable, and $Dg(f(x)) = Df(x)^{-1}$ for all $x$ in $W$.
:::

We have found $g$. And $Df(x)$ is invertible in the whole ball, because $A^{-1}Df(x)$ is the identity minus something that is at most $\tfrac12$.

:::pause
Why does $g$ have a derivative? Let $p$ be in the open ball and let $p' = g(y')$ come close to $p = g(y)$. Compare $p' - p$ with $y' - y$.
+++
First, $p' - p = \bigl(T(p') - T(p)\bigr) + A^{-1}(y' - y)$, and the bracket is at most $\tfrac12|p' - p|$ long. So $|p' - p| \le 2\,|A^{-1}(y' - y)|$: if $y'$ comes to $y$, then $p'$ comes to $p$, and at least in proportion.

Let $C = Df(p)$. Then $y' - y = C(p' - p) + \rho$, where $\rho$ is small even against $|p' - p|$, and so against $|y' - y|$. Apply $C^{-1}$: $p' - p = C^{-1}(y' - y) - C^{-1}\rho$. This says that $C^{-1}$ is the derivative of $g$ at $y$.
:::

:::note
*What is needed?* The map $x \mapsto x^3$ has an inverse although its slope at $0$ is $0$. But the inverse has no slope there. And one must not ask for less than a *continuous* derivative: $x + 2x^2\sin\frac1x$, with the value $0$ at $0$, has the slope $1$ there, and it goes up and down in every neighbourhood of $0$.
:::

::drills near

## Near can mean something else

Among whole numbers we called a number small if [it can be divided by $7$ many times](/read/dev.ana.deriv.newton.what-was-dropped). Let the distance of $x$ and $x'$ be $7^{-k}$, if $x - x'$ can be divided by $7$ exactly $k$ times.

Let us solve $x^2 = 2$ in this sense. The number $4$ is a first guess, for $16 - 2 = 2 \cdot 7$. The slope of $x^2$ at $4$ is $8$, and modulo $7$ that is as good as $1$. So we need not divide at all. Take the step

$$T(x) = x - (x^2 - 2) .$$

It leads from $4$ to $-10$ and on to $-108$. And $x^2 - 2$ is $2 \cdot 7$, then $2 \cdot 7^2$, then $34 \cdot 7^3$. Each step gives one more power of $7$.

:::pause
Why? Look at two guesses $x$ and $x'$ that both have the remainder $4$ modulo $7$.
+++
$T(x) - T(x') = (x - x')\,\bigl(1 - (x + x')\bigr)$. The sum $x + x'$ has the remainder $8$, that is, $1$. So the bracket can be divided by $7$. In our distance $T$ has the factor $\tfrac17$. And $x^2 - 2$ is the length of a step.
:::

How much room does the walk need? In the plane errors add up. Here they do not: if two numbers can be divided by $7^k$, so can their sum. A walk is never farther from its start than its longest step. So it stays among the numbers with the remainder $4$, because the first step does.

And is something missing? Look only at remainders modulo $7^n$. There are finitely many of them, and there are no holes between them. After $n - 1$ steps any two walkers have the *same* remainder modulo $7^n$, so the walk stands still.

> Let $f$ be a polynomial with whole coefficients and $p$ a prime number. Let $f(a)$ be divisible by $p$ and $f'(a)$ not. Then for each $n \ge 1$ there is modulo $p^n$ exactly one remainder $x$ with $f(x) \equiv 0$ that agrees with $a$ modulo $p$.

(Choose $u$ with $u\,f'(a) \equiv 1$ modulo $p$. The step is $T(x) = x - u\,f(x)$.) You know this theorem from Newton's method, which doubles the number of good digits in each step. The walk with one fixed slope gains only one digit each time. But it is the *same walk* as the one in $\mathbb R^n$. [Three ways to improve a root](/atom/nt.padic.hensel.comparison) compares them.

::drills digit

## An equation you have not seen

Let $s(x)$ be the distance from $x$ to the nearest whole number. Its graph is a row of tents. Is there a continuous function $f$, for all real $x$, with $f(x + 1) = f(x)$ and

$$f(x) = s(x) + \tfrac12\,f(2x)\;?$$

:::write mountain | Bring it into the form
What is a point here? What is the distance of two points, what is the step, and what is its factor? Is anything missing in the space? Then walk three steps from the function $0$, with a sketch. Fill in the same table for the pictures, the smooth map and the remainders.
+++ hint
If two functions differ by at most $D$ everywhere, by how much do the right sides differ?
+++
A point is a continuous function with $f(x + 1) = f(x)$. The step is $(Tf)(x) = s(x) + \tfrac12f(2x)$, and $Tf$ is such a function again. If $f$ and $g$ differ by at most $D$ everywhere, then $Tf$ and $Tg$ differ by at most $\tfrac12D$. The space is complete, as you know for continuous functions on an interval. So there is exactly one such $f$. The walk from $0$ is $s(x)$, then $s(x) + \tfrac12s(2x)$, then $s(x) + \tfrac12s(2x) + \tfrac14s(4x)$.

| point | distance | step | factor |
|---|---|---|---|
| picture | Hausdorff's | three copies | $\tfrac12$ |
| $p$ near $a$ | length | $p + A^{-1}(y - f(p))$ | $\tfrac12$ |
| remainder | $p^{-k}$ | $x - u\,f(x)$ | $\tfrac1p$ |
| function | largest gap | $s(x) + \tfrac12f(2x)$ | $\tfrac12$ |

Nothing is missing, each time for a reason of its own: closed sheets lie inside each other, $\mathbb R^n$ is complete, there are finitely many remainders, and continuous functions have no holes.
:::

[The solution][^mountain] is a mountain. On each slope stands a smaller mountain, and on its slopes smaller ones. It is described by one line, and like the first picture of this page, it is made of itself.

[^mountain]: ![mountain]
  Three steps from $0$, and the function to which they lead.

::drills fit

::proofs what-is-used

So how many theorems is one contraction? The question is badly put. There is one thought: two walkers come closer by one factor. What a walker is, what near means, and why there is ground under the last step, you say anew each time. An equation $x = T(x)$ determines $x$ if the right side depends on $x$ only a little. And you may choose the sense of "a little".

:::note
*Nothing in front of you.* Split off what you can undo. What is left over must have a factor below $1$. Then let two walkers go.
:::

:::write whole-proof proof | What is near the identity can be undone
Let $|\varphi(p) - \varphi(p')| \le q\,|p - p'|$ for all $p$ and $p'$ in $\mathbb R^n$, with one $q < 1$. Let $f(p) = p - \varphi(p)$. Prove that $f$ is a bijection from $\mathbb R^n$ to itself, and that $|f(p) - f(p')| \ge (1 - q)\,|p - p'|$. Which statement about the inverse map is this?
+++ hint
$f(p) = y$ says $p = y + \varphi(p)$.
+++ hint
For the inequality, write $p - p'$ with the help of $f$ and $\varphi$.
+++
Let $y$ be given. We have $f(p) = y$ exactly if $T(p) = p$ for the step $T(p) = y + \varphi(p)$. Now $|T(p) - T(p')| = |\varphi(p) - \varphi(p')| \le q\,|p - p'|$, and $\mathbb R^n$ is complete. So by Banach's theorem there is exactly one such $p$. Since this holds for each $y$, the map $f$ is a bijection.

Further $p - p' = \bigl(f(p) - f(p')\bigr) + \bigl(\varphi(p) - \varphi(p')\bigr)$. So $|p - p'| \le |f(p) - f(p')| + q\,|p - p'|$, and this is the inequality. For the inverse $g$ it says $|g(y) - g(y')| \le \frac1{1 - q}\,|y - y'|$: an error in $y$ is made larger at most by the factor $\frac1{1 - q}$. In particular $g$ is continuous.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An unknown may stand on both sides of its own equation. If the right side depends on it only a little, it is determined.
- To solve an equation, split off what you can undo, and put the rest on the other side.
- Before you walk, ask whether there is room: is the first step at most $(1 - q)\,r$?
- A point may be a picture, a function or a remainder. Ask what near means, and whether something is missing.
- A theorem that uses little can be used in many places.
:::

## Problems

:::write importance proof | Who is important?
A page on the net is important if important pages point to it. That is circular. A search engine that everybody knows began by making it an equation: there are $n$ pages, page $i$ points to $d_i \ge 1$ others and shares its importance $x_i$ equally among them, and

$$x_j = \frac{0.15}n + 0.85\sum_{i \to j}\frac{x_i}{d_i} ,$$

where the sum is over the pages $i$ that point to $j$. Show that there is exactly one solution. How many steps are enough to know it up to an error of $\tfrac1{1000}$? What can go wrong if one puts $1$ in the place of $0.85$ and $0$ in the place of $0.15$?
+++ hint
Let the distance of $x$ and $x'$ be the *sum* of all $|x_j - x'_j|$.
+++ hint
In the sum over all $j$ each page $i$ occurs $d_i$ times.
+++
Let $D = \sum_j|x_j - x'_j|$. After a step the difference at $j$ is at most $0.85\sum_{i\to j}\frac{|x_i - x'_i|}{d_i}$. Add this over all $j$. The page $i$ occurs $d_i$ times, each time with $\frac1{d_i}$, so one gets at most $0.85\,D$. With this distance $\mathbb R^n$ is complete. So there is exactly one solution.

Begin with $x_j = \tfrac1n$ for all $j$. The sum of all $x_j$ is $1$, and it stays $1$, since $0.15 + 0.85 = 1$. All the numbers stay positive or $0$, so the first step has at most the length $2$. After $k$ steps the error is at most $\frac{0.85^k}{0.15}\cdot2$, and this is less than $\tfrac1{1000}$ for $k = 59$, however many pages there are.

With $1$ and $0$ let there be two pages that point only to each other. Then $x_1 = x_2$ is all that is asked, so there are infinitely many solutions. And the walk from $(1, 0)$ goes to $(0, 1)$ and back, for ever.
:::

:::write symmetry proof | Symmetry for nothing
Let $K$ be the picture of the maps $S_1, \dots, S_m$, as above. Let $g$ be a rotation or a reflection of the plane such that $g \circ S_1 \circ g^{-1}, \dots, g \circ S_m \circ g^{-1}$ are the same maps, perhaps in another order. Show that $g(K) = K$. Which symmetries does the picture have if the three copies are put into the corners of a triangle with equal sides?
+++ hint
What does the round $T$ make of the picture $g(K)$?
+++
$g(K) = g\bigl(S_1(K) \cup \cdots \cup S_m(K)\bigr)$ is the union of the sets $(g \circ S_i \circ g^{-1})(g(K))$. These are, in another order, the sets $S_i(g(K))$. So $g(K) = T(g(K))$. But only one picture is left alone by $T$. So $g(K) = K$.

Let $S_i$ halve all distances from the $i$th corner. Each of the six symmetries $g$ of the triangle carries corners to corners, and $g \circ S_i \circ g^{-1}$ halves the distances from the corner $g(i)$. So the picture has all six symmetries. A cat has none of them. They come from the machine and not from the start, and [they form a group](/atom/grp.actions.stabiliser-is-subgroup).
:::
