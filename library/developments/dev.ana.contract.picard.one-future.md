---
id: dev.ana.contract.picard.one-future
title: When does a law of change fix the future?
status: draft
commission: the reading "when-law-change-fix-future" of the inquiry "contraction" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.contract.picard.one-future/checks/
mathematics: dev.ana.contract.picard.one-future/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

On the kitchen table stands a cup of tea. It gets colder. Under the table stands a bucket with a hole. It gets emptier. Both follow a simple law, and by both laws the present says what comes next.

You come back later. The tea is lukewarm, and from this you can calculate how hot it was an hour ago. The bucket is empty. When was it full? [Nobody can tell from the empty bucket][^kitchen]. Perhaps it has just run out, perhaps yesterday.

[^kitchen]: ![kitchen]
  Above, cups of tea with different beginnings. Below, buckets. All films of the bucket run into the same one.

Let us write the laws down. Let $x$ be the temperature of the tea above that of the room, and $h$ the height of the water. With suitable units, and in the simplest model,

$$x' = -x, \qquad\qquad h' = -2\sqrt h .$$

Now play the film of the bucket backwards. An empty bucket stands there for a while, and suddenly water comes in through the hole. The law of the backward film is $h' = 2\sqrt h$. It is a perfectly definite law, which gives a speed for each height. And yet it allows the bucket to stay empty for ever, and it also allows it to [begin to fill at any moment it likes][^wait].

[^wait]: ![wait]
  Solutions of $h' = 2\sqrt h$ that begin at $0$. After waiting until the time $c$, the height is $(t - c)^2$: its rate of change is $2(t - c)$, and this is $2\sqrt h$.

:::write guess line
Compare the law of the tea with that of the *backward* bucket. Both give a speed for each state, and both speeds are continuous. What does the first law have that the second lacks? Look at states that are close to each other.
:::

## A law as a step

Let a *state* be a point $p$ of the line, of the plane or of $\mathbb R^n$. A *law* gives to each state $p$ a speed $F(p)$, with its direction, and does so continuously. A *film* is a continuous function $x$ of the time, for $0 \le t \le T$, and the state $x(t)$ is its picture at the time $t$. A film is *true* if it obeys the law:

$$x'(t) = F(x(t)) .$$

:::aloud
$x'(t) = F(x(t))$ | x prime of t equals F of x of t
:::

We are given the first picture $x(0) = p$, and we look for a true film. The unknown stands on both sides, and one of them has a derivative. So let us [add up the speeds][^integral] from the beginning to the time $t$. Then a film $x$ is true and begins at $p$ exactly if, for all $t$,

$$x(t) = p + \int_0^t F(x(s))\,ds .$$

[^integral]: The integral of the rate of change is the change, and the derivative of $\int_0^t g(s)\,ds$ is $g(t)$ if $g$ is continuous. For states in the plane or in $\mathbb R^n$ this is done for each coordinate. And $\left|\int g\,\right| \le \int |g|$: a detour is never shorter.

:::aloud
$\int_0^t F(x(s))\,ds$ | the integral from zero to t of F of x of s, d s
:::

Read this as an instruction. Take *any* film $x$, true or not. Look up the speeds that the law gives for its pictures, and run with these speeds from $p$. This gives a new film $Sx$. The true films from $p$ are those that this correction leaves alone: $Sx = x$. We have turned a law into a step, and we know [something about steps][^banach].

[^banach]: If a step on a complete space that is not empty shortens all distances by one factor $q < 1$, [it has exactly one fixed point](/read/dev.ana.contract.banach.repeating-a-step). That page also tries the step for $x' = x$, for a short time.

## Two wrong films

So take two films $x$ and $y$ and correct both, with the same $p$. What does the correction do with the distance between them? That depends on how much the *speeds* differ. Suppose that there is a number $L$ with

$$|F(p) - F(q)| \le L\,|p - q|$$

for all states $p$ and $q$. The speeds differ by at most $L$ times as much as the states. Let us call such a law *tame*. For the tea $L = 1$ will do. For the backward bucket no $L$ will do: compare $0$ with a small height $h$. The speeds differ by $2\sqrt h$, which is $\frac2{\sqrt h}$ times as much as $h$.

Let the two films be at most $D$ apart at all times from $0$ to $T$. Then the speeds that the law gives for their pictures differ by at most $LD$, and after the time $t$ the corrected films are at most $Lt\,D$ apart. If $LT < 1$, this is a contraction, and for a short time we are nearly done.

But we want the whole future. Correct a second time. Now the distance at the time $s$ is not just "at most $D$". It is at most $Ls\,D$, which is very little at the beginning.

:::pause
How far apart can the films be after two corrections? And after $k$?
+++
$$\int_0^t L \cdot Ls\,D\,ds = \frac{(Lt)^2}2\,D .$$
Each correction multiplies by $L$ and integrates once more. After three we have $\frac{(Lt)^3}{2 \cdot 3}D$, and after $k$ corrections at most
$$\frac{(Lt)^k}{k!}\,D .$$
:::

:::aloud
$k!$ | k factorial
:::

And [$k!$ wins against the powers of every fixed number][^hump]. However long the time $T$ and however large $L$, some number of corrections *together* is a contraction. This [is enough][^power] for exactly one fixed point, if the space of films has no holes.

[^power]: Let $S^k$, which is $k$ corrections together, leave only $x$ alone. Then $S^k(Sx) = S(S^kx) = Sx$, so $S^k$ leaves $Sx$ alone too, and $Sx = x$. And what $S$ leaves alone, $S^k$ leaves alone too, so there is no other. See [what fixed points know](/read/dev.ana.contract.converse.what-fixed-points-know).

[^hump]: ![hump]
  $\frac{10^k}{k!}$ for $k = 0, 1, 2, \dots$ It grows to more than $2700$ before it falls. From $k = 25$ on it is less than $1$. In general, once $k$ is larger than $2LT$, each new factor $\frac{LT}k$ at least halves the term.

::drills step

::live ana-contract/correct-film

## The space of films

Let the distance of two films on the time from $0$ to $T$ be the largest distance between their pictures at the same time. Is this space complete?

Let $x_1, x_2, x_3, \dots$ be films such that from some place on *any two* are as close to each other as you like. At each single time their pictures come close to each other too, so they converge to some state $x(t)$. And they do so at all times together: if from some place on $|x_k(t) - x_m(t)| \le \varepsilon$ for all $t$, let $m$ grow, and $|x_k(t) - x(t)| \le \varepsilon$ for all $t$. So there is a limit. But is it a film, or might it have a jump?

:::pause
Let all pictures of $x_k$ be within $\varepsilon$ of those of $x$. How far apart can $x(s)$ and $x(t)$ be, if $s$ and $t$ are close?
+++
Go by way of $x_k$. From $x(s)$ to $x_k(s)$ is at most $\varepsilon$, from there to $x_k(t)$ is at most $\varepsilon$ if $s$ and $t$ are close, since $x_k$ is continuous, and from there to $x(t)$ is at most $\varepsilon$. Together that is at most $3\varepsilon$, for every $\varepsilon$. There is no jump.
:::

:::atom ana.contract.sup-norm | Films have no holes
The continuous functions from the interval $0 \le t \le T$ to $\mathbb R^n$, with the distance $\|x - y\| = \max_t |x(t) - y(t)|$, form a complete metric space.
:::

So the pieces fit together:

> If a law on $\mathbb R^n$ is tame, then for each first picture and for all time there is exactly one true film.

(We took the time from $0$ to $T$. The true film up to a later time continues the one up to $T$, because up to $T$ there is only one.)

And the past? A true film, played backwards, obeys the law $-F$, which is tame with the same $L$. So the present fixes the past as well. That is why one can calculate back from the tea.

## If the law is not so tame

Many laws are tame only as long as one does not go too far. For $x' = x^2$ we have $|p^2 - q^2| = |p + q|\,|p - q|$. This is at most $2R\,|p - q|$ while $p$ and $q$ stay between $-R$ and $R$, and no $L$ serves for all numbers.

:::pause
Check that $x(t) = \frac1{1 - t}$ solves $x' = x^2$, with $x(0) = 1$. What happens at the time $1$?
+++
$x'(t) = \frac1{(1 - t)^2} = x(t)^2$. Before the time $1$ the film grows beyond every bound. And up to each earlier time there is no other true film from $1$, because the films stay in a bounded piece, where the law is tame. So from this first picture there is no true film for all time, although the law is defined for all numbers.
:::

What we can do is to stay in a ball around the first picture, as long as we are sure not to leave it. If the speed is at most $M$, then up to the time $t$ [one gets no farther than $Mt$][^cone]. So in a ball of radius $r$ we are safe for the time $\frac rM$. The correction of a film in the ball stays in the ball, and since the ball is closed, films in it have limits in it. So all we said is true there. The law may also depend on the time; in the proof nothing changes.

[^cone]: ![cone]
  With a speed of at most $M$ a film stays between the two slanted lines, and in the box until the time $\frac rM$.

:::atom ana.contract.picard | Picard and Lindelöf: one future
Let $B$ be the closed ball in $\mathbb R^n$ with the centre $p$ and the radius $r > 0$. For $0 \le t \le c$, with $c > 0$, and $q$ in $B$ let the speed $F(t, q)$ be continuous, with $|F| \le M$ for some $M > 0$, and
$$|F(t, q) - F(t, q')| \le L\,|q - q'| .$$
Let $T$ be the smaller of $c$ and $\frac rM$. Then for $0 \le t \le T$ there is exactly one film in $B$ with $x'(t) = F(t, x(t))$ and $x(0) = p$.
:::

Could one do with less, and ask only that the speed is continuous?

:::atom ana.contract.false-unique | Is a continuous law enough?
Let $F : \mathbb R \to \mathbb R$ be continuous. Then there is at most one film $x$ with $x' = F(x)$ and $x(0) = 0$, for $0 \le t \le 1$.
:::

The backward bucket has answered this, with $F(h) = 2\sqrt{|h|}$. But one thing remains true. For a continuous law [there is always *some* true film](/atom/ana.contract.peano), at least for a short time. What may be lost is not the future, but that there is only one.

:::note
*Enough, not necessary.* The bucket that runs out is not tame either, and still it has only one future. For two true films $g$ and $h$ of it, $(g - h)^2$ has the derivative $-4(g - h)(\sqrt g - \sqrt h)$, which is never positive. So films that begin alike stay together. The number $L$ is one reason for a fixed future, and not the only one.
:::

::drills tame

## How far do two films part?

No thermometer is exact. Let $x$ and $y$ be two true films of one law, with first pictures that are a small distance $A$ apart. Let $u(t)$ be their distance at the time $t$. The speeds differ by at most $L\,u$, so

$$u(t) \le A + L\int_0^t u(s)\,ds .$$

The unknown $u$ stands on both sides again. We know what to do: put the right side into itself. If $u$ is at most $U$ from $0$ to $T$, we get one after the other

$$\begin{aligned} u(t) &\le A + Lt\,U, \\ u(t) &\le A + Lt\,A + \tfrac{(Lt)^2}2\,U, \\ u(t) &\le A + Lt\,A + \tfrac{(Lt)^2}2\,A + \tfrac{(Lt)^3}6\,U, \end{aligned}$$

and so on. The last term goes to $0$, as before. What remains is $A$ times the [series of $e^{Lt}$][^exp].

[^exp]: $e^z = 1 + z + \tfrac{z^2}2 + \tfrac{z^3}6 + \cdots$ The corrections of a constant film led to this series [for $x' = x$](/read/dev.ana.contract.banach.repeating-a-step).

:::atom ana.contract.gronwall | Bounded by one's own past
Let $u$ be a continuous real function for $0 \le t \le T$, let $A$ be a number and $L \ge 0$. If $u(t) \le A + L\int_0^t u(s)\,ds$ for all $t$, then $u(t) \le A\,e^{Lt}$ for all $t$.
:::

:::atom ana.contract.dependence | Small changes at the start
Let $|F(p) - F(q)| \le L\,|p - q|$ for all states $p$ and $q$. If $x$ and $y$ are true films, then $|x(t) - y(t)| \le |x(0) - y(0)|\,e^{Lt}$ for all $t \ge 0$ for which both are defined.
:::

This is a bound and not a prophecy. Two cups of tea become more and more alike. But play the film backwards, and their difference grows exactly like $e^t$. So one *can* calculate back to the hot tea, but the error of the thermometer grows with each hour that one goes back.

Played backwards, the bound also says how close two true films can come: at a later time $t$ they are still at least $|x(0) - y(0)|\,e^{-Lt}$ apart. Different true films of a tame law are never in the same state at the same time. Those of the bucket are.

::drills part

::live ana-contract/two-films

::proofs one-estimate

In all three arguments the unknown stands on both sides of an equation or an inequality, and is put into itself again and again. Each time one integrates, and each time the factorial gets a new factor. That there is *at most* one true film needs nothing else, not even that the space of films is complete. That there *is* one does.

## What is a state?

A weight on a spring swings to and fro. In suitable units its acceleration is $x'' = -x$. Take a photograph at the moment when it passes the middle. Does this fix the future?

No. It may be on its way up or on its way down. [Two films meet in one place and part again][^swing]. Have we refuted the theorem? We have taken the wrong thing for the state. If we count the place *and the speed* $v$ as the state, there is a law:

$$x' = v, \qquad v' = -x .$$

[^swing]: ![swing]
  Above, the places $\sin t$ and $-\sin t$: two films of the weight that cross. Below, the same two films as walks of the pair (place, speed), at each moment on opposite sides of a circle.

The speed of the pair $(x, v)$ is $(v, -x)$, and this law is tame, with $L = 1$. Now the theorem holds. So the theorem does not only answer a question. It tells us what to ask for: *a state is whatever one must know so that the future is fixed.*

::drills state

## Time moves the states

Let a law on $\mathbb R^n$ be tame, and let it not mention the clock. Follow each state $p$ for the time $t$, and call the state at which one arrives $\Phi_t(p)$. For negative $t$, follow it back. Two things are clear: $\Phi_0(p) = p$, and

$$\Phi_{s + t}(p) = \Phi_t(\Phi_s(p)) .$$

:::aloud
$\Phi_t(p)$ | phi t of p
:::

:::pause
Why is this clear?
+++
Let $x$ be the true film from $p$. Begin to watch only at the time $s$. What you see, $x(s + t)$, obeys the same law, since the law does not mention the clock, and its first picture is $\Phi_s(p)$. So it is *the* true film from there. There is only one.
:::

(If you do not know groups, skip this paragraph.) This is an old acquaintance. The real numbers, with addition, *act* on the states, and the true films run along the [orbits](/read/dev.grp.actions.decomposition-into-orbits.pieces). So they cut the space of states into pieces that do not overlap. And since the law does not mention the clock, no moment is marked as the beginning. The moments, moved by lengths of time, form a [torsor](/atom/grp.actions.torsor). The states of a film need not: a film may rest, or come back.

:::recall guess
This was your guess about the tea and the bucket. Can you now say it with one number?
:::

:::note
*Nothing in front of you.* Do not solve anything. You need one quantity, and one idea that you use infinitely often.
:::

:::write whole-proof proof | Only one film, with nothing in front of you
Let $|F(p) - F(q)| \le L\,|p - q|$ for all states $p$ and $q$, with $F$ continuous. Let $x$ and $y$ obey $x' = F(x)$ for $0 \le t \le T$, with $x(0) = y(0)$. Prove that $x = y$, without using the theorems of this page. Where does your proof break down for the backward bucket?
+++ hint
Let $u(t) = |x(t) - y(t)|$. Bound $u(t)$ by an integral of $u$.
+++ hint
$u$ has a largest value $U$. Put the bound $U$ into the integral, then the new bound, and so on.
+++
We have $x(t) - y(t) = \int_0^t \bigl(F(x(s)) - F(y(s))\bigr)ds$, because the first pictures are equal. So $u(t) \le L\int_0^t u(s)\,ds$. The continuous function $u$ has a largest value $U$.

If $u(t) \le \frac{(Lt)^k}{k!}\,U$ for all $t$, then $u(t) \le L\int_0^t \frac{(Ls)^k}{k!}\,U\,ds = \frac{(Lt)^{k+1}}{(k+1)!}\,U$. For $k = 0$ the bound is true, so it is true for all $k$. Since $\frac{(Lt)^k}{k!} \to 0$, we get $u(t) = 0$.

For $h' = 2\sqrt h$ there is no $L$ near $h = 0$. So already the inequality $u(t) \le L\int_0^t u(s)\,ds$ fails: for the films $0$ and $t^2$ it would say $t^2 \le \tfrac L3t^3$, which is false for small $t > 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To solve an equation with a derivative, integrate, and read the result as an instruction to correct a wrong guess.
- One step may be bad and many together good. Look at what becomes of the bound if you use it again.
- If a quantity is bounded by its own past, put the bound into itself.
- If the present does not fix the future, perhaps you have not written down the whole present.
- "There is only one" is a tool. If two things obey the same tame law and begin alike, they are the same.
:::

## Problems

The first one uses only that there is only one.

:::write addition proof | Addition formulas for nothing
Use the theorem of this page, and of $\sin$ and $\cos$ only that they have the derivatives $\cos$ and $-\sin$, and $\sin 0 = 0$ and $\cos 0 = 1$. Prove that $\sin(s + t) = \sin s\cos t + \cos s\sin t$ for all real $s$ and $t$. How does one get $e^{s + t} = e^s e^t$ in the same way?
+++ hint
Keep $s$ fixed. Both sides are functions of $t$. Which law do they obey?
+++
Fix $s$, and let $f(t)$ be the left side and $g(t)$ the right side. Then $f'' = -f$, and $g'' = -\sin s\cos t - \cos s\sin t = -g$. So the pairs $(f, f')$ and $(g, g')$ are true films of the law $(x, v)' = (v, -x)$. They begin alike: $f(0) = \sin s = g(0)$ and $f'(0) = \cos s = g'(0)$. There is only one true film from this state, for the future and for the past. So $f = g$.

For fixed $s$ both $e^{s + t}$ and $e^s e^t$ are true films of $x' = x$ that begin at $e^s$. (Compare $\Phi_{s + t} = \Phi_t \circ \Phi_s$: this is the same sentence.)
:::

:::write memory proof | A law with a memory
Sometimes the present depends on the whole past. Show that there is exactly one continuous function $u$ for $0 \le t \le T$ with
$$u(t) = 1 + \int_0^t (t - s)\,u(s)\,ds ,$$
however long $T$ is, and find it.
+++ hint
Let $(Su)(t)$ be the right side. For $0 \le s \le t \le T$ we have $0 \le t - s \le T$.
+++ hint
$u(t) = 1 + t\int_0^t u(s)\,ds - \int_0^t s\,u(s)\,ds$. Differentiate twice.
+++
If $u$ and $w$ are at most $D$ apart, then after $k$ corrections they are at most $\frac{(Tt)^k}{k!}D$ apart, because $t - s$ is at most $T$. For large $k$ this is a contraction of a complete space, and so $S$ has exactly one fixed point.

From the second hint $u'(t) = \int_0^t u(s)\,ds$ and $u'' = u$, with $u(0) = 1$ and $u'(0) = 0$. So the pair $(u, u')$ obeys the tame law $(x, v)' = (v, x)$. The pair of $\frac{e^t + e^{-t}}2$ and its derivative does so too, and begins alike. So $u(t) = \frac{e^t + e^{-t}}2$. In the same way one gets exactly one solution if $t - s$ is replaced [by any continuous function of $t$ and $s$](/atom/ana.contract.volterra).
:::

:::write wrong-law short | A law that is a little wrong
Let $x$ obey $x' = F(x)$, with $|F(p) - F(q)| \le L\,|p - q|$. A computer makes a film $y$ with the same first picture, whose speed is wrong by at most $\varepsilon$: $|y'(t) - F(y(t))| \le \varepsilon$, with $y'$ continuous. Give a bound for the distance of $x(t)$ and $y(t)$, for $0 \le t \le T$.
+++ hint
$y' - x' = \bigl(y' - F(y)\bigr) + \bigl(F(y) - F(x)\bigr)$.
+++
Let $u = |x - y|$. By the hint $u(t) \le \varepsilon t + L\int_0^t u(s)\,ds \le \varepsilon T + L\int_0^t u(s)\,ds$. So $u(t) \le \varepsilon T\,e^{Lt}$. If the time and $L$ are fixed, the computed film is as good as you like, if only $\varepsilon$ is small enough. For a long time this bound promises little, unless $\varepsilon$ is very small. Whether the error really grows is another question: for the tea it is never more than $\varepsilon$.
:::
