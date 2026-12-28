---
id: dev.ana.steps.kept.two-planets
title: What must a step not lose?
status: draft
commission: the reading "what-must-step-keep" of the inquiry "small-steps" in docs/proposals/levels (issue 1645, lane c4)
checks: dev.ana.steps.kept.two-planets/checks/
mathematics: dev.ana.steps.kept.two-planets/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

Two programs calculate the same planet on a long ellipse around the sun. In the time that the true planet needs for one turn, [both need four hundred new values of the force][^count]. The first program uses a method of order $4$, the second one a method of order $2$.

The energy of the planet should not change. After the time of one turn it is off by $0.0001$ in the first program, and by less than a tenth of this in the second. We let them run.

| true turns | order $4$ | order $2$ |
|---|---|---|
| $10$ | $0.0011$ | $0.0005$ |
| $100$ | $0.011$ | $0.0009$ |
| $1000$ | $0.11$ | $0.0009$ |

The true energy is $-0.5$. After a thousand turns the first program has changed it by more than a fifth. Its energy goes up and down a little, but in the long run it sinks and sinks. The second program is [as good as after a hundred turns][^measured].

[^count]: The first one takes $100$ steps of the classical method with four questions, the second one $400$ steps of the method called leapfrog, which we shall meet below. Leapfrog also asks once at the very beginning, and it keeps the last force of a step for the next one.

[^measured]: These are results of one calculation, for an ellipse of eccentricity $0.6$: it starts at $(0.4, 0)$ with the speed $(0, 2)$, the push is $-\frac{q}{\|q\|^3}$, and a turn takes the time $2\pi$. At no time in the thousand turns is the energy of the second program off by more than $0.00092$.

:::write guess line
The bound for the error of a method contains $e^{LT}$, where $T$ is the time. For a thousand turns it says nothing. What else could keep a calculation near the truth?
:::

## A swing

A planet is complicated. Take the simplest thing that goes on for ever, a swing with the place $q$ and the speed $p$:

$$q' = p, \qquad p' = -q .$$

The point $(q, p)$ goes round on a circle, and $q^2 + p^2$ stays the same. Now calculate it with steps of length $h$. Euler's method gives $q_1 = q + hp$ and $p_1 = p - hq$.

:::pause
What does this step do to $q^2 + p^2$?
+++
$(q + hp)^2 + (p - hq)^2 = (1 + h^2)(q^2 + p^2)$, since the terms with $2hqp$ cancel.
:::

So a point other than $(0, 0)$ [moves outwards in every step][^spirals], whatever $h \ne 0$ is. With $h = \frac{1}{10}$ it is after $6283$ steps, the time of about a hundred true turns, more than $10^{13}$ times too far out. The implicit method, which takes both directions at the end of the step, divides by $1 + h^2$ in place of multiplying. With it the swing comes to rest.

[^spirals]: ![spirals]
  The swing in three calculations: outwards, inwards, and round and round.

Now change one letter. First calculate the new speed, and then use *it* for the place:

$$p_1 = p - hq, \qquad q_1 = q + h\,p_1 .$$

This costs nothing. It is still only [of order $1$][^first]. But if $0 < h < 2$, the points from any start other than $(0, 0)$ stay on a closed curve.

[^first]: It agrees with the true motion in the terms with $h$, but in general not in those with $h^2$. From $(1, 0)$ it gives $q_1 = 1 - h^2$, and the true value is $\cos h$, about $1 - \frac{h^2}{2}$.

:::pause
Some of the calculated points for $h = 1$ from $(1, 0)$ are $(0, -1)$, $(-1, -1)$, $(-1, 0)$, $(0, 1)$, $(1, 1)$. For which number $c$ does $q^2 + p^2 + c\,qp$ have the same value at all of them?
+++
At $(1, 0)$ it is $1$, and at $(1, 1)$ it is $2 + c$. So $c = -1$, and this works for all six points.
:::

:::atom ana.steps.oscillator | A swing that is wrong and never gets worse
Let $p_1 = p - hq$ and $q_1 = q + hp_1$. Then

$$q_1^2 + p_1^2 - h\,q_1p_1 = q^2 + p^2 - h\,qp .$$

Let $0 < h < 2$. From a start other than $(0, 0)$ the calculated points stay for ever on an ellipse around $0$, and $q^2 + p^2$ stays between $\frac{2 - h}{2 + h}$ and $\frac{2 + h}{2 - h}$ times its first value.
:::

To check the identity, use $q_1 - hp_1 = q$ and $p_1 + hq = p$: the left side is $q_1(q_1 - hp_1) + p_1^2 = q_1q + p_1^2 = q^2 + p_1(hq + p_1) = q^2 + p_1p$, and this is the right side.

The step does not keep the energy. It keeps something else exactly and for ever, and so [the energy stays between fixed bounds][^nearby]. For small $h$ these are close to its first value. That is worth more than a small error that adds up.

::live ana-steps/own-swing

[^nearby]: The energy of the swing is half of $q^2 + p^2$. For small $h$ the calculated points lie on an ellipse that is nearly the circle. But they do not go round in quite the right time, and this error adds up.

::drills swing

## Two shears

What does the better step have that Euler's step has not? Write it in two halves:

$$\begin{gathered} (q, p) \mapsto (q,\ p - hq), \\ (q, p) \mapsto (q + hp,\ p) . \end{gathered}$$

In the first half $q$ stands still, and $p$ is moved by an amount that depends only on $q$. In the second half it is the other way round. Each half is [a shear][^shear]. A shear does not change areas. And one can undo it: what was added depends only on the coordinate that is still there, so one can subtract it again.

[^shear]: ![shear]
  Each horizontal line is moved along itself. The area stays, as in [What does a map do to volume?](/read/dev.lin.det.maps.same-factor)

None of this needs a swing. The force may be any function of the place.

:::atom ana.steps.shears | Push, then drift
Let $a, b : \mathbb{R}^n \to \mathbb{R}^n$ be any maps, and let $q' = a(p)$, $p' = b(q)$. The step

$$p_1 = p + h\,b(q), \qquad q_1 = q + h\,a(p_1)$$

is a bijection of $\mathbb{R}^{2n}$. If $a$ and $b$ are continuously differentiable, it keeps volumes.
:::

For such $a$ and $b$ [the true motion keeps volumes too][^liouville], as long as it goes on. In Euler's step for the swing areas grow by the factor $1 + h^2$. So for $h \ne 0$ no closed curve around a region can be carried onto itself: the region inside would have to become larger and yet be the same.

[^liouville]: The derivative $M$ of the motion with respect to the start satisfies [$M' = AM$ with $M = 1$ at the beginning](/atom/geo.mechanics.flow-derivative). Here $A$ is the derivative of $(a(p), b(q))$. Its diagonal is $0$, since the change of $q$ does not depend on $q$, nor that of $p$ on $p$. As $(\det M)' = \operatorname{tr}(A)\det M = 0$, the determinant stays $1$.

:::note
*More than volume.* Suppose that the whole law comes from an energy, $a = \nabla K$ and $b = -\nabla U$ with twice continuously differentiable $K$ and $U$. Then the true motion [keeps something finer than volume](/atom/geo.mechanics.flow), a sum of areas. The step made of shears [keeps this too](/atom/ana.steps.shears).
:::

## Rounding, for once without loss

Real calculations round. Usually this destroys information: different numbers are rounded to the same one, and there is no way back. Look again at the shears. To $p$ we add an amount that is calculated from $q$. *Round only this amount*, to the grid on which all our numbers lie. How we round does not matter, as long as the same $q$ always gives the same amount.

:::pause
Can one still go back exactly, from $(q_1, p_1)$ to $(q, p)$?
+++
Yes. From $p_1$ calculate the rounded amount that was added to $q$, and subtract it. This gives exactly $q$. From $q$ calculate the rounded amount that was added to $p$, and subtract it.
:::

:::atom ana.steps.rounded | A rounded step that forgets nothing
Let $G$ be the points of $\mathbb{R}^n$ whose coordinates are whole multiples of a fixed unit, and let $\alpha, \beta : G \to G$ be any maps. The step

$$p_1 = p + \beta(q), \qquad q_1 = q + \alpha(p_1)$$

is a bijection of $G \times G$. If the calculated points stay in a bounded region, the calculation returns exactly to its start.
:::

The second part is an old friend. In a bounded region there are only finitely many grid points, so some point must come twice. As one can go back in only one way, [the first point to come twice is the start][^cycle]. The rounded step moves the points of its path in a cycle, like a permutation.

[^cycle]: This is why [a permutation is made of cycles](/read/dev.grp.permutations.cycle-decomposition.eight-shuffles). For a step that is not a bijection a path may have a tail that leads into a cycle and is never seen again.

Try it with the swing, with $h = \frac{1}{10}$ and whole numbers. Only [the amounts that are added are rounded][^ties]. From $(1000, 0)$ the calculation is back at $(1000, 0)$ for the first time after $1068$ steps. On the way its path has gone round $(0, 0)$ clockwise $17$ times, in slightly less time than the true swing needs for $17$ turns. One can let it run for ten thousand steps, undo them one by one as in the pause, and arrive exactly at $(1000, 0)$ again. With Euler's method, with steps of $\frac{1}{100}$ and no rounding at all, a thousand steps forward and a thousand back lead from $(1, 0)$ to about $(1.105, 0)$.

[^ties]: Each to the nearest whole number, and to the even one if two are equally near. With another rule for these cases the path can be another one. For every rule one can go back.

::live ana-steps/own-swing show=whole

::drills no-loss

## The same backwards

The second program of the beginning used a step that looks the same from both ends. It is called *leapfrog*: half a push, a drift, and half a push.

$$\begin{gathered} \tilde p = p + \tfrac h2b(q), \qquad q_1 = q + h\,a(\tilde p), \\ p_1 = \tilde p + \tfrac h2b(q_1) . \end{gathered}$$

It is made of shears, so all we have said is true of it. And there is something new: the step with $-h$ [undoes the step with $h$][^palindrome], if one calculates exactly. The true motion has this property too. It has a surprising consequence for the error.

[^palindrome]: Read the three lines from the bottom to the top. Subtracting is adding with $-h$. In the push followed by a drift the order would be reversed. With rounded amounts this needs a rounding that treats $x$ and $-x$ alike.

:::atom ana.steps.symmetric | A symmetric step has an even order
Let a step $\Phi_h$ depend smoothly on $h$ and on the point, with $\Phi_0(x) = x$ and $\Phi_{-h}(\Phi_h(x)) = x$. Suppose that the solution of $y' = f(y)$ through $x$, taken after the time $h$, minus $\Phi_h(x)$ is $c(x)h^{p+1}$ with a whole number $p \ge 1$, up to terms of size $h^{p+2}$, uniformly near each point. Here $c$ is continuous and not $0$ everywhere, and $f$ is smooth. Then $p$ is even.
:::

:::pause
Go forward with the true motion for the time $h$, and then back with the method. You arrive at $x + c\,h^{p+1}$, nearly. Why? And what does the formula say about a step of length $-h$?
+++
Take a point $x$ with $c(x) \ne 0$. After the true motion one stands $c\,h^{p+1}$ away from the point where the method would be. From that point the method leads exactly back to $x$, and going back hardly changes a small difference, since a short step is close to standing still, and so is its derivative to the identity. But the true motion back leads to $x$ itself. So for the step $-h$ the true motion minus the method is $-c\,h^{p+1}$, and by the formula it is $c\,(-h)^{p+1}$. (The formula is used at the point that the true motion has reached. There $c$ is nearly the same, as it is continuous.) The two agree only if $(-1)^{p+1} = -1$.
:::

So a symmetric step that has the order $1$ at all has at least the order $2$. Leapfrog gets this without asking for the force more than once in each step, apart from one question at the very beginning, since the force at the end of a step is used again at the beginning of the next one.

## What the planet keeps

For the planet the push always points to the sun. Look at the triangle with the corners sun, place, next place. Let $q$ be the place, seen from the sun, and $p$ the speed with which the planet drifts. The next place is $q + hp$, so the area of the triangle is $\tfrac{h}{2}\,|\det(q, p)|$ for $h > 0$. The push adds a multiple of $q$ to $p$, the drift adds a multiple of $p$ to $q$, and neither changes the determinant. So [all the triangles have the same area][^newton], and the calculated planet sweeps out equal areas in equal times. This is Kepler's second law, exactly, for every step size.

[^newton]: ![areas]
  A planet in pushes and drifts, with the sun as the common corner of all the triangles.

It is an old proof. Newton let the planet run straight on for a short time, gave it a push towards the sun, and let it run on again. He then made the pieces shorter and shorter. We may stop before that, and we have a good algorithm.

And the energy? For the swing we have a proof that its error stays bounded, if $0 < h < 2$. For the planet we have only seen it in an experiment, over a thousand turns.

In 1994 Giancarlo Benettin and Antonio Giorgilli [published a theorem][^interpolation] about steps that keep areas in this way. If such a step is short, it is almost exactly a piece of the true motion under a slightly different law. This other law has an energy of its own, close to the one we measure, and the calculated planet nearly keeps it. This explains why the energy stays good for a very long time, though not for ever, as long as the calculated planet neither comes too near to the sun nor runs far away.

[^interpolation]: G. Benettin and A. Giorgilli, "On the Hamiltonian interpolation of near to the identity symplectic mappings with application to symplectic integration algorithms", *Journal of Statistical Physics* 74 (1994). How the energy follows from it is told by L. Gauckler, E. Hairer and C. Lubich in "Dynamics, numerical analysis, and some geometry" (2017), section 2.4. This is told without a proof, and no argument leans on it.

:::recall guess
Has your idea come up?
:::

:::write whole-proof proof | Push and drift
Let $a, b : \mathbb{R} \to \mathbb{R}$ be continuously differentiable and $p_1 = p + h\,b(q)$, $q_1 = q + h\,a(p_1)$. Prove that the step is a bijection of the plane and that its derivative has the determinant $1$ everywhere. Where does the proof fail for $q_1 = q + h\,a(p)$, $p_1 = p + h\,b(q)$?
+++ hint
Treat the two shears one after the other.
+++
The step is the shear $(q, p) \mapsto (q, p + hb(q))$ followed by $(q, p) \mapsto (q + ha(p), p)$. The first one has the inverse $(q, p) \mapsto (q, p - hb(q))$, the second one $(q, p) \mapsto (q - ha(p), p)$. So the step is a bijection. The derivatives are
$$\begin{pmatrix} 1 & 0 \\ hb'(q) & 1 \end{pmatrix} \quad\text{and}\quad \begin{pmatrix} 1 & ha'(p) \\ 0 & 1 \end{pmatrix},$$
both with the determinant $1$. By the chain rule the derivative of the step is a product of two such matrices.

If both old values are used, the step is in general not made of two such shears. The derivative is $\begin{pmatrix} 1 & ha'(p) \\ hb'(q) & 1 \end{pmatrix}$ with the determinant $1 - h^2a'(p)b'(q)$. For the swing this is $1 + h^2$, and not $1$ if $h \ne 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Over many steps, ask whether small errors accumulate or stay within fixed bounds. Ask also what the true motion keeps, and look for a step that keeps the same or something near it.
- Add to one coordinate something that depends only on the others. This can always be undone, even if the amount is rounded before it is added.
- A symmetry can kill an error: what must be both even and odd is $0$.
- A result that looks right for a thousand turns is an experiment and not a proof.
:::

## Problems

::problem x.ana.steps.areas

:::write six proof | Back after six steps
Take the step $p_1 = p - hq$, $q_1 = q + hp_1$ with $h = 1$. Show that every point of the plane returns to its place after six steps. Then find an $h$ for which every point returns after four steps.
+++ hint
Write the step as a matrix $M$ with two rows. Which equation of degree $2$ does it satisfy?
+++
In the coordinates $(q, p)$ the matrix is $M = \begin{pmatrix} 1 - h^2 & h \\ -h & 1 \end{pmatrix}$, with the determinant $1$ and the trace $2 - h^2$. So $M^2 = (2 - h^2)M - 1$.

For $h = 1$ this is $M^2 = M - 1$. Then $M^3 = M^2 - M = -1$, and $M^6 = 1$.

For four steps it is enough that $M^2 = -1$. This is so for $2 - h^2 = 0$, that is $h = \sqrt2$. Then $M^4 = 1$.
:::
