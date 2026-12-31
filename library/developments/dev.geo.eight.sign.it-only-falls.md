---
id: dev.geo.eight.sign.it-only-falls
title: Why is one of the two always larger?
status: draft
commission: the reading "why-is-the-sign-right" of the inquiry "nothing-better" in docs/proposals/levels
mathematics: dev.geo.eight.sign.it-only-falls/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Two functions on $\mathbb R^8$ are ready, $f_+$ and $f_-$. The Fourier transform keeps the first one and changes the sign of the second one. They come from two functions $\varphi$ and $\psi$ on the upper half-plane, and [both formulas can be written down][^two]. What is still missing is one number. We look for a $c$ such that

[^two]: They are $\varphi = \frac{(E_2E_4 - E_6)^2}\Delta$ and $\psi = 128\left(\frac{U + V}{W^2} + \frac{U - W}{V^2}\right)$, with [these modular forms](/atom/nt.modforms.level-two) and [Eisenstein series](/atom/nt.modforms.eisenstein-two). How one finds them is [a story of its own](/read/dev.geo.eight.paths.four-ways-to-i).

$$g = f_+ - c\,f_- , \qquad \hat g = f_+ + c\,f_-$$

have the right signs: $g$ nowhere positive for $|x| \ge \sqrt2$, and $\hat g$ nowhere negative at all. Then [no packing of balls in eight dimensions can be denser than the lattice $E_8$][^bound], if also $g(0) = \hat g(0) > 0$.

[^bound]: By [the bound of Cohn and Elkies](/atom/geo.eight.linear-bound) no packing is denser than $V_8\left(\frac{\sqrt2}2\right)^8\frac{g(0)}{\hat g(0)} = \frac{V_8}{16}$. This is the density of $E_8$, whose shortest vectors have the length $\sqrt2$.

:::write guess line
We are free to choose $c$. How many good choices do you expect: many, one, or perhaps none? Guess in one line, with a reason.
:::

## Signs that one can read

Let $s = |x|^2$. For $s > 2$ both functions are [a square multiplied by an integral](/atom/geo.eight.double-zeros),

$$f_\pm(x) = 4\sin^2\left(\frac{\pi s}2\right)\int_0^\infty \Phi_\pm(it)\,e^{-\pi st}\,dt .$$

The square is nowhere negative, and neither is the exponential function. So the sign is decided by the weights, and these are

$$\Phi_+(it) = -t^2\varphi\left(\frac it\right), \quad \Phi_-(it) = t^2\psi\left(\frac it\right).$$

[Both $\varphi$ and $\psi$ are positive on the imaginary axis][^positive]. So for $g$ there is nothing to do. Its weight $\Phi_+ - c\,\Phi_-$ is negative for every $c \ge 0$, and $g(x) \le 0$ for $|x| > \sqrt2$, and by continuity for $|x| = \sqrt2$ as well.

[^positive]: $\varphi$ is a square divided by $\Delta$, and $E_2E_4 - E_6 = 720\sum n\,\sigma_3(n)q^n$ is positive for $q = e^{-2\pi t}$. And $\psi = \frac{128\,U(2U^2 + 5UW + 5W^2)}{V^2W^2}$, where $U, V, W$ are positive.

The transform is the hard part. Its weight is $t^2\left(c\,\psi - \varphi\right)$ at $\frac it$. So $\hat g$ will be nowhere negative beyond $\sqrt2$, if

$$\varphi(it) < c\,\psi(it) \quad\text{for all } t > 0 .$$

That looks easy. Take $c$ large enough!

::live geo-eight/constant

## Only one constant

With a large $c$ something goes wrong on the other side of $\sqrt2$, for shorter vectors. High up on the axis the weights are nearly

$$\Phi_+(it) \approx -\frac{36}{\pi^2}\,e^{2\pi t}, \qquad \Phi_-(it) \approx e^{2\pi t} .$$

So in $\hat g$ stands $\left(c - \frac{36}{\pi^2}\right)e^{2\pi t}$, and the integral of $e^{2\pi t}e^{-\pi st}$ is $\frac1{\pi(s - 2)}$. This changes its sign at $s = 2$. The square in front is nearly $\pi^2(s - 2)^2$ there. Together

$$\hat g(x) \approx \pi\left(c - \frac{36}{\pi^2}\right)(s - 2) \quad\text{for } s \text{ near } 2 .$$

If $c$ is too small, $\hat g$ is [negative just above $s = 2$, and if $c$ is too large, just below][^jump]. There is one constant for which it does not cross the line, $c = \frac{36}{\pi^2} = 3.6475\dots$

[^jump]: ![jump]

::drills constant

With this constant the terms $e^{2\pi t}$ in the weight cancel. What remains is nearly $\frac{8640}\pi t - \frac{12960}{\pi^2}$ for large $t$, and so the integral converges for all $s > 0$. The formula for $\hat g$ now speaks of all vectors but $0$, and not only of the long ones. If the weight is positive, then $\hat g$ is nowhere negative.

So the whole question is this: is $\varphi(it) < \frac{36}{\pi^2}\,\psi(it)$ for all $t > 0$?

## No room at the end

Put $t \to 0$. Then $\frac it$ is high up, where the weights are known, and [the quotient $\frac\varphi\psi$ tends to $\frac{36}{\pi^2}$][^falls]. The inequality that we want to prove becomes an equality in the limit.

[^falls]: ![falls]
  The quotient $\frac{\varphi(it)}{\psi(it)}$. At $t = \frac12$ it is $3.633$, and at $t = 1$ it is $1.964$.

This is bad news for anyone who wants to calculate. For any $t$ that is not small one can compute both sides and see that there is room between them. But towards $0$ the room vanishes, and no number of digits is enough by itself. In the first proof, from 2016, Maryna Viazovska replaced the functions near each end by finitely many terms of the right series, estimated the error, and let a computer check with intervals what was left.

But look at the picture. The quotient seems to do the simplest thing possible: it only falls. If this is true, everything is proved at once. A quotient that falls as $t$ grows, and has the limit $\frac{36}{\pi^2}$ at $0$, is smaller than this for all $t > 0$.

::drills falling

## It only falls

Dividing both functions by the same thing does not change the quotient. [Without the common factor][^common] we have

$$\begin{aligned} \frac\varphi\psi &= \frac{2F}G, \qquad F = A^2, \\ A &= E_2E_4 - E_6, \\ G &= U^3(2U^2 + 5UW + 5W^2) . \end{aligned}$$

[^common]: $\varphi = \frac F\Delta$, and $\psi = \frac{128\,G}{(UVW)^2} = \frac G{2\Delta}$, because $256\Delta = (UVW)^2$.

Take the derivative along the axis. For a function of $z$ let $Df = \frac1{2\pi i}f'$, which multiplies $e^{2\pi inz}$ by $n$. For $z = it$ the derivative by $t$ is $-2\pi Df$. So the quotient falls if

$$DF \cdot G - F \cdot DG > 0 .$$

The derivative of a modular form is not quite one. But one knows exactly what it is.

:::atom nt.modforms.derivatives | Derivatives that stay in the family
$$\begin{aligned} DE_2 &= \tfrac1{12}(E_2^2 - E_4) \\ DE_4 &= \tfrac13(E_2E_4 - E_6) \\ DE_6 &= \tfrac12(E_2E_6 - E_4^2) \\ DU &= \tfrac16E_2U + \tfrac16U(U + 2W) \\ DW &= \tfrac16E_2W - \tfrac16W(2U + W) \end{aligned}$$
:::

So the derivatives of $F$ and of $G$ are again made of the same few letters. Write $J = U + 2W$. One finds

$$\begin{aligned} DF &= \tfrac56E_2F + \tfrac56A\,(E_4^2 - E_2E_6), \\ DG &= \tfrac56E_2G + \tfrac53U^3JE_4 . \end{aligned}$$

Both begin with $\tfrac56E_2$, and so these first terms cancel in $DF \cdot G - F \cdot DG$. The rest is

$$\tfrac56AU^3\Bigl((E_4^2 - E_2E_6)(E_4 + J^2) - 2AE_4J\Bigr) ,$$

because $G = U^3(E_4 + J^2)$. Large brackets rarely have a sign that one can see. This one falls apart into factors.

:::pause
Everything in the bracket can be written with $E_2$, $E_4$, $J$ and $m = VW$. Use $J^2 = E_4 + 3m$ and $E_6 = \frac12J(3m - 2E_4)$, and collect the terms with $E_2$ and those without.
+++
Without $E_2$: $E_4^2(E_4 + J^2) + 2E_4E_6J = E_4\bigl(E_4(2E_4 + 3m) + (E_4 + 3m)(3m - 2E_4)\bigr) = 9m^2E_4$.

With $E_2$: $-E_6(E_4 + J^2) - 2E_4^2J = -\frac12J\bigl((3m - 2E_4)(3m + 2E_4) + 4E_4^2\bigr) = -\frac92m^2J$.

Together the bracket is $9m^2\left(E_4 - \frac12E_2J\right)$.
:::

So

$$\begin{aligned} &DF \cdot G - F \cdot DG \\ &\quad = \tfrac{15}2AU^3V^2W^2\left(E_4 - \tfrac12E_2J\right) . \end{aligned}$$

On the imaginary axis $A$, $U$, $V$ and $W$ are positive. Only the last bracket is left, and because $4E_4 = J^2 + 3U^2$ it is

$$E_4 - \tfrac12E_2J = \tfrac34U^2 + \tfrac14J\,(J - 2E_2) .$$

Now $E_2 = 1 - 24q - \cdots$ is smaller than $1$, and $J = V + W = 2 + 48p^2 + \cdots$ is larger than $2$, where $p = e^{-\pi t}$. Both terms are positive. The quotient only falls.

:::atom geo.eight.inequality | One is always larger
For all $t > 0$ we have $0 < \varphi(it) < \frac{36}{\pi^2}\,\psi(it)$.
:::

No number had to be estimated. This way was found by Seewoo Lee in 2024, eight years after the first proof.

::drills product

## The theorem

There remains the value at $0$. For small $s$ the weight $\frac{8640}\pi t$ decides. Its integral against $e^{-\pi st}$ is $\frac{8640}{\pi^3s^2}$, and the square in front is nearly $\pi^2s^2$. So $\hat g(0) = \frac{8640}\pi$. The function $f_-$ is $0$ at the point $0$, since in its weight nothing grows like $t$. Therefore $g(0) = f_+(0) = \hat g(0)$.

:::atom geo.eight.magic | The function for eight dimensions
The function $g = f_+ - \frac{36}{\pi^2}f_-$ on $\mathbb R^8$ is continuous and decreases like $e^{-\sqrt2\pi|x|}$ or faster, and so does $\hat g = f_+ + \frac{36}{\pi^2}f_-$. Moreover $g(x) \le 0$ for $|x| \ge \sqrt2$, $\hat g(x) \ge 0$ for all $x$, and $g(0) = \hat g(0) = \frac{8640}\pi$.
:::

Now put it into the bound of Cohn and Elkies, with $r = \sqrt2$. The unit ball in eight dimensions has the volume $\frac{\pi^4}{24}$, and $\left(\frac{\sqrt2}2\right)^8 = \frac1{16}$.

:::atom geo.eight.theorem | No denser packing in eight dimensions (Viazovska)
Every packing of equal balls in $\mathbb R^8$ has at most the density $\frac{\pi^4}{384} = 0.2536\dots$ The lattice $E_8$, with balls of the radius $\frac{\sqrt2}2$, has this density.
:::

[Three quarters of the space stay empty][^share], and nobody will ever do better. It is known for $24$ dimensions too, where a lattice of John Leech takes the place of $E_8$. The proof has the same shape, and it was found within weeks of this one. In three dimensions the greatest density is known as well, but by quite another proof, and this way of counting gives a bound there that is a little too large. And for the plane, where one has known since long that the hexagonal arrangement is best, nobody has found a function like $g$, as far as we know in December 2026.

[^share]: ![share]
  The greatest density in $1$, $2$, $3$, $8$ and $24$ dimensions. In $24$ it is $0.0019\dots$, too little to be seen.

:::recall guess
This was your guess. Did you expect that the choice is forced?
:::

:::write sign-proof proof | The constant, with nothing in front of you
Let $\hat g = f_+ + c\,f_-$. Explain why $\hat g$ takes negative values if $c \ne \frac{36}{\pi^2}$, and how one concludes from a falling quotient that it takes none if $c = \frac{36}{\pi^2}$.
+++ hint
Which term of the weight is the largest for large $t$? What is its integral?
+++ hint
Where is the limit of $\frac\varphi\psi$ equal to $\frac{36}{\pi^2}$?
+++
For large $t$ the weight of $\hat g$ is $\left(c - \frac{36}{\pi^2}\right)e^{2\pi t}$ and terms that grow at most like $t$. For $s$ near $2$ the integral is therefore $\frac{c - 36/\pi^2}{\pi(s - 2)}$ and a bounded term, and this remains true for $s < 2$ for the function $\hat g$ itself, since both sides are holomorphic in $s$. The factor in front is nearly $\pi^2(s - 2)^2$. So $\hat g$ has a simple zero at $s = 2$ if $c \ne \frac{36}{\pi^2}$, and it is negative on one side.

If $c = \frac{36}{\pi^2}$, the integral converges for all $s > 0$. The weight is $t^2(c\,\psi - \varphi)$ at $\frac it$. As $t \to 0$, the quotient $\frac{\varphi(it)}{\psi(it)}$ tends to $c$, and it falls when $t$ grows. So it is smaller than $c$ for all $t > 0$, and the weight is positive. Hence $\hat g(x) \ge 0$ for $x \ne 0$, and by continuity for $x = 0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A square in front of an integral leaves the sign to what is under the integral.
- If an inequality becomes an equality at one end, no calculation with finitely many digits proves it there. Look for something that only falls or only rises.
- For a quotient of two functions the sign of $F'G - FG'$ decides. If both belong to the same family, a great deal cancels.
- To see that something is positive, write it as a product of things that are positive.
- A constant with a strange value is often a limit.
:::

## Problems

:::write another-quotient proof | A quotient that only falls
Prove that $\frac{x}{e^x - 1} < 1$ for all $x > 0$, by showing that the quotient falls and finding its limit at $0$. What is the counterpart of the bracket whose sign had to be seen?
+++ hint
The derivative has the sign of $e^x - 1 - xe^x$.
+++
The limit at $0$ is $1$, since $\frac{e^x - 1}x$ tends to the derivative of $e^x$ at $0$. The derivative of the quotient is $\frac{e^x - 1 - xe^x}{(e^x - 1)^2}$. The numerator is $0$ at $x = 0$ and has the derivative $-xe^x < 0$. So it is negative for $x > 0$, the quotient falls, and it is smaller than its limit. The counterpart of the bracket is $xe^x - e^x + 1$.
:::

::problem x.geo.eight.zeros
