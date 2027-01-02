---
id: ana.asymptotics.laplace
status: draft
reading:
  - id: dev.ana.asymptotics.laplace.copy-of-a-copy
    says: How a strip of paper that is copied again and again leads to the theorem and to Stirling's formula.
  - id: dev.ana.asymptotics.edge.just-past-the-border
    says: What changes if the highest point stands at an end of the interval.
  - id: dev.ana.asymptotics.involutions.who-is-watching
    says: What to do if the highest point moves away while the number grows.
says: |-
  Let $\varphi$ and $g$ be continuous real functions on $[a, b]$, and let $c$ be a point inside the interval with $\varphi(t) < \varphi(c)$ for all $t \ne c$. Let $\varphi$ have a continuous second derivative near $c$, with $\varphi''(c) < 0$.

  Then for $\lambda \to \infty$
  $$\sqrt\lambda\,e^{-\lambda\varphi(c)}\int_a^bg(t)\,e^{\lambda\varphi(t)}\,dt \to g(c)\sqrt{\frac{2\pi}{|\varphi''(c)|}} .$$
  **Only the highest point counts: its height, its width, and the value of $g$ there.**
needs: 'The [area under the bell](/atom/ana.integral.gaussian) $e^{-u^2/2}$ is $\sqrt{2\pi}$. For the proof one also takes a limit under an integral, with a [bound that serves for all $\lambda$](/atom/ana.measure.dominated).'
techniques:
  - name: Turn a power into an exponential
    says: 'Write $f(t)^n$ as $e^{n\ln f(t)}$. Then look for the highest point of $\ln f$, which is the highest point of $f$.'
  - name: Enlarge until something remains
    says: 'Put $t = c + \frac u{\sqrt\lambda}$. If the second derivative is $0$ too, try another power of $\lambda$: the one for which the exponent comes to rest.'
  - name: Bring the top to rest
    says: 'If the highest point depends on the large number, as for $x^ne^{-x}$, look for a substitution that makes it a fixed place. Often $x = nt$ does it.'
  - name: Compare with the same integral without $g$
    says: 'The quotient of the integrals with $g$ and without $g$ tends to $g(c)$. This needs no derivative at all.'
neighbours:
  same:
    items:
      - atom: ana.asymptotics.edge
        name: The highest point at an end
        says: 'If $\varphi$ has a slope other than $0$ there, the width is $\frac1\lambda$ and not $\frac1{\sqrt\lambda}$. With the slope $0$ one gets half of the bell.'
  stronger:
    items:
      - atom: ana.asymptotics.watson
        name: All further terms
        says: 'Watson’s lemma gives a whole expansion in powers of $\frac1\lambda$, if $g$ has a Taylor series at the end point.'
      - atom: ana.asymptotics.saddle
        name: In the complex plane
        says: 'For holomorphic $\varphi$ and a path that one may move. The highest point of the path becomes a saddle.'
  elsewhere:
    items:
      - atom: ana.asymptotics.stationary-phase
        name: Waves instead of hills
        how: 'the same formula, with $i\lambda$'
        says: 'For $e^{i\lambda\varphi}$ all places have the same size. The place where $\varphi$ stands still wins, because elsewhere the waves cancel.'
      - atom: prob.limits.clt
        name: The central limit theorem
        how: the same enlargement
        says: 'A large power of a characteristic function, enlarged by $\sqrt n$ around its highest point, becomes a bell.'
      - atom: ana.asymptotics.involutions
        name: Counting pairs
        how: used there
        says: 'The number of ways to form pairs among $n$ people is an integral whose highest point runs away.'
  confused:
    items:
      - name: The difference tends to zero
        says: 'The theorem speaks of the quotient, if $g(c) \ne 0$. For $n!$ the difference from Stirling’s formula even tends to infinity.'
      - name: The integral is about its highest value
        says: 'The highest value of $e^{\lambda\varphi}$ is $e^{\lambda\varphi(c)}$. The integral is smaller by the width, a factor of the size $\frac1{\sqrt\lambda}$.'
---

## Three integrals in three lines

:::note
![needle]
*The same lamp.* The powers of $\frac1{1 + t^2}$, below enlarged by $\sqrt n$.
:::

How large is $\displaystyle\int_{-\pi/2}^{\pi/2}\cos^nt\,dt$ for large $n$? Write $\cos^nt = e^{n\ln\cos t}$. The highest point is $0$, and $\ln\cos t = -\frac{t^2}2 + \cdots$, so $\varphi''(0) = -1$. The answer is $\sqrt{\frac{2\pi}n}$.

How probable is it to get exactly $m$ heads in $2m$ throws of a coin? The chance is $\frac1{4^m}\binom{2m}m$, and this is $\frac1\pi$ times the integral above for $n = 2m$. So it is about $\frac1\pi\sqrt{\frac{2\pi}{2m}} = \frac1{\sqrt{\pi m}}$.

| $m$ | true chance | $\frac1{\sqrt{\pi m}}$ | quotient |
| --- | --- | --- | --- |
| $5$ | $0.24609$ | $0.25231$ | $0.9754$ |
| $50$ | $0.07959$ | $0.07979$ | $0.9975$ |
| $500$ | $0.025225$ | $0.025231$ | $0.99975$ |

And where does a point lie that is thrown on $[a, b]$ at random, with chances in proportion to $e^{\lambda\varphi}$? Almost surely near $c$, and its distance from $c$, multiplied by $\sqrt\lambda$, is distributed like a bell of the width $\frac1{\sqrt{|\varphi''(c)|}}$. This is the same calculation, with an interval of $u$ in place of the whole line.

::drills quick

## The move it allows

**To estimate an integral with a large exponent, look at one point.** Find the highest place of the exponent, and calculate two numbers there: the height and the second derivative. All the rest of the function may be as complicated as it likes.

## The proof, line by line

Everything is multiplied by $\sqrt\lambda\,e^{-\lambda\varphi(c)}$, and $\kappa$ stands for $|\varphi''(c)|$. Take a condition away, and say which line falls first.

::bench ana.asymptotics.laplace

## What it does not say

- *How good the formula is for your $\lambda$.* The theorem gives a limit. If $\varphi$ and $g$ have more derivatives, the relative error is of the size $\frac1\lambda$.
- *Nothing if $g(c) = 0$.* Then it says only that the limit is $0$. One has to look at the next term of $g$.
- *Nothing about unbounded intervals.* There one needs a reason of one's own why far places do not count.

:::write twice proof | Exactly twice as much
On the whole line take $\varphi(t) = -\frac{t^2}{1 + t^4}$ and $g(t) = \frac1{1 + t^2}$. The only highest point is $0$, and $\varphi''(0) = -2$. So the formula would give $\sqrt{\frac\pi\lambda}$. Show that the integral is about *twice* as large.
+++ hint
What does the substitution $t = \frac1s$ do with $\varphi$ and with $\frac{dt}{1 + t^2}$?
+++
$\varphi(\frac1s) = -\frac{s^{-2}}{1 + s^{-4}} = \varphi(s)$, and $\frac{dt}{1 + t^2}$ becomes $-\frac{ds}{1 + s^2}$. So the part with $|t| > 1$ is exactly as large as the part with $|t| < 1$. On $[-1, 1]$ the theorem holds, as $\varphi$ falls strictly from $0$ to both sides there. It gives $\sqrt{\frac\pi\lambda}$. So the whole is about $2\sqrt{\frac\pi\lambda}$. For $\lambda = 50$ it is $0.4968$, and $2\sqrt{\frac\pi{50}} = 0.5013$.

Far away $\varphi$ comes as near to its highest value as one likes. There is a second hill at infinity.
:::

::drills limits

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write mean proof | Without any derivative
Let $\varphi$ and $g$ be continuous on $[a, b]$, and let $c$ be the only point where $\varphi$ is largest. Nothing is said about derivatives, and $c$ may be an end point. Show that
$$\frac{\int_a^bg\,e^{\lambda\varphi}\,dt}{\int_a^be^{\lambda\varphi}\,dt} \to g(c) .$$
+++ hint
The left side is an average of values of $g$. Which part of the weight lies at points where $g$ differs from $g(c)$ by more than $\varepsilon$?
+++
Let $\varepsilon > 0$. Choose $\delta > 0$ with $|g(t) - g(c)| \le \varepsilon$ for $|t - c| < \delta$. For the other $t$ we have $\varphi(t) \le \varphi(c) - \eta$ with some $\eta > 0$, by compactness. (If there are no other $t$, we are done.) Near $c$ there is an interval of a length $\ell > 0$ on which $\varphi \ge \varphi(c) - \frac\eta2$. So the weight of the far points, divided by the whole weight, is at most
$$\frac{(b - a)\,e^{\lambda(\varphi(c) - \eta)}}{\ell\,e^{\lambda(\varphi(c) - \eta/2)}} = \frac{b - a}\ell\,e^{-\lambda\eta/2} \to 0 .$$
Hence the average differs from $g(c)$ by at most $\varepsilon + 2\max|g| \cdot \frac{b - a}\ell e^{-\lambda\eta/2}$, and this is less than $2\varepsilon$ for large $\lambda$.
:::

:::write next-term proof | The next term
Let $\varphi$ and $g = 1$ satisfy the conditions, and let $\varphi$ have derivatives of every order near $c$. With $\kappa = |\varphi''(c)|$ the quotient of the integral and the formula is $1 + \frac k\lambda + O\bigl(\frac1{\lambda^2}\bigr)$. Find $k$. Test it with $\varphi(t) = \ln t - t$ and Stirling's formula. (Take for granted that one may integrate term by term.)
+++ hint
Under the glass the exponent is $-\frac\kappa2u^2 + \frac{\varphi^{(3)}(c)}{6\sqrt\lambda}u^3 + \frac{\varphi^{(4)}(c)}{24\lambda}u^4 + \cdots$. Expand $e$ to the last two terms. The averages of $u^4$ and $u^6$ over the bell $e^{-\kappa u^2/2}$ are $\frac3{\kappa^2}$ and $\frac{15}{\kappa^3}$.
+++
With $p = \varphi^{(3)}(c)$ and $q = \varphi^{(4)}(c)$ the factor beside the bell is
$$1 + \frac p{6\sqrt\lambda}u^3 + \frac1\lambda\Bigl(\frac q{24}u^4 + \frac{p^2}{72}u^6\Bigr) + \cdots .$$
The odd power $u^3$ has the average $0$, and so has all that stands with $\lambda^{-3/2}$. So
$$k = \frac q{24}\cdot\frac3{\kappa^2} + \frac{p^2}{72}\cdot\frac{15}{\kappa^3} = \frac q{8\kappa^2} + \frac{5p^2}{24\kappa^3} .$$
For $\ln t - t$ at $c = 1$ we have $\kappa = 1$, $p = 2$ and $q = -6$. So $k = -\frac34 + \frac56 = \frac1{12}$, and $n! \approx \sqrt{2\pi n}\bigl(\frac ne\bigr)^n\bigl(1 + \frac1{12n}\bigr)$. For $n = 5$ this is $119.99$.
:::

:::write two-tops proof | Two tops of the same height
Let $\varphi$ be largest at exactly two inner points $c_1$ and $c_2$, with $\varphi(c_1) = \varphi(c_2)$ and negative second derivatives. What takes the place of the formula? A point is thrown at random with chances in proportion to $e^{\lambda\varphi}$. With which chance is it near $c_1$, for large $\lambda$?
+++ hint
Cut the interval between the two points.
+++
On each piece the theorem applies. So the limit is $\sqrt{2\pi}\Bigl(\frac{g(c_1)}{\sqrt{\kappa_1}} + \frac{g(c_2)}{\sqrt{\kappa_2}}\Bigr)$ with $\kappa_j = |\varphi''(c_j)|$. With $g = 1$ on one piece and $0$ on the other, the chance to be near $c_1$ tends to $\frac{\sqrt{\kappa_2}}{\sqrt{\kappa_1} + \sqrt{\kappa_2}}$. If the heights are equal, the width decides after all: the broader top gets more.
:::

:::write plane-bell proof | In the plane
Let $H$ be a symmetric $2 \times 2$ matrix with positive eigenvalues, and let $D$ be a closed disc around $0$. Show that $\lambda\int_De^{-\lambda\langle Hx, x\rangle/2}\,dx \to \frac{2\pi}{\sqrt{\det H}}$. What is the formula in $n$ dimensions?
+++ hint
Turn the axes into the directions of the eigenvectors.
+++
With $x = \frac y{\sqrt\lambda}$ the factor $\lambda$ disappears, and the disc grows to the whole plane. So the limit is $\int e^{-\langle Hy, y\rangle/2}\,dy$ over the plane. In coordinates along the eigenvectors, which are orthogonal, this is $\int e^{-h_1y_1^2/2}\,dy_1 \cdot \int e^{-h_2y_2^2/2}\,dy_2 = \sqrt{\frac{2\pi}{h_1}}\sqrt{\frac{2\pi}{h_2}}$, and $h_1h_2 = \det H$. In $n$ dimensions one gets $\frac{(2\pi)^{n/2}}{\sqrt{\det H}}$, with $\lambda^{n/2}$ in front.
:::
