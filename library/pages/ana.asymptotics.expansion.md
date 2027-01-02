---
id: ana.asymptotics.expansion
status: draft
reading:
  - id: dev.ana.asymptotics.watson.stop-in-time
    says: How a series that converges nowhere calculates a number, and where one has to stop.
  - id: dev.ana.asymptotics.borel.what-falls-too-fast
    says: What the coefficients do not see, and why every list of coefficients occurs.
says: |-
  Let $\alpha_0 < \alpha_1 < \alpha_2 < \cdots$ be real numbers. One writes
  $$F(\lambda) \sim \sum_{k \ge 0}c_k\lambda^{-\alpha_k} \qquad (\lambda \to \infty)$$
  if for every $N$ there are $C$ and $\Lambda$ such that for all $\lambda \ge \Lambda$
  $$\Bigl|F(\lambda) - \sum_{k < N}c_k\lambda^{-\alpha_k}\Bigr| \le C\lambda^{-\alpha_N} .$$
  **If one stops, the error is at most of the size of the first power left out.** The series need not converge. The function determines the numbers $c_k$, but they do not determine the function.
needs: 'Nothing but limits. The numbers $C$ and $\Lambda$ may depend on $N$.'
techniques:
  - name: Take off one term after the other
    says: 'Find the leading term. Subtract it, multiply by the next power, and take the limit again. This always finds the coefficients, if there is an expansion.'
  - name: Put the equation into itself
    says: 'If $x$ is given by an equation, bring it to the form $x = $ (known) $+$ (small, with $x$ in it). Put a rough value on the right and get a better one on the left.'
  - name: Expand under the integral and keep the remainder
    says: 'Write the function under the integral as a finite sum and a remainder. Integrate both, and bound the remainder by the next term.'
neighbours:
  stronger:
    items:
      - atom: ana.asymptotics.watson
        name: Watson’s lemma
        says: 'An integral $\int_0^\infty e^{-\lambda t}f(t)\,dt$ has an expansion, and its coefficients are those of $f$ at $0$, each multiplied by a factorial.'
      - atom: ana.asymptotics.borel
        name: Every list occurs
        says: 'For every sequence $c_k$ there is a function with this expansion in powers of $\frac1\lambda$.'
  elsewhere:
    items:
      - atom: ana.asymptotics.eg-divergent
        name: A useful divergent series
        how: an example
        says: 'The sums of $\frac1\lambda - \frac1{\lambda^2} + \frac2{\lambda^3} - \frac6{\lambda^4} + \cdots$ come very near to an integral and then run away.'
      - atom: ana.asymptotics.false-derivative
        name: Differentiating term by term
        how: is not allowed
        says: 'A tiny function can tremble so fast that its derivative is not small.'
  confused:
    items:
      - name: A convergent series
        says: 'There $\lambda$ is fixed and the number of terms grows. Here the number of terms is fixed and $\lambda$ grows. If the series converges to $F$ for all large $\lambda$, it is also an expansion of $F$. The converse fails.'
      - name: The sum of the series is the function
        says: 'Even if the series converges, its sum may be another function. $e^{-\lambda}$ has the expansion $0 + 0 + \cdots$'
---

## A root that one can calculate in the head

:::note
*Two ways to the infinite.* For convergence one goes down a column: more and more terms. For an expansion one goes along a row: larger and larger $\lambda$.
:::

The equation $\tan x = x$ has one solution between $n\pi$ and $\bigl(n + \frac12\bigr)\pi$ for each $n \ge 1$. There is no formula for it. But for large $n$ the tangent has to be large, so the solution lies just before $q = \bigl(n + \frac12\bigr)\pi$. How far before?

Put $x = q - y$ with a small $y > 0$. Then $\tan x = \frac1{\tan y}$, and the equation says $\tan y = \frac1x$. So
$$x = q - \arctan\frac1x .$$
Here $x$ stands on both sides, but on the right it does hardly any harm. Put a rough value in and get a better one out:

- With $x \approx q$ on the right, $\arctan\frac1x \approx \frac1q$. So $x \approx q - \frac1q$.
- With this value $\frac1x \approx \frac1q + \frac1{q^3}$, and $\arctan s \approx s - \frac{s^3}3$. So $x \approx q - \frac1q - \frac1{q^3} + \frac1{3q^3} = q - \frac1q - \frac2{3q^3}$.

| $n$ | $q$ | $q - \frac1q$ | $q - \frac1q - \frac2{3q^3}$ | solution |
| --- | --- | --- | --- | --- |
| $1$ | $4.712389$ | $4.500182$ | $4.493812$ | $4.493409$ |
| $2$ | $7.853982$ | $7.726658$ | $7.725282$ | $7.725252$ |
| $10$ | $32.986723$ | $32.9564076$ | $32.95638906$ | $32.95638904$ |

This is an expansion in the sense of the definition, with $q$ in place of $\lambda$ and the exponents $-1, 1, 3, \dots$ The first power, $q^1$, even grows. Nothing in the definition forbids it.

::drills terms

## The move it allows

**One may calculate with the first few terms and knows the size of the error.** Sums and products of expansions in powers of $\frac1\lambda$ are formed as for polynomials. One never has to ask whether something converges.

## The proof, line by line

Why does a function have only one expansion with given exponents? Suppose that $c_0, c_1, \dots$ and $d_0, d_1, \dots$ both serve for $F$. Take a condition away, and say which line falls first.

::bench ana.asymptotics.expansion

## What it does not say

- *Whether the series converges.* For most of the interesting integrals it does not.
- *How large $C$ is.* It may grow with $N$ as fast as it likes. Then more terms help only for larger $\lambda$.
- *Which function is meant.* $F$ and $F + e^{-\lambda}$ have the same expansion.
- *Anything about the derivative.* $e^{-\lambda}\sin(e^\lambda)$ is tiny, and its derivative is not.

::drills meaning

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write lambert proof | A root of another kind
Let $x > 1$ be the solution of $x + \ln x = \lambda$ for large $\lambda$. Show that $x = \lambda - \ln\lambda + \frac{\ln\lambda}\lambda + r$ with $|r| \le C\bigl(\frac{\ln\lambda}\lambda\bigr)^2$. Why is this not an expansion in the sense of the definition, and what would you change in the definition?
+++ hint
$x = \lambda - \ln x$. First show $\frac\lambda2 \le x \le \lambda$ for large $\lambda$.
+++
As $\ln x > 0$, we have $x < \lambda$, so $\ln x < \ln\lambda$ and $x > \lambda - \ln\lambda$. Hence $x = \lambda(1 - s)$ with $0 < s < \frac{\ln\lambda}\lambda$, and for large $\lambda$ this is at most $\frac12$. Put this into the equation:
$$x = \lambda - \ln x = \lambda - \ln\lambda - \ln(1 - s) .$$
For $0 \le s \le \frac12$ we have $|{-\ln(1 - s)} - s| \le s^2$. And $s = \frac{\lambda - x}\lambda = \frac{\ln x}\lambda = \frac{\ln\lambda + \ln(1 - s)}\lambda$, so $\bigl|s - \frac{\ln\lambda}\lambda\bigr| \le \frac{2s}\lambda \le \frac{2\ln\lambda}{\lambda^2}$. Together $|r| \le \bigl(\frac{\ln\lambda}\lambda\bigr)^2 + \frac{2\ln\lambda}{\lambda^2}$, which is at most $3\bigl(\frac{\ln\lambda}\lambda\bigr)^2$ for $\lambda \ge e$.

The terms $\ln\lambda$ and $\frac{\ln\lambda}\lambda$ are not powers of $\lambda$. One could allow any list of functions $f_0, f_1, \dots$ in which each is small compared with the one before, $\frac{f_{k + 1}}{f_k} \to 0$. The proof that the coefficients are determined stays the same.
:::

:::write quotient proof | Dividing
Let $F(\lambda) \sim 1 + \frac{c_1}\lambda + \frac{c_2}{\lambda^2} + \cdots$. Show that $\frac1{F(\lambda)}$ has an expansion in powers of $\frac1\lambda$ too, and calculate its first three coefficients.
+++ hint
Write $F = P + R$ with a polynomial $P$ in $\frac1\lambda$ and $|R| \le C\lambda^{-N}$, and compare $\frac1F$ with $\frac1P$.
+++
For large $\lambda$ the values of $F$ and $P$ are near $1$, so at least $\frac12$ in size. Hence $\bigl|\frac1F - \frac1P\bigr| = \frac{|R|}{|F||P|} \le 4C\lambda^{-N}$. And $\frac1P$, with $h = \frac1\lambda$, is a quotient of polynomials in $h$ whose denominator is not $0$ at $h = 0$. So it has a Taylor series at $h = 0$, and its terms up to $h^{N - 1}$ leave an error of at most a constant times $h^N$. These terms do not depend on $N$, since multiplied by $P$ they must give $1$ step by step. This gives $1 - \frac{c_1}\lambda + \frac{c_1^2 - c_2}{\lambda^2} + \cdots$.
:::

:::write harmonic proof | From a sum
Let $H_n = 1 + \frac12 + \cdots + \frac1n$. It is known that $H_n - \ln n \sim \gamma + \frac{b_1}n + \frac{b_2}{n^2} + \cdots$ for whole numbers $n \to \infty$, with certain numbers $\gamma$ and $b_k$. Find $b_1$ and $b_2$ from $H_{n + 1} - H_n = \frac1{n + 1}$ alone.
+++ hint
Expand $\ln(n + 1) - \ln n$, $\frac1{n + 1}$ and the differences of the powers in powers of $\frac1n$ up to $\frac1{n^3}$.
+++
Let $D_n = H_n - \ln n$. Then $D_{n + 1} - D_n = \frac1{n + 1} - \ln\bigl(1 + \frac1n\bigr)$, which is
$$\Bigl(\frac1n - \frac1{n^2} + \frac1{n^3}\Bigr) - \Bigl(\frac1n - \frac1{2n^2} + \frac1{3n^3}\Bigr) + O\Bigl(\frac1{n^4}\Bigr) = -\frac1{2n^2} + \frac2{3n^3} + O\Bigl(\frac1{n^4}\Bigr) .$$
From the expansion the difference is $b_1\bigl(\frac1{n + 1} - \frac1n\bigr) + b_2\bigl(\frac1{(n + 1)^2} - \frac1{n^2}\bigr) + \cdots = -\frac{b_1}{n^2} + \frac{b_1 - 2b_2}{n^3} + O\bigl(\frac1{n^4}\bigr)$. The next term, with $b_3$, changes only by $O\bigl(\frac1{n^4}\bigr)$, and so does the error of the expansion after it. As an expansion has only one list of coefficients, $b_1 = \frac12$ and $\frac12 - 2b_2 = \frac23$, so $b_2 = -\frac1{12}$. The number $\gamma \approx 0.5772$ cannot be found in this way. It drops out of every difference.
:::
