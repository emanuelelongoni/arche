---
id: ana.ends.tones
status: draft
reading:
  - id: dev.ana.ends.tones.half-turns
    says: How one shoots from one end of a rope, and why the bellies are counted one, two, three.
says: |-
  Let $p, w > 0$ on $[a, b]$, with $p'$, $q$ and $w$ continuous, and let there be a condition $\alpha u + \beta u' = 0$ at each end, with real numbers that are not both $0$. A number $\lambda$ is an **eigenvalue** if some $u \ne 0$ satisfies both conditions and
  $$-(pu')' + qu = \lambda wu .$$

  (a) All eigenvalues are real. They form a sequence $\lambda_1 < \lambda_2 < \cdots$ with $\lambda_n \to \infty$.

  (b) For $\lambda_n$ there is only one function $u_n$, up to factors. It is real, up to a factor, and has exactly $n - 1$ zeros in $(a, b)$.

  (c) $\int_a^bw\,u_nu_m\,dx = 0$ for $n \ne m$.

  (d) Between two neighbouring zeros of $u_n$ in $[a, b]$ there is a zero of $u_{n + 1}$.
needs: '[A problem with two ends](/atom/ana.ends.problem), and that [value and slope at one point](/atom/ana.ends.one-end) fix a solution.'
techniques:
  - name: Shoot
    says: 'You look for a solution with a condition at each end. Satisfy only the first one, let a parameter run, and see when the second one is hit.'
  - name: Follow the angle
    says: 'You want to count zeros. The function goes up and down and tells little. Follow the angle of $(pu'', u)$, which passes multiples of $\pi$ in one direction only.'
  - name: Compare two equations
    says: 'You know the zeros or the tones of a simpler equation. Look at the difference of the two angles. It satisfies $\delta'' = m\delta + (\text{something} \ge 0)$, so it cannot become negative.'
neighbours:
  stronger:
    items:
      - atom: ana.ends.basis
        name: The shapes are a basis
        says: 'Every function with a finite integral of $w|f|^2$ is the sum of its shares in the $u_n$, in the mean.'
      - atom: ana.ends.far-tones
        name: Where the tones lie
        says: '$\frac{\sqrt{\lambda_n}}n$ tends to $\frac\pi\tau$, with the time $\tau$ that a short wave needs from end to end.'
  weaker:
    items:
      - name: The even string
        says: 'For $-u'''' = \lambda u$ on $[0, 1]$ with held ends $u_n = \sin n\pi x$ and $\lambda_n = n^2\pi^2$.'
  elsewhere:
    items:
      - atom: lin.spectral.real-spectral
        name: Symmetric matrices
        how: the same in finite dimension
        says: 'Real eigenvalues and perpendicular eigenvectors. But a matrix may have an eigenvalue twice, and there are no zeros to count.'
      - atom: ana.ends.chain
        name: The hanging chain
        how: where the pull dies away
        says: 'One end cannot be held. That the shape stays bounded takes the place of the condition, and the still points are counted as here.'
      - atom: ana.ode.sturm
        name: Zeros of two solutions
        how: a step on the way
        says: 'If one equation bends its solutions more strongly than another, its solutions have zeros in between.'
  confused:
    items:
      - name: A ring
        says: 'If the two ends are joined, a tone can have two shapes, as $\sin2\pi x$ and $\cos2\pi x$.'
      - name: A drum
        says: 'In the plane the number of pieces does not give the number of the tone.'
---

## What one can count

:::note
![angle]
*Half turns.* The path of $(pu', u)$ for a third tone. It crosses the horizontal axis always in the same direction.
:::

A computer can find the tones of a string by trial. But how does it know that it has not missed one? It counts zeros. If it has found a shape with four zeros between the ends, this is the fifth tone, and four tones lie below.

| On $[0, 1]$ | tones | shapes | zeros of the $n$th in $(0, 1)$ |
| --- | --- | --- | --- |
| even string, both ends held | $n^2\pi^2$ | $\sin n\pi x$ | $n - 1$ |
| right end free | $\left(n - \frac12\right)^2\pi^2$ | $\sin\left(n - \frac12\right)\pi x$ | $n - 1$ |
| both ends free | $(n - 1)^2\pi^2$ | $\cos(n - 1)\pi x$ | $n - 1$ |
| pull $\frac17 + x$, held | $5.03,\ 20.5,\ 46.3,\ \ldots$ | no simple formula | $n - 1$ |

With both ends free the lowest tone is $0$: the string moves as a whole.

::drills count

## Why it is true, line by line

In the bench $\theta$ is the angle of the point $(pu', u)$, for the solution $u$ that satisfies the condition at $a$. The condition at $b$ is satisfied exactly if $\theta(b)$ is $\theta_b + k\pi$ with an integer $k$, for one number $\theta_b$ with $0 < \theta_b \le \pi$.

::bench ana.ends.tones

## What moves the tones

If a rope is held by springs along its whole length, $q$ becomes larger, and all tones rise. By how much?

:::pause
Let $w = 1$, and add the constant $m$ to $q$. What happens to the tones and to the shapes?
+++
$-(pu')' + (q + m)u = \lambda u$ is the same as $-(pu')' + qu = (\lambda - m)u$. So the shapes stay the same, and each tone rises by $m$.
:::

::drills move

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write springs proof | Small changes stay small
Let $w = 1$. Let $\lambda_n$ be the eigenvalues for $q$ and $\Lambda_n$ those for $Q$, with the same $p$ and the same conditions at the ends.

(a) Show that $q \le Q$ gives $\lambda_n \le \Lambda_n$ for all $n$.

(b) Show that $|\lambda_n - \Lambda_n| \le \max|q - Q|$ for all $n$.
+++ hint
For (a) compare the two angles for the same $\lambda$. For (b) use that adding a constant to $q$ moves all eigenvalues by this constant.
+++
(a) Fix $\lambda$. The angles satisfy $\theta' = \frac{\cos^2\theta}p + (\lambda - q)\sin^2\theta$ and $\Theta' = \frac{\cos^2\Theta}p + (\lambda - Q)\sin^2\Theta$, with the same value at $a$. For $\delta = \theta - \Theta$ we get $\delta' = m\delta + (Q - q)\sin^2\Theta$ with a continuous function $m$. So $e^{-M}\delta$ with $M(x) = \int_a^xm$ does not decrease, and $\delta(b) \ge 0$. So $\Theta(b, \lambda) \le \theta(b, \lambda)$ for each $\lambda$. For $\lambda = \Lambda_n$ this gives $\theta(b, \Lambda_n) \ge \Theta(b, \Lambda_n) = \theta_b + (n - 1)\pi = \theta(b, \lambda_n)$. As $\theta(b, \cdot)$ is strictly increasing, $\Lambda_n \ge \lambda_n$.

(b) Let $m = \max|q - Q|$. Then $q - m \le Q \le q + m$. The eigenvalues for $q \pm m$ are $\lambda_n \pm m$. By (a) $\lambda_n - m \le \Lambda_n \le \lambda_n + m$.
:::

:::write mirror proof | A string that is its own mirror image
Let $p(1 - x) = p(x)$, $q(1 - x) = q(x)$ and $w(1 - x) = w(x)$ on $[0, 1]$, with held ends. Show that $u_n(1 - x) = u_n(x)$ for odd $n$ and $u_n(1 - x) = -u_n(x)$ for even $n$.
+++ hint
First show that one of the two holds. Then count the zeros.
+++
Let $v(x) = u_n(1 - x)$. It satisfies the same equation with $\lambda_n$ and is $0$ at both ends. By (b) $v = ku_n$ with a number $k$. Reflecting twice gives $k^2 = 1$, so $k = \pm1$.

The zeros of $u_n$ in $(0, 1)$ come in pairs $x$, $1 - x$, except for $\frac12$, if it is a zero.

Let $k = 1$. Then $u_n'(1 - x) = -u_n'(x)$, so $u_n'\left(\frac12\right) = 0$. As $u_n \ne 0$, the value at $\frac12$ is not $0$. So the number of zeros, $n - 1$, is even, and $n$ is odd.

Let $k = -1$. Then $u_n\left(\frac12\right) = -u_n\left(\frac12\right) = 0$. So $\frac12$ is a zero, $n - 1$ is odd, and $n$ is even.
:::
