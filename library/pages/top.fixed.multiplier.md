---
id: top.fixed.multiplier
status: draft
reading:
  - id: dev.top.fixed.multiplier.cosine-key
    says: How two calculator keys lead to the theorem, what one more digit costs, and why a cycle has one number too.
  - id: dev.top.fixed.slow.hundred-times-as-many
    says: What happens when the number is exactly one.
  - id: dev.top.fixed.line-attracts.two-runners
    says: Why "attracting" and "stable" are two words, and why they agree on the line.
says: |-
  Let $f$ be a function on the real line with $f(p) = p$ and a slope $\lambda = f'(p)$ at $p$. One calls $\lambda$ the *multiplier* of the fixed point $p$.

  (a) **If $|\lambda| < 1$, everything that starts near $p$ comes to $p$.** For each $s$ with $|\lambda| < s < 1$ there is $r > 0$ with $|f^n(x) - p| \le s^n|x - p|$ for all $n$, if $|x - p| < r$.

  (b) **If $|\lambda| > 1$, everything else near $p$ has to leave.** There is $r > 0$ such that the orbit of each $x \ne p$ with $|x - p| < r$ is at some time at least $r$ away.

  (c) If $|\lambda| < 1$ and an orbit tends to $p$ without hitting it, the quotient of two errors in a row tends to $\lambda$.
needs: 'The slope of a function at a point. $f^n(x)$ is the point after $n$ steps, not a power.'
techniques:
  - name: Watch the error
    says: 'Do not follow the point, follow its difference from the fixed point. Write what one step does with it as a factor, and ask for the limit of the factor.'
  - name: Leave a little room
    says: 'A limit $\lambda$ with $|\lambda| < 1$ is not yet a bound. Take $s$ between $|\lambda|$ and $1$. Near the point the true factor is at most $s$, and that is enough.'
  - name: Let the first step pay for the next
    says: 'An estimate that holds only near $p$ can be used a thousand times, if it shows by itself that one stays near.'
neighbours:
  same:
    items:
      - atom: top.fixed.cycle-multiplier
        name: The multiplier of a cycle
        says: 'A cycle with $m$ points is a fixed point of $m$ steps together. By the chain rule its multiplier is the product of the slopes along the cycle.'
  stronger:
    items:
      - atom: top.fixed.eigenvalues
        name: Eigenvalues for maps of space
        says: 'In $\mathbb R^n$ the slope becomes a matrix, and the largest absolute value of its eigenvalues takes the place of $|\lambda|$.'
      - atom: ana.complex-dynamics.koenigs
        name: Koenigs’ coordinate
        says: 'If the map has a complex derivative and $|\lambda|$ is neither $0$ nor $1$, there is a coordinate in which the step *is* the multiplication by $\lambda$.'
  weaker:
    items:
      - atom: ana.contract.banach
        name: A contraction
        says: 'If a step shortens *all* distances by a fixed factor, one gets the fixed point too, and every start comes to it. Here the fixed point is given, and one learns only about its neighbourhood.'
  confused:
    items:
      - name: There is a fixed point, so repeating finds it
        says: 'The doubled cosine has a fixed point near $1.0299$. The slope there is about $-1.71$, and no start near it tends to it, unless it lands on it exactly.'
      - name: If each step comes nearer, then $|\lambda| < 1$
        says: 'One gets only $|\lambda| \le 1$. The step $x - x^3$ comes nearer to $0$ from every near point, and its slope there is $1$.'
  next:
    items:
      - atom: top.fixed.slow
        name: How slowly it arrives
        says: 'With the slope $1$ the first term that is lost decides. If a step takes away about $c\,x^{q+1}$, the orbit falls like a power of the time.'
      - atom: top.fixed.derivative-kept
        name: What new names keep
        says: 'If the points are renamed by a function with a slope other than $0$ at $p$, the multiplier stays the same.'
---

## Three ways to a root

:::note
![cobwebs]
*In and out.* Left the cosine with the slope $-0.67$, right its double with $-1.71$.
:::

Somebody wants to solve $x^2 = 2$ by repeating a step. Each of these three steps keeps $\sqrt2$ in its place:

| The step | Its slope at $\sqrt2$ | What happens from $1.5$ |
| --- | --- | --- |
| $\dfrac2x$ | $-1$ | $1.5,\ 1.333,\ 1.5,\ 1.333,\ \dots$ for ever |
| $x + 2 - x^2$ | $1 - 2\sqrt2 \approx -1.83$ | $1.25,\ 1.688,\ 0.840,\ \dots$ away |
| $\dfrac12\Bigl(x + \dfrac2x\Bigr)$ | $0$ | $1.41667,\ 1.4142157,\ \dots$ at once |

All three have the right fixed point. *That $p$ solves the equation is a statement about $p$. That repeating finds $p$ is a statement about the slope.* So whoever builds a step for solving an equation has to care for both.

A step that goes away can often be mended. If $f$ has the slope $\lambda \ne 1$ at $p$, the step $g(x) = x + t\,(f(x) - x)$ keeps $p$ too, and it has the slope $1 + t(\lambda - 1)$. For small $t$ of the right sign this lies between $0$ and $1$.

::drills mend

## The move it allows

**To know what repeating does near a point, calculate one slope.** One does not have to follow an orbit, nor to know $f$ anywhere else. And the slope tells more than yes or no. It tells the price of a digit, $\frac{\ln 10}{-\ln|\lambda|}$ steps, and by its sign whether one comes from one side or from both sides in turns.

## The proof, line by line

This is the argument for part (a). Take a condition away, and say which line falls first.

::bench top.fixed.multiplier

:::pause
For part (b) one takes $s$ with $1 < s < |\lambda|$, and near $p$ each error is multiplied at least by $s$. Why does one not get $|f^n(x) - p| \ge s^n|x - p|$ for all $n$?
+++
The estimate holds only as long as the point is near $p$. Once the orbit has left the neighbourhood, nothing is known. It may come back, and it may even land on $p$. The estimate shows only that it has to leave.
:::

## What it does not say

- *How near is near?* The theorem gives some $r > 0$ and does not tell how large it is. For $\frac x2 + 1000x^2$ the start has to be closer than $\frac1{2000}$ to $0$ on the right.
- *Nothing about $|\lambda| = 1$.* $x - x^3$, $x + x^3$ and $x + x^2$ all have the slope $1$ at $0$. One attracts, one repels, and one does both.
- *Repelling is not for ever.* An orbit that has left may come back.

::drills reach

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write inverse proof | Turn it round
Let $f$ be continuous and strictly increasing on the line, with $f(p) = p$ and $f'(p) = \lambda > 1$, and let $g$ be the inverse of $f$ on its range. Show that $p$ attracts what is near under $g$. What does this say about finding the repelling fixed points of $f$?
+++ hint
What is the slope of $g$ at $p$?
+++
The range of $f$ is an interval that contains $p$ in its inside, so $g$ is defined near $p$ and continuous there. For $y \to p$, $y \ne p$, put $x = g(y)$. Then $x \to p$ and $\frac{g(y) - p}{y - p} = \frac{x - p}{f(x) - p} \to \frac1\lambda$. So $g(p) = p$ and $g'(p) = \frac1\lambda < 1$, and by part (a) $p$ attracts under $g$. (Near $p$ the orbits stay where $g$ is defined.) So one finds a repelling fixed point by going backwards.
:::

:::write mend-key proof | Save the second calculator
The step $2\cos x$ has a fixed point $p$ near $1.0299$ with the slope $\lambda \approx -1.714$. Find a $t$ for which $g(x) = x + t\,(2\cos x - x)$ comes to $p$ from near starts, and one for which it does so fastest.
+++ hint
The slope of $g$ at $p$ is $1 + t(\lambda - 1)$.
+++
It is about $1 - 2.714\,t$. Its size is less than $1$ exactly for $0 < t < \frac2{2.714} \approx 0.737$. For example $t = \frac12$, the mean of the old and the new number, gives the slope $-0.357$, and a digit costs less than $2.3$ steps. The slope is $0$ for $t = \frac1{2.714} \approx 0.368$, and this is the fastest. As one knows $\lambda$ only approximately, one gets a slope very near $0$.
:::

::problem x.top.fixed.cosine-key
