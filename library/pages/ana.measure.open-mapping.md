---
id: ana.measure.open-mapping
status: draft
reading:
  - id: dev.ana.measure.open-mapping.half-and-half-again
    says: How rough answers become exact ones, and how a ball of solvable right sides is found.
  - id: dev.ana.measure.closed-graph.infinite-table
    says: What follows for maps whose graph is closed, and for maps that are defined everywhere.
  - id: dev.top.most.baire.keep-some-room
    says: The theorem of Baire, which finds the ball.
says: |-
  Let $X$ and $Y$ be complete normed spaces and $T : X \to Y$ linear, continuous and surjective.

  Then there is a number $C$ such that every $y \in Y$ is $Tx$ for some $x$ with $\|x\| \le C\|y\|$. So $T$ maps open sets to open sets. If $T$ is bijective, the inverse map is continuous.

  **If an equation always has a solution, it always has one at a bounded price.**
needs: '*Complete* means that every Cauchy sequence converges. The proof uses [Baire’s theorem](/atom/ana.fourier.baire): if countably many closed sets fill a complete space, one of them contains a ball.'
techniques:
  - name: Read existence as a bound
    says: 'If you know that $Tx = y$ has exactly one solution for each $y$, you know that the solution depends continuously on $y$. You need not have a formula.'
  - name: Read it backwards
    says: 'To show that some equation $Tx = y$ has no solution, find right sides $y_n$ of length $1$ whose shortest solutions are longer than any bound.'
  - name: Ask again about the error
    says: 'Solve roughly, with an error of at most half of the task and a bounded price. Then solve for the error. In a complete space the sum of the answers is an exact solution.'
  - name: Compare two norms
    says: 'If a space is complete for two norms and one of them bounds the other, they bound each other. Apply the theorem to the map that changes nothing.'
neighbours:
  same:
    items:
      - atom: ana.measure.closed-graph
        name: The closed graph theorem
        says: 'Each follows from the other in a few lines. It says when continuity comes for nothing.'
      - atom: ana.measure.two-norms
        name: Two complete norms
        says: 'The theorem for the map that changes nothing.'
  weaker:
    items:
      - atom: ana.operators.finite-dimension
        name: Finite dimension
        says: 'There all linear maps are continuous and all norms bound each other. No theorem of Baire is needed.'
  elsewhere:
    items:
      - atom: ana.fourier.uniform-boundedness
        name: Uniform boundedness
        how: the same beginning
        says: 'There too, Baire’s theorem turns "for each one there is a bound" into "there is one bound for all".'
      - atom: ana.contract.inverse-function
        name: The inverse function theorem
        how: the same repair of errors
        says: 'For maps that are only nearly linear one also solves roughly and asks again about the error.'
      - atom: ana.measure.missing-coefficients
        name: Missing Fourier coefficients
        how: used there, backwards
        says: 'Not every null sequence consists of Fourier coefficients. Otherwise all would be too cheap.'
  confused:
    items:
      - atom: ana.measure.false-open-mapping
        name: Without completeness
        says: 'A continuous linear bijection between normed spaces need not have a continuous inverse. The maximum and the area of continuous functions show it.'
      - atom: ana.complex.open-mapping
        name: The open mapping theorem of complex analysis
        says: 'It has the same name. It says that holomorphic functions that are constant on no component of their domain map open sets to open sets, and it has another reason.'
---

## What is the price?

:::note
![image]
*The price of the dearest direction.* The image of the unit disc under a map of the plane. The largest disc around $0$ inside it has the radius $\frac1C$.
:::

Let $T$ map the plane to the line by $T(a, b) = 3a + 4b$. Which is the shortest solution of $T(a, b) = y$? The vector must lie in the direction of $(3, 4)$, so it is $\frac y{25}(3, 4)$, with the length $\frac{|y|}5$. The price is $C = \frac15$.

Now a map with infinitely many directions. On $\ell^2$ let $T$ multiply the $n$th entry by $d_n$, with numbers $0 < |d_n| \le 1$. In the $n$th direction the price is $\frac1{|d_n|}$.

- If all $|d_n| \ge \delta > 0$, every $y$ has a solution, and the price is at most $\frac1\delta$.
- If $d_n = \frac1n$, the prices are $1, 2, 3, \dots$ without a bound. So the theorem says: *some* $y$ has no solution at all. Here we can find one. For $y = (1, \frac12, \frac13, \dots)$ the solution would be $(1, 1, 1, \dots)$, and this is not in $\ell^2$.

There is nothing in between, such as: all equations are solvable, but some only at a horrible price. This is what the theorem forbids, for every $T$ between complete spaces.

::drills price

## The move it allows

**Turn "it can be solved" into an estimate.** Existence is often proved without any calculation. The theorem makes a number out of it, though it does not tell you which number.

## The proof, line by line

Take a condition away, and say which line falls first.

::bench ana.measure.open-mapping

:::pause
Baire's theorem gives a ball somewhere, and not around $0$. Which line brings it to $0$, and what is the cost?
+++
Line 3. Every short $z$ is the difference of two points of the ball. The cost is a factor $2$ in the price.
:::

## What it does not say

- *How large $C$ is.* The proof gives no number, because Baire's theorem does not say which $F_n$ contains a ball.
- *That $T$ maps closed sets to closed sets.* The shadow of a closed set need not be closed. The curve $ab = 1$ in the plane is closed, and its shadow on the first axis is all numbers except $0$.
- *That there is a linear way to solve.* For each $y$ there is an $x$, but in general one cannot choose $x$ as a continuous linear function of $y$.

::drills reading

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write differential proof | A bound for a differential equation
Let $q$ be a continuous function on $[0, 1]$, and suppose that for every continuous $g$ there is exactly one twice continuously differentiable $u$ with
$$u'' + qu = g , \qquad u(0) = u(1) = 0 .$$
Show that there is a $C$ with $\max|u| + \max|u'| + \max|u''| \le C\max|g|$ for all these $g$. Then find a $q$ for which the supposition is false.
+++ hint
Which space $X$ makes $u \mapsto u'' + qu$ a continuous map to the continuous functions? Why is it complete?
+++
Let $X$ be the space of all twice continuously differentiable $u$ with $u(0) = u(1) = 0$ and the norm $\max|u| + \max|u'| + \max|u''|$. It is complete: if $u_n$, $u_n'$ and $u_n''$ converge uniformly, the limits are again a function and its two derivatives, and the boundary values stay $0$. Let $Y$ be the space of the continuous functions with the maximum. The map $Tu = u'' + qu$ is linear and continuous, since $\max|u'' + qu| \le (1 + \max|q|)\,\|u\|$. By the supposition it is bijective. So its inverse is continuous, and this is the claim.

For $q = \pi^2$ and $g = 0$ there are the solutions $u = 0$ and $u(t) = \sin\pi t$. The supposition is false. This is the case of resonance.
:::

:::write range proof | When is the image closed?
Let $T : X \to Y$ be continuous and linear between complete spaces. Show that the image $T(X)$ is closed *if and only if* there is a $C$ such that every $y$ in the image is $Tx$ for some $x$ with $\|x\| \le C\|y\|$.
+++ hint
A closed subspace of a complete space is complete. For the other direction let $y$ be a limit of points of the image, and reach it by a series.
+++
If the image is closed, it is a complete space, and $T$ is surjective onto it. The theorem gives $C$.

Conversely, let there be such a $C$, and let $y_n \to y$ with $y_n$ in the image. For a subsequence $\|y_{n + 1} - y_n\| \le 2^{-n}$. The differences are in the image. Choose $x_1$ with $Tx_1 = y_1$ and then $w_n$ with $Tw_n = y_{n + 1} - y_n$ and $\|w_n\| \le C2^{-n}$. Since $X$ is complete, $x = x_1 + w_1 + w_2 + \cdots$ converges. By continuity $Tx = y_1 + \sum(y_{n + 1} - y_n) = y$. So $y$ is in the image.
:::

:::write follow proof | Solutions that follow
Let $T : X \to Y$ be as in the theorem, $Tx = y$ and $y_n \to y$. Show that there are $x_n$ with $Tx_n = y_n$ and $x_n \to x$. Why is it not true that *all* choices of solutions $x_n$ converge?
+++ hint
Solve for the difference.
+++
Choose $w_n$ with $Tw_n = y_n - y$ and $\|w_n\| \le C\|y_n - y\|$. Then $x_n = x + w_n$ satisfies $Tx_n = y_n$, and $\|x_n - x\| \le C\|y_n - y\| \to 0$.

If $Tz = 0$ with $z \ne 0$, one may add to $x_n$ any multiple of $z$. So the solutions *can* follow the right side, but they do not have to.
:::
