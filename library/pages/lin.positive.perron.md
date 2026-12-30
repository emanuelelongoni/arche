---
id: lin.positive.perron
status: draft
reading:
  - id: dev.lin.positive.direction.any-fraction
    says: Why every positive beginning is turned towards the same direction, with a proof.
  - id: dev.lin.positive.zeros.three-year-beetles
    says: What happens if some entries are zero.
  - id: dev.lin.positive.links.thousand-pages
    says: A net of pages, made positive on purpose.
says: |-
  *A square matrix whose entries are all positive keeps a direction with positive coordinates.* There is only one such direction, and its eigenvalue $\rho$ is larger than the absolute value of every other eigenvalue.
needs: 'Eigenvalues and eigenvectors, and that an average with positive weights lies between the least and the greatest value.'
techniques:
  - name: Compare two states by their ratios
    says: 'The least and the greatest ratio of the coordinates enclose a range. A matrix with positive entries makes this range smaller.'
  - name: Choose units in which the answer is simple
    says: 'Measured in units of the kept vector, the matrix takes averages. Then the greatest coordinate decides.'
neighbours:
  same:
    items:
      - atom: lin.positive.perron-dominant
        name: The largest of all
        says: 'All other eigenvalues are smaller in absolute value, and the kept direction is the only one for $\rho$.'
  stronger:
    items:
      - atom: lin.positive.frobenius
        name: Zeros are allowed
        says: 'It is enough that every place can be reached from every other one. Then other eigenvalues can have the same absolute value.'
      - atom: lin.positive.growth
        name: What the powers do
        says: 'Divided by $\rho^k$, the powers tend to a matrix of rank one.'
  weaker:
    items:
      - atom: lin.positive.convergence
        name: When the rows have the sum one
        says: 'For a table of chances $\rho = 1$, and the theorem says that a walk forgets its start.'
  elsewhere:
    items:
      - atom: top.loops.perron
        name: A map of a triangle
        how: another proof
        says: 'With three coordinates the directions form a triangle. A continuous map of a triangle into itself has a fixed point.'
      - atom: geo.tropical.eigenvalue
        name: Maximum and plus
        how: the same in another arithmetic
        says: 'If plus is replaced by the maximum and times by plus, the slowest round trip takes the place of $\rho$.'
  confused:
    items:
      - atom: lin.positive.gershgorin
        name: Circles around the diagonal
        says: 'They hold for every matrix, but they only say where eigenvalues can be, and not that one of them is real and largest.'
  next:
    items:
      - atom: lin.positive.collatz-wielandt
        name: Bounds from a guess
        says: 'Every positive vector encloses $\rho$ between two ratios.'
---

## One step, exactly

:::note
![one-step-exactly]
*How much a step shrinks.* To the right the logarithm of the ratio before the step, upwards after it. The curve is nowhere steeper than $0.172$. (Heights are drawn four times too large.)
:::

The proof in the reading says that in each step the gap between the least and the greatest ratio shrinks by the factor $1 - \frac\alpha\beta$, with the least and the greatest entry of the matrix. For $\begin{pmatrix}1 & 2\\ 1 & 1\end{pmatrix}$ this is $\frac12$. But in the experiment the factor was about $0.17$. What is the truth?

With two coordinates one can find it. A direction is one number $t = \frac{x_1}{x_2}$, and the matrix $\begin{pmatrix}a & b\\ c & d\end{pmatrix}$ sends it to $\frac{at + b}{ct + d}$. Compare two directions $t$ and $t'$ by the quotient, or better by $\bigl|\ln t - \ln t'\bigr|$. This is the logarithm of the greatest ratio divided by the least one.

:::claim two-rows | The best factor for two rows
Let $a, b, c, d > 0$. In one step the distance $|\ln t - \ln t'|$ is multiplied by at most
$$q = \frac{\bigl|\sqrt{ad} - \sqrt{bc}\bigr|}{\sqrt{ad} + \sqrt{bc}} ,$$
and no smaller number will do for all $t$ and $t'$.
+++
Let $s = \ln t$ and $f(s) = \ln\frac{at + b}{ct + d}$. Then
$$\begin{aligned}f'(s) &= \frac{at}{at + b} - \frac{ct}{ct + d}\\ &= \frac{(ad - bc)\,t}{(at + b)(ct + d)} .\end{aligned}$$
Divide by $t$ above and below. This gives
$$f'(s) = \frac{ad - bc}{act + (ad + bc) + \frac{bd}t} .$$
The denominator is at least $ad + bc + 2\sqrt{abcd} = \bigl(\sqrt{ad} + \sqrt{bc}\bigr)^2$, with equality for $t = \sqrt{\frac{bd}{ac}}$. As $ad - bc = \bigl(\sqrt{ad} - \sqrt{bc}\bigr)\bigl(\sqrt{ad} + \sqrt{bc}\bigr)$, we get $|f'(s)| \le q$, and the value $q$ is taken. The claim follows from the mean value theorem.
:::

For the matrix of the fractions $ad = 1$ and $bc = 2$, so $q = \frac{\sqrt2 - 1}{\sqrt2 + 1} = 3 - 2\sqrt2 \approx 0.1716$. *This is what the experiment showed.*

If $ad = bc$, the factor is $0$: the matrix has rank one, and it forgets everything in a single step.

The distance $\ln\frac Mm$ of two directions is called *Hilbert's metric*. Garrett Birkhoff showed in 1957 ("Extensions of Jentzsch's theorem") that something like the claim holds with any number of rows. We only quote it. One calculates $q$ for all choices of two rows and two columns, and the greatest of these numbers is the best factor for this distance.

::drills exact

## Three proofs of existence

| | [Ratios close in](/atom/lin.positive.perron.proof-by-oscillation) | [The best ratio](/atom/lin.positive.perron.proof-by-a-best-ratio) | [The spectral radius](/atom/lin.positive.perron.proof-by-the-spectral-radius) |
|---|---|---|---|
| The idea | compare each step with the next one | look for the positive vector whose least ratio is as great as possible | take the largest eigenvalue and the absolute values of its eigenvector |
| What it needs | a convergent series | a maximum on a compact set | when powers of a matrix tend to $0$ |
| What one gets besides | a method with a bound for the error | a bound from every guess | that no eigenvalue is larger |

All three use the same step: if $u \ge 0$ is not $0$, then *all* coordinates of $Au$ are positive. This is the only place where the zeros are excluded.

::drills proofs

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write factor proof | The factor and the second eigenvalue
Let $A = \begin{pmatrix}a & b\\ c & d\end{pmatrix}$ have positive entries, with the eigenvalues $\rho$ and $\lambda$. Show that at the kept direction the derivative of $f$ from the claim is $\frac\lambda\rho$. Conclude that $\frac{|\lambda|}\rho \le q$. When does equality hold?
+++ hint
At the kept direction $at + b = \rho t$ and $ct + d = \rho$.
+++
Let $t$ be the kept direction. With the column $(t, 1)$ we have $at + b = \rho t$ and $ct + d = \rho$. So
$$f'(\ln t) = \frac{(ad - bc)\,t}{\rho t \cdot \rho} = \frac{\rho\lambda}{\rho^2} = \frac\lambda\rho ,$$
because $ad - bc$ is the product of the eigenvalues. As $|f'| \le q$ everywhere, $\frac{|\lambda|}\rho \le q$.

If $ad = bc$, both sides are $0$. Otherwise equality holds exactly if the kept direction is $t = \sqrt{\frac{bd}{ac}}$. From $ct^2 + (d - a)t - b = 0$ one gets the condition $\frac{bd}a + (d - a)t - b = 0$, that is $(d - a)\bigl(\frac ba + t\bigr) = 0$. So equality holds exactly if $a = d$. *This is the case for the fractions. In the long run the error always shrinks by $\frac{|\lambda|}\rho$, but a single step can be worse.*
:::

:::write symmetric proof | The greatest value of a form
Let $A$ be a real symmetric matrix with positive entries, and let $v$ be its positive eigenvector of length $1$. Show that $x^{\mathsf T}Ax$ takes its greatest value on the unit sphere exactly at $v$ and $-v$. You may use that this greatest value is the largest eigenvalue, and that it is taken only at its eigenvectors.
+++ hint
Compare $z$ with the column of the absolute values $|z_i|$.
+++
Let $z$ be a unit vector with the greatest value $\mu$. Then
$$\mu = \sum a_{ij}z_iz_j \le \sum a_{ij}|z_i||z_j| \le \mu ,$$
because the column $|z|$ also has the length $1$. So $|z|$ takes the greatest value as well, and it is an eigenvector: $A|z| = \mu|z|$. Its coordinates are not negative, so all coordinates of $A|z|$ are positive. So $\mu > 0$ and $|z|$ has only positive coordinates. There is only one kept positive direction, so $|z| = v$ and $\mu = \rho$.

And in the first inequality equality holds. As all $a_{ij}|z_i||z_j|$ are positive, all products $z_iz_j$ are positive. So all $z_i$ have the same sign, and $z = v$ or $z = -v$.
:::

:::write trace proof | The trace knows the growth
Let $A$ have $n$ rows and only positive entries. Show that $\sqrt[k]{\operatorname{tr}A^k}$ tends to $\rho$. Calculate the first three of these numbers for $\begin{pmatrix}1 & 2\\ 1 & 1\end{pmatrix}$.
+++ hint
The trace of $A^k$ is the sum of the powers of all eigenvalues.
+++
Let $\lambda_2, \ldots, \lambda_n$ be the other eigenvalues, each as often as its multiplicity. Then
$$\frac{\operatorname{tr}A^k}{\rho^k} = 1 + \sum_{i \ge 2}\Bigl(\frac{\lambda_i}\rho\Bigr)^k ,$$
and this tends to $1$, because $|\lambda_i| < \rho$. Its $k$-th root tends to $1$, too. So $\sqrt[k]{\operatorname{tr}A^k}$ tends to $\rho$.

For the example $A^2 = \begin{pmatrix}3 & 4\\ 2 & 3\end{pmatrix}$ and $A^3 = \begin{pmatrix}7 & 10\\ 5 & 7\end{pmatrix}$. So we get $2$, $\sqrt6 \approx 2.449$ and $\sqrt[3]{14} \approx 2.410$, and $\rho \approx 2.414$. *If the entries count arrows, the trace counts round trips. So the number of round trips grows like $\rho^k$.*
:::
