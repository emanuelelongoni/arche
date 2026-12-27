---
id: dev.ana.linearise.determinant.percents-add
title: How does a volume begin to change?
status: draft
commission: the reading "how-volume-begins-to-change" of the inquiry "best-linear" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.linearise.determinant.percents-add/checks/
mathematics: dev.ana.linearise.determinant.percents-add/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A picture on a screen is made $1$ percent wider and $2$ percent higher. By how much does its area grow? By $3$ percent, says everybody. A calculator says $1.01 \cdot 1.02 = 1.0302$. So the percents add, with a tiny error.

Now a drop of ink floats in a stream. Let us take a square for the drop. At every moment the stream widens it at the rate of $1$ percent per second, and makes its height smaller at the same rate. At the same time it pushes the upper side forwards, so that the square leans over. After ten minutes the drop is a long thread, lying almost flat, more than four hundred times as long as the side of the square.

:::write guess line
At which rate does the area of the drop change at the beginning? And what has become of it after ten minutes? What does the leaning do to the area?
:::

## Percents add

The matrix $1 + tH$, where $1$ stands for the map that does nothing, takes the unit square to a parallelogram. Here $H$ is a fixed matrix, and $t$ is a small number. [Its determinant][^det] is the new area, with a sign.

[^det]: A linear map $T$ multiplies all volumes by the same number, and this is $\det T$. For real vectors the image of a box has $|\det T|$ times its volume. [What does a linear map do to every volume?](/read/dev.lin.det.maps.same-factor)

:::pause
Calculate $\det(1 + tH)$ for $H = \begin{pmatrix}a & b\\c & d\end{pmatrix}$, and sort by powers of $t$. Which entries of $H$ do not appear at the first power of $t$? What do they do to the square?
+++
$\det\begin{pmatrix}1 + ta & tb\\tc & 1 + td\end{pmatrix} = 1 + t\,(a + d) + t^2(ad - bc)$.

The entries $b$ and $c$ do not appear at the first power. Each of them alone makes the square lean, and leaning costs no area at first. $a$ and $d$ are the growth of the two sides, and they add. That is the sum $1 + 2 = 3$ of the percents.
:::

[Two thin strips][^strips] are added at the sides, and a tiny piece at the corner. The sum $a + d$ of the entries on the diagonal is the *trace* of $H$.

::live ana-linearise/stream

[^strips]: ![strips]
  The unit square and its image under $1 + tH$. In red the two strips that count. For small $t$ neither the corner nor the leaning counts.

In $n$ dimensions the same happens. Let $f$ be [a volume][^volume], let $v_1, \dots, v_n$ be the edges of a box, and now let $H$ itself be small. Multiply out $f(v_1 + Hv_1, \dots, v_n + Hv_n)$: one takes from each place either $v_i$ or $Hv_i$. One term contains no $H$. In $n$ terms *one* edge has been changed. In all others at least two edges have been changed. If $H$ is made ten times smaller, the $n$ terms become ten times smaller, but each of the others at least a hundred times.

[^volume]: A function of $n$ vectors with numbers as values, where $n$ is the dimension. It is linear in each vector, and $0$ if two of them are equal.

But we have met these $n$ terms. Applying $H$ to one edge at a time and adding up multiplies every volume by $\operatorname{tr} H$. That was [the definition of the trace][^trace]. Now we see what this definition is good for.

[^trace]: In every basis it is the sum of the entries on the diagonal. [What does a linear map do to every volume?](/read/dev.lin.det.maps.same-factor)

:::write first proof | The derivative at the map that does nothing
Let $V$ be a real or complex vector space of finite dimension $n \ge 1$, with some norm, let $f$ be the volume with $f(b_1, \dots, b_n) = 1$ for a basis, and let $H : V \to V$ be linear.

1. Show that $\det(1 + H) = 1 + \operatorname{tr}H + r(H)$, where $r(H)$ is a sum of values of $f$ in which at least two entries are of the form $Hb_i$.
2. There is a number $C$ with $|f(v_1, \dots, v_n)| \le C\,\|v_1\| \cdots \|v_n\|$, because $f$ is a sum of products of coordinates. Let $\|H\|$ be the norm of $H$ as a map. Show that $|r(H)| \le C'\,\|H\|^2$ for $\|H\| \le 1$, with a number $C'$ that does not depend on $H$.
3. What is the derivative of $\det$ at $1$?
+++ hint
$\|Hb_i\| \le \|H\|\,\|b_i\|$. How many terms are there?
+++
1. $\det(1 + H) = f(b_1 + Hb_1, \dots, b_n + Hb_n)$. The term without $H$ is $f(b_1, \dots, b_n) = 1$. The $n$ terms with one $H$ add up to $\operatorname{tr}H \cdot f(b_1, \dots, b_n) = \operatorname{tr}H$. The others form $r(H)$.
2. A term with $m \ge 2$ changed entries has at most the size $C\,\|H\|^m\,\|b_1\| \cdots \|b_n\|$, and $\|H\|^m \le \|H\|^2$. There are fewer than $2^n$ such terms. So take $C' = 2^nC\,\|b_1\| \cdots \|b_n\|$.
3. It is the map $H \mapsto \operatorname{tr}H$. It is linear, and bounded, because the maps $V \to V$ form a space of finite dimension. The error is small in comparison with $\|H\|$.
:::

::drills begin

## From one place to every place

Now let $A$ be any invertible map, and change it by a small $H$. The volumes are already multiplied by $\det A$. How does this factor change?

:::pause
Bring it back to the case that we know. Write $A + H$ as a product.
+++
$A + H = A\,(1 + A^{-1}H)$, and determinants of products are multiplied. So

$$\det(A + H) = \det A \cdot \det(1 + A^{-1}H) ,$$

and the part that contains $H$ once is $\det A \cdot \operatorname{tr}(A^{-1}H)$. The rest is $\det A \cdot r(A^{-1}H)$, and this is at most a constant times $\|H\|^2$ for small $H$.
:::

This is a way of thinking that comes back again and again: [undo first, and then look near $1$][^ride].

[^ride]: So it was proved that $e^{tA}x_0$ is the only motion that begins at $x_0$ and has always the velocity $Ax$: undo the motion with $e^{-tA}$, and see that nothing moves any more. [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

:::atom ana.linearise.determinant | How determinants change
Let $V$ be a vector space of finite dimension $n \ge 1$ over the real or the complex numbers, with any norm.

- At the identity $\det$ is differentiable, and $D\det(1)H = \operatorname{tr}H$.
- If $A$ is invertible, $\det$ is differentiable at $A$, and $D\det(A)H = \det(A)\operatorname{tr}(A^{-1}H)$.
- For every linear map $A : V \to V$ we have $\det(e^A) = e^{\operatorname{tr}A}$.
:::

:::aloud
$\operatorname{tr}H$ | the trace of H
$D\det(A)H$ | D det of A, applied to H
$\det(e^A)$ | the determinant of e to the A
:::

The third point is about the drop of ink, after ten minutes. We prove it now.

## The drop in the stream

In our stream the water at the place $x$ has always the velocity $Ax$, with a fixed linear map $A$. What is at $x$ at the time $0$ [is at $e^{tA}x$ at the time $t$][^exp]. So the drop is moved by the linear map $e^{tA}$, and its area is multiplied by $\det(e^{tA})$. This is $1$ for $t = 0$. It changes continuously, and it is never $0$, because $e^{-tA}$ undoes $e^{tA}$. So it stays positive.

[^exp]: $e^{tA} = 1 + tA + \frac{(tA)^2}2 + \dots$, and its derivative with respect to $t$ is $Ae^{tA}$. [What can one do in a space whose points are maps?](/read/dev.ana.operators.exponential.carousel)

For a large matrix it would be laborious to calculate all entries of $e^{tA}$ first, and then the determinant. It is not necessary.

:::write stream proof | A law for one number
Let $A : V \to V$ be linear, with $V$ as in the statement on determinants, and let $u(t) = \det(e^{tA})$.

1. What is $u(0)$? How large is $u'(0)$?
2. Show that $u'(t) = \operatorname{tr}(A)\,u(t)$ for every $t$.
3. Show that $u(t) = e^{t\operatorname{tr}A}$.
+++ hint
For the second part use the second point of the statement. The inverse of $e^{tA}$ is $e^{-tA}$. For the third part look at $u(t)\,e^{-t\operatorname{tr}A}$.
+++
1. $u(0) = \det 1 = 1$. By the chain rule $u'(0) = \operatorname{tr}A$, since $A$ is the derivative of $e^{tA}$ at $t = 0$.
2. The derivative of $e^{tA}$ is $Ae^{tA}$. By the chain rule $u'(t) = u(t)\operatorname{tr}(e^{-tA}Ae^{tA})$. As $A$ commutes with $e^{tA}$, this is $u(t)\operatorname{tr}A$. There is a second way: $e^{(t + s)A} = e^{tA}e^{sA}$, so $u(t + s) = u(t)\,u(s)$. Take the derivative with respect to $s$ at $s = 0$. It is $u'(t) = u(t)\,u'(0)$.
3. The function $u(t)\,e^{-t\operatorname{tr}A}$ has the derivative $\operatorname{tr}(A)\,u(t)\,e^{-t\operatorname{tr}A} - u(t)\operatorname{tr}(A)\,e^{-t\operatorname{tr}A} = 0$. [So it is constant][^constant], and at $t = 0$ it is $1$.
:::

[^constant]: [How far apart can two maps with the same derivative be?](/read/dev.ana.linearise.antiderivatives.two-altimeters)

So one number, the trace, decides about the volume. For the drop of ink $A = \begin{pmatrix}0.01 & k\\0 & -0.01\end{pmatrix}$, where $k$ says how strong the push is. The trace is $0.01 - 0.01 = 0$ [per second][^drop]. So its area does not only begin with the rate $0$. It is the same after ten minutes, and after an hour, however long and thin the thread has become.

::live ana-linearise/stream show=stream

[^drop]: ![drop]
  The drop at three times, from left to right. It is stretched, squeezed and slanted, and its area stays the same. (Here the stretching is much stronger than $1$ percent.)

:::note
*A drop of any shape.* We have spoken of boxes. But the area of any reasonable drop is, up to small errors, the sum of the areas of many small squares inside it, and all are multiplied by the same number.
:::

## Sums become products

Here is a picture of what we have found. There are two ways from a map $A$ to a number:

$$\begin{array}{ccc} A & \longmapsto & e^A \\ \downarrow & & \downarrow \\ \operatorname{tr}A & \longmapsto & e^{\operatorname{tr}A} = \det(e^A) \end{array}$$

First the exponential and then the determinant, or first the trace and then the exponential. Both give the same.

:::pause
For maps that do not commute, [$e^{A + B}$ and $e^Ae^B$ are different in general][^false]. What about their determinants?
+++
They are always equal: $\det(e^{A + B}) = e^{\operatorname{tr}(A + B)} = e^{\operatorname{tr}A}e^{\operatorname{tr}B} = \det(e^A)\det(e^B) = \det(e^Ae^B)$. The volume does not notice the difference.
:::

[^false]: [As for numbers?](/atom/ana.operators.false-exponential)

::proofs volume

::drills stream

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Near the map that does nothing, $\det(1 + H)$ is $1 + \operatorname{tr}H$, up to an error of at most a constant times $\|H\|^2$. Only one edge at a time counts.
- At an invertible $A$ the derivative of $\det$ is $H \mapsto \det(A)\operatorname{tr}(A^{-1}H)$. One finds it by going back to $1$.
- $\det(e^A) = e^{\operatorname{tr}A}$. In a stream in a real space with the velocity $Ax$ all volumes are multiplied by $e^{t\operatorname{tr}A}$ in the time $t$.
- If $\operatorname{tr}A = 0$, the stream keeps all volumes, whatever it does to the shapes.
:::

## Problems

:::write wall proof | Where nothing begins to change
Let $A$ be a real square matrix with $n \ge 1$ columns $a_1, \dots, a_n$, not necessarily invertible. Let $H$ have the columns $h_1, \dots, h_n$.

1. Show that $D\det(A)H$ is the sum of $n$ determinants. In the $j$th of them the column $a_j$ is replaced by $h_j$.
2. For which $2 \times 2$ matrices $A$ is $D\det(A)$ the zero map?
3. Show in general: $D\det(A) = 0$ if and only if $n \ge 2$ and the columns of $A$ span a subspace of dimension at most $n - 2$.
4. Let $n = 3$, and let the edges $a_1, a_2, a_3$ of a box be not all $0$. Change them to $a_j + t\,h_j$. Which is the lowest power of $t$ that can appear in the volume, if the edges lie in a plane, but not on one line? And if they lie on one line?
+++ hint
For the third part, let $n - 1$ of the columns be linearly independent. Change only the remaining one.
+++
1. Expand the determinant of the columns $a_1 + h_1, \dots, a_n + h_n$. The part with one $h_j$ is this sum, and it is linear in $H$. The rest contains at least two of the $h_j$ and is at most a constant times $\|H\|^2$ for $\|H\| \le 1$.
2. Here $D\det(A)H = \det(h_1, a_2) + \det(a_1, h_2)$. If $a_1 \ne 0$, choose $h_1 = 0$ and $h_2$ not a multiple of $a_1$. In the same way for $a_2$. So it is zero only for $A = 0$, and there it is zero.
3. Let the columns span a subspace of dimension at most $n - 2$ (so $n \ge 2$). If one column is replaced, the new columns span at most $n - 1$ dimensions. So all $n$ determinants are $0$. Otherwise there are $n - 1$ linearly independent columns. Let $a_j$ be the remaining one. Choose $h_j$ outside the span of the others, and all other $h_i = 0$. Then only the $j$th determinant is not $0$. For $n = 1$ this says that $D\det(A)$ is never zero.
4. In the first case it is the first power. Two of the edges are not on one line, and one pushes the third one out of the plane. In the second case the derivative is zero, and it is the second power: one edge is not $0$, and one pushes the other two so that the three no longer lie in a plane.
:::

:::write logarithm proof | The logarithm of a volume
1. Let $A$ be an invertible real matrix. Show that $\ln|\det A|$ has at $A$ the derivative $H \mapsto \operatorname{tr}(A^{-1}H)$. Compare with the slope of $\ln|x|$.
2. Let $m \ge 1$, and let $P(A) = A^m$. Show that $\operatorname{tr}(DP(A)H) = m\operatorname{tr}(A^{m - 1}H)$, although $DP(A)H$ is in general not $m\,A^{m - 1}H$.
3. Compare both parts with the rules for numbers. What does the trace do?
+++ hint
$DP(A)H = \sum_{j = 0}^{m - 1}A^jHA^{m - 1 - j}$ and $\operatorname{tr}(ST) = \operatorname{tr}(TS)$.
+++
1. $\ln|x|$ has the slope $\frac1x$ at $x \ne 0$. By the chain rule the derivative is $\frac1{\det A}\det(A)\operatorname{tr}(A^{-1}H) = \operatorname{tr}(A^{-1}H)$. For matrices with one entry, $A = (a)$ and $H = (h)$, this is $\frac ha$.
2. $\operatorname{tr}(A^j \cdot HA^{m - 1 - j}) = \operatorname{tr}(HA^{m - 1 - j} \cdot A^j) = \operatorname{tr}(HA^{m - 1}) = \operatorname{tr}(A^{m - 1}H)$ for each $j$. There are $m$ terms. For $m = 2$ we have $DP(A)H = AH + HA$, and this is $2AH$ only if $A$ and $H$ commute.
3. Matrices do not commute in general, but under the trace a product of two may be turned round. So in part 2 the rule for numbers returns after taking the trace: $m\,x^{m - 1}$. In part 1 nothing had to be turned round. There the trace comes from the derivative of the determinant, and $A^{-1}$ stands in the place of $\frac1x$.
:::
