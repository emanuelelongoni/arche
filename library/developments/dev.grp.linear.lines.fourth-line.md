---
id: dev.grp.linear.lines.fourth-line
title: How much of a matrix can be read off from lines?
status: draft
commission: the reading "how-group-act-on-lines" of the inquiry "gl" in docs/proposals/levels (issue 3234)
mathematics: dev.grp.linear.lines.fourth-line/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes: []
---

You look at space through a window that shows only lines through $0$. You see where each line goes, but no lengths, and you cannot tell which way an arrow on a line points. Behind the window an invertible real $3 \times 3$ matrix is at work.

You watch the three axes. Each of them goes to itself. *Must every line go to itself?*

No. The matrix may stretch the first axis by $1$, the second by $2$ and the third by $3$. The axes stay, but $e_1 + e_2$ goes to $e_1 + 2e_2$, and that is on another line.

:::write guess line | Write your guess
Suppose you find a fourth line that also goes to itself. Is this enough to know that every line does?
:::

## A fourth line

The three axes leave three numbers free, one factor for each axis: $g = \operatorname{diag}(\lambda_1, \lambda_2, \lambda_3)$. Let the fourth line be the line through $w = (\alpha, \beta, \gamma)$. That it is kept means that $gw = \mu w$ for some number $\mu$:

$$(\lambda_1\alpha,\ \lambda_2\beta,\ \lambda_3\gamma) = (\mu\alpha,\ \mu\beta,\ \mu\gamma) .$$

:::pause
What follows if $\alpha$, $\beta$, $\gamma$ are all different from $0$? And what if $\gamma = 0$?
+++
If none of them is $0$, one may divide: $\lambda_1 = \mu$, $\lambda_2 = \mu$, $\lambda_3 = \mu$. All factors are equal, and $g$ multiplies every vector by $\mu$. So every line stays.

If $\gamma = 0$, the third equation says $0 = 0$. It does not speak about $\lambda_3$.
:::

So not every fourth line will do.

:::atom grp.invertible.false-four-lines | Too much to hope for
Let $g$ be an invertible real $3 \times 3$ matrix that maps four different lines through $0$ into themselves, and let the four lines not all lie in one plane. Then $g$ multiplies every vector by the same number.
:::

The matrix $\operatorname{diag}(1, 1, 2)$ [keeps the axes and the line through $e_1 + e_2$][^plane]. The fourth line lies in the plane of two axes, and so it compares only two of the three factors. *The fourth line has to tie all three factors together.* It does so exactly if it lies in none of the three planes spanned by two axes.

[^plane]: ![plane]
  Three axes and a fourth line. On the left it lies in the plane of the first two. On the right it is in the open.

One can say this without giving one line a special part: *every three of the four lines span the space.* In $n$ dimensions one takes $n + 1$ lines, and asks that every $n$ of them span the space. Such a list of lines is called a *frame*.

:::pause
The four lines of a frame in space all go to *themselves* only if the matrix is a multiple of the identity. Now let the images be other lines, $m_1, m_2, m_3, m_4$. For which images is there a matrix, and how many are there?
+++
An invertible matrix carries a basis to a basis. So every three of the images must span the space as well: *the images are a frame, too.*

Let this be so. Choose vectors $v_1, v_2, v_3$ other than $0$ on the first three lines. They form a basis. A vector other than $0$ on the fourth line is $a_1v_1 + a_2v_2 + a_3v_3$, and no $a_i$ is $0$, because otherwise the fourth line would lie in one plane with two of the others. Now replace each $v_i$ by $a_iv_i$, which spans the same line. (Over the real numbers this multiplies the length by $|a_i|$, and it reverses the direction exactly if $a_i < 0$.) Then $v_1 + v_2 + v_3$ is on the fourth line. Do the same with $w_1, w_2, w_3$ on the lines $m_1, m_2, m_3$. The matrix with $v_i \mapsto w_i$ does what we want.

If $h$ is another one, then $hv_i = \lambda_iw_i$, and $\lambda_1w_1 + \lambda_2w_2 + \lambda_3w_3$ is a multiple of $w_1 + w_2 + w_3$. So the three factors are equal, and $h$ is a multiple of the first matrix.
:::

[Between two bases there is exactly one invertible matrix](/read/dev.grp.linear.count.coin-tosses). With lines we know the vectors of a basis only up to three factors. The fourth line removes two of them: choose $v_1, v_2, v_3$ that span the first three lines so that $v_1 + v_2 + v_3$ lies on the fourth, and $w_1, w_2, w_3$ in the same way for the images. Then $v_i \mapsto w_i$ is the matrix, and only one common factor is free.

:::atom grp.linear.projective-frames | Between two frames there is one matrix, up to a factor
Let $F$ be a field and $n \ge 2$. Let $\ell_1, \dots, \ell_{n+1}$ be lines through $0$ in $F^n$ such that every $n$ of them span $F^n$, and let $m_1, \dots, m_{n+1}$ be lines with the same property. Then there is an invertible matrix that carries $\ell_i$ to $m_i$ for every $i$. Any two such matrices differ only by a factor from $F$.
:::

In the plane, $n = 2$, this speaks of *three* lines, and "every two of them span the plane" means only that they are different. So three lines may go to any three different lines, and then the way of every other line is settled.

::live grp-linear/own-lines

*The same theorem tells how much one must know of [a photograph of a plane](/read/dev.geo.infinity.frames.boat-in-the-painting) to know all of it.* Let the camera not lie in the plane itself, so that the plane does not look like a line. Then four points of the plane and their images are enough if no three of the four points lie on one line. There the points of the picture are what one looks at, and nobody asks for the factor. Here we are after the matrix, and the factor is the one thing that the lines hide.

::drills frames

## Every line, and hardly any

:::atom grp.linear.line-fixing-matrices-are-scalars | What keeps every line
An invertible matrix maps every line through $0$ into itself exactly if it is a multiple of the identity.
:::

This is now clear, for the lines of one frame are enough. A matrix can also keep no line at all, as a quarter turn of the real plane shows. Here we look for a matrix that keeps exactly one line, and one that we choose. A slide of the plane, $(x, y) \mapsto (x + y, y)$, keeps the first axis. A vector $(x, y)$ with $y \ne 0$ is moved to the side.

A kept line need not consist of vectors that stay where they are, for they could all be multiplied by a number. For the matrices that follow this number will always be $1$.

In every dimension, and for every line, there is such a matrix. Let $v_1$ be a vector other than $0$ on the line. Complete it to a basis $v_1, \dots, v_n$, and let

$$s(v_1) = v_1, \qquad s(v_i) = v_i + v_{i-1} \quad (i \ge 2) .$$

:::pause
Which vectors does $s$ leave where they are?
+++
$s(c_1v_1 + \dots + c_nv_n) - (c_1v_1 + \dots + c_nv_n) = c_2v_1 + c_3v_2 + \dots + c_nv_{n-1}$. This is $0$ only if $c_2 = \dots = c_n = 0$. So $s$ fixes exactly the multiples of $v_1$.

It keeps no other line either. Let $s(x) = \lambda x$ with $x \ne 0$, and compare the last coefficient of $x$ that is not $0$. The map $s$ does not change it, so $\lambda = 1$.
:::

*So one can point at any line with a matrix: it is the set of all vectors that this matrix leaves alone.* This helps with a question that does not speak of lines at all.

## Who commutes with everybody?

Which invertible matrices $z$ satisfy $zg = gz$ for all invertible matrices $g$? The multiples of the identity do. One could write down $zg = gz$ for clever matrices $g$ and compare the entries. Lines give the answer with less work.

:::pause
Let $z$ commute with every invertible matrix, and take the matrix $s$ that leaves exactly the multiples of $v_1$ where they are. What can you say about $zv_1$?
+++
$s(zv_1) = z(sv_1) = zv_1$. So $s$ leaves $zv_1$ where it is, and $zv_1$ is a multiple of $v_1$. The line through $v_1$ is kept by $z$.
:::

The line was any line. So $z$ keeps every line, and we know what that means.

:::atom grp.linear.centre-of-gl | What commutes with every invertible matrix
Let $F$ be a field and $n \ge 1$. The invertible $n \times n$ matrices that commute with all invertible $n \times n$ matrices are the multiples $a \cdot 1$ of the identity with $a \in F$, $a \ne 0$.
:::

The elements of a group that commute with all others form its *centre*.

*What commutes with a movement respects what the movement leaves alone.* This is the whole trick, and it works far from matrices. Let two permutations $f$ and $g$ of a set commute. If $gx = x$, then $g(fx) = f(gx) = fx$. So $f$ maps fixed points of $g$ to fixed points of $g$. The inverse of $f$ commutes with $g$ too and does the same, so every fixed point of $g$ is the image of one.

## What the window does not show

The invertible matrices act on the set of the lines. [What does this action forget?](/read/dev.grp.actions.coset-spaces.kernel-is-the-core)

:::atom grp.linear.kernel-on-lines | What acts trivially on the lines
Two invertible matrices move all lines through $0$ in the same way exactly if one is a multiple of the other.
:::

Over the real numbers $g$, $2g$ and $-g$ look alike behind the window. In the real plane the half turn is $-1$, and *nobody can see it by looking at lines*. The determinant of $cg$ is $c^n \det g$. So lines tell the determinant only up to a factor $c^n$ with $c \ne 0$. What this hides depends on the field and on $n$. In the real plane $c^2$ can be every positive number and no other, so lines tell the sign of the determinant and nothing more about it.

If matrices that differ by a factor are taken as one, a new group arises. It is called the *projective linear group* $PGL_n(F)$, and the lines through $0$ are the points of a *projective space*. Over a field with $q$ elements each class has $q - 1$ matrices.

:::pause
In the plane over the field with three elements there are four lines through $0$. How many permutations of the four lines come from invertible matrices? Which ones?
+++
There are $(9 - 1)(9 - 3) = 48$ invertible matrices and two factors, $1$ and $-1$. So there are $24$ different movements of the lines. And four lines have $4 \cdot 3 \cdot 2 \cdot 1 = 24$ permutations. *All of them occur.*
:::

::drills centre

:::write whole-proof proof | From lines to the matrix
Let $F$ be a field and $n \ge 1$. Prove without looking back: if an invertible $n \times n$ matrix $z$ commutes with all invertible matrices, it is a multiple of the identity.
+++ hint
For a vector $v \ne 0$ find an invertible matrix that leaves exactly the multiples of $v$ where they are.
+++ hint
At the end compare the factors at $e_1, \dots, e_n$ and at their sum.
+++
*Every line is kept.* Let $v \ne 0$. Complete $v = v_1$ to a basis $v_1, \dots, v_n$ and let $s(v_1) = v_1$, $s(v_i) = v_i + v_{i-1}$ for $i \ge 2$. In this basis the matrix of $s$ is triangular with ones on the diagonal, so $s$ is invertible. If $x = \sum c_iv_i$, then $sx - x = \sum_{i\ge2}c_iv_{i-1}$, and this is $0$ only if $c_i = 0$ for all $i \ge 2$. So $s$ fixes exactly the multiples of $v$. Now $s(zv) = z(sv) = zv$, and so $zv$ is a multiple of $v$.

*All factors are equal.* So $ze_i = \lambda_ie_i$, and $z(e_1 + \dots + e_n) = \mu(e_1 + \dots + e_n)$. The left side of the last equation is $\lambda_1e_1 + \dots + \lambda_ne_n$. The $e_i$ are a basis, and so $\lambda_i = \mu$ for all $i$. So $z$ multiplies each basis vector, and with them every vector, by $\mu$.
:::

:::recall guess
It is enough if the fourth line lies in none of the three planes through two of the axes. Otherwise a factor may stay free. This was your guess about the fourth line:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The images of the lines tell everything about an invertible matrix except a common factor.
- One line more than a basis is enough, if every $n$ of the $n + 1$ lines span the space. The last line ties the $n$ factors together. To check this, write a vector of the last line, other than $0$, in the basis from the first $n$ lines. If a coefficient is $0$, the last line says nothing about the factor that belongs to it.
- A matrix that commutes with $s$ sends vectors that $s$ fixes to vectors that $s$ fixes. If it is invertible, it maps the set of these vectors onto itself. So one finds what commutes with everything: only the multiples of the identity.
- If you compare many things and one number stays free, look for one more thing that depends on all of them.
:::

## Problems

::problem x.grp.invertible.three-lines

:::write up-to-a-factor proof | Commuting up to a factor
Let $F$ be a field and $n \ge 2$. An invertible matrix $h$ commutes with every invertible matrix *up to a factor*: for each invertible $g$ there is a number $c(g) \ne 0$ in $F$ with $hg = c(g)\,gh$.

(a) Show that $c(gg') = c(g)c(g')$.

(b) Let $s$ be an invertible matrix that fixes exactly the multiples of $v \ne 0$, and such that in some basis $s$ is triangular with ones on the diagonal. Show that $c(s) = 1$.

(c) Conclude that $h$ is a multiple of the identity. What does this say about the group of matrices up to a factor?

(d) Find two invertible real $2 \times 2$ matrices $g$ and $h$ with $hg = -gh$. Why is this no contradiction?
+++ hint
(b) $hsh^{-1} = c(s)\,s$. Which eigenvalues have the two sides?
+++
(a) $hgg' = c(g)\,ghg' = c(g)c(g')\,gg'h$. Compare with $hgg' = c(gg')\,gg'h$, where $gg'h$ is not the zero matrix.

(b) $hsh^{-1} = c(s)s$. The left side is $s$ in another basis, so its only eigenvalue is $1$. The right side is triangular in some basis with $c(s)$ on the diagonal, so its only eigenvalue is $c(s)$. Hence $c(s) = 1$.

(c) So $h$ commutes with $s$, and $hv$ is fixed by $s$. So $hv$ is a multiple of $v$. As such an $s$ exists for each $v \ne 0$, the matrix $h$ keeps every line, and it is a multiple of the identity. *In the group $PGL_n(F)$ only the identity commutes with every element.* When the scalars are divided out, no new ones appear.

(d) Take $g = \operatorname{diag}(1, -1)$ and let $h$ exchange $e_1$ and $e_2$. Then $hge_1 = e_2$ and $ghe_1 = -e_2$, and in the same way $hge_2 = -e_1$ and $ghe_2 = e_1$. Two matrices may commute up to a factor. But $h$ would have to do this with *every* invertible matrix, and there are some with which it does not.
:::
