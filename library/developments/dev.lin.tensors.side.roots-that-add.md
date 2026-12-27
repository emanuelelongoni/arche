---
id: dev.lin.tensors.side.roots-that-add
title: What does a tensor product do to maps?
status: draft
commission: the reading "what-tensor-product-do-to-maps" of the inquiry "tensors" in docs/proposals/levels (issue 1297)
checks: dev.lin.tensors.side.roots-that-add/checks/
mathematics: dev.lin.tensors.side.roots-that-add/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The number $\sqrt2$ is a root of $t^2 - 2$, and $\sqrt3$ is a root of $t^2 - 3$. Is $\sqrt2 + \sqrt3$ also a root of a polynomial with whole coefficients, not all $0$? With a little luck one finds it. The square of the number is $5 + 2\sqrt6$. So $t = \sqrt2 + \sqrt3$ satisfies $(t^2 - 5)^2 = 24$, that is, $t^4 - 10t^2 + 1 = 0$.

But what about $\sqrt2 + \sqrt[3]3$? Or about the sum of $\sqrt2$ and a zero of $t^5 - t - 1$? No zero of this polynomial can be written with whole numbers, the four operations and signs like $\sqrt{\phantom{x}}$ and $\sqrt[3]{\phantom{x}}$. There is a way that always works, and it needs no luck. One puts the numbers into matrices.

$$A = \begin{pmatrix} 0 & 2 \\ 1 & 0 \end{pmatrix} \qquad B = \begin{pmatrix} 0 & 3 \\ 1 & 0 \end{pmatrix}$$

These matrices consist of whole numbers. We have $A(\sqrt2, 1) = \sqrt2\,(\sqrt2, 1)$ and $B(\sqrt3, 1) = \sqrt3\,(\sqrt3, 1)$. So $\sqrt2$ is an eigenvalue of $A$, and $\sqrt3$ is one of $B$.

:::write guess line | Add the matrices?
Is $\sqrt2 + \sqrt3$ an eigenvalue of $A + B$? Try it. If not, what would have to be different, so that the eigenvalues can be added?
:::

## Side by side

The matrices $A$ and $B$ act on the same plane, and they get into each other's way. So let us give each its own space. Let $A$ act on $U$ and $B$ on $V$. On $U \otimes V$ both can act side by side. (In this reading $1$ also stands for the identity of a space, and a number $c$ for $c$ times the identity.)

:::atom lin.bilinear.maps | The tensor product of two linear maps
Let $f : U \to U'$ and $g : V \to V'$ be linear maps between vector spaces over a field $K$. There is exactly one linear map $f \otimes g : U \otimes V \to U' \otimes V'$ with

$$(f \otimes g)(u \otimes v) = f(u) \otimes g(v)$$

for all $u \in U$, $v \in V$.

(a) $1 \otimes 1 = 1$, and $(f' \otimes g')(f \otimes g) = (f'f) \otimes (g'g)$ for linear maps $f' : U' \to U''$ and $g' : V' \to V''$.
:::

:::pause
Why is there such a map, and why only one? And why does (a) hold?
+++
$f(u) \otimes g(v)$ is linear in $u$ and in $v$. So [there is exactly one linear map](/read/dev.lin.tensors.universal.place-for-pairs) with these values on the products. In (a) both sides are linear, and they agree on all products $u \otimes v$: both give $f'(f(u)) \otimes g'(g(v))$. So they are equal. And $1 \otimes 1$ sends each $u \otimes v$ to itself, as the identity does.
:::

The map $f \otimes 1$ works only on the first factor, and $1 \otimes g$ only on the second. By (a) both $(f \otimes 1)(1 \otimes g)$ and $(1 \otimes g)(f \otimes 1)$ are $f \otimes g$. *Two maps that work on different factors always commute.*

:::pause
Let $f$ be an operator on $U$ with $f(x) = \lambda x$, and $g$ one on $V$ with $g(y) = \mu y$, where $x, y \ne 0$. What do $f \otimes g$ and $f \otimes 1 + 1 \otimes g$ do to $x \otimes y$?
+++
$(f \otimes g)(x \otimes y) = \lambda x \otimes \mu y = \lambda\mu\,(x \otimes y)$. And $f(x) \otimes y + x \otimes g(y) = (\lambda + \mu)(x \otimes y)$. Also $x \otimes y \ne 0$: $x$ and $y$ belong to bases, so $x \otimes y$ belongs to a basis. So $\lambda\mu$ and $\lambda + \mu$ are eigenvalues.
:::

This is what we wanted. The number $\sqrt2 + \sqrt3$ is an eigenvalue of $M = A \otimes 1 + 1 \otimes B$ on $\mathbb{R}^2 \otimes \mathbb{R}^2$. To see $M$ as a matrix, take the basis $e_1 \otimes e_1$, $e_1 \otimes e_2$, $e_2 \otimes e_1$, $e_2 \otimes e_2$. Then $M$ consists of [four blocks][^blocks]:

$$M = \begin{pmatrix} B & 2 \cdot 1 \\ 1 & B \end{pmatrix} = \begin{pmatrix} 0 & 3 & 2 & 0 \\ 1 & 0 & 0 & 2 \\ 1 & 0 & 0 & 3 \\ 0 & 1 & 1 & 0 \end{pmatrix}$$

[^blocks]: The entries of $A$ stand in front of whole blocks. Both blocks on the diagonal are $B$, because the diagonal of $A$ is $0$.

Its entries are whole numbers. So its characteristic polynomial has whole coefficients and begins with $t^4$, and $\sqrt2 + \sqrt3$ is a root of it. We were not lucky. [This works for the roots of any two such polynomials][^cube].

[^cube]: With the matrix $\begin{pmatrix} 0 & 0 & 3 \\ 1 & 0 & 0 \\ 0 & 1 & 0 \end{pmatrix}$ for $\sqrt[3]3$ one gets a matrix of size six, and for $\sqrt2 + \sqrt[3]3$ the polynomial $t^6 - 6t^4 - 6t^3 + 12t^2 - 36t + 1$.

:::pause
Calculate $M^2$ without the big matrix, and find the polynomial from the beginning again.
+++
$A \otimes 1$ and $1 \otimes B$ commute, $A^2 = 2$ and $B^2 = 3$. So $M^2 = 2 + 2\,A \otimes B + 3 = 5 + 2\,A \otimes B$. And $(A \otimes B)^2 = A^2 \otimes B^2 = 6$. So $(M^2 - 5)^2 = 24$, and this is $M^4 - 10M^2 + 1 = 0$. Applied to the eigenvector it says that $t^4 - 10t^2 + 1$ has the root $\sqrt2 + \sqrt3$. It is the calculation from the beginning, but now it is a calculation with matrices of whole numbers.
:::

::drills side

Take two polynomials of your own. There is nothing to be lucky about.

::live lin-tensors/own-roots

## Numbers that satisfy an equation

A complex number is called *algebraic* if it is a root of a polynomial $t^n + p_{n-1}t^{n-1} + \dots + p_0$ with rational coefficients, $n \ge 1$. Each such number is an eigenvalue of [a rational matrix][^companion].

[^companion]: The matrix that sends $(x_0, \dots, x_{n-1})$ to $(x_1, \dots, x_{n-1}, -p_0x_0 - \dots - p_{n-1}x_{n-1})$ multiplies $(1, \alpha, \dots, \alpha^{n-1})$ by $\alpha$. See also [When does one vector carry the whole operator?](/read/dev.lin.annihilate.cyclic.move-the-list)

So the sum and the product of two algebraic numbers are algebraic. The polynomials themselves do not show this at once.

::proofs a-root-for-the-sum

The proof does more than it promises. It gives a polynomial whose degree is the product of the degrees of the two polynomials from which one starts. So the smallest polynomial for $\alpha + \beta$ has at most this degree.

## Ranks, traces, determinants

What else does $f \otimes g$ know about $f$ and $g$?

:::atom lin.bilinear.maps | Numbers of the product, from the numbers of the parts
Let $f : U \to U'$ and $g : V \to V'$ be linear maps between vector spaces over a field.

(a) If $f$ and $g$ are injective, so is $f \otimes g$. If they are surjective, so is $f \otimes g$. If $f$ and $g$ have finite rank, then $\operatorname{rank}(f \otimes g) = \operatorname{rank} f \cdot \operatorname{rank} g$.

(b) If $f$ is an operator on $U$ and $g$ one on $V$, with $\dim U = m \ge 1$ and $\dim V = n \ge 1$ finite, then

$$\begin{aligned} \operatorname{tr}(f \otimes g) & = \operatorname{tr} f \cdot \operatorname{tr} g , \\ \det(f \otimes g) & = (\det f)^n(\det g)^m . \end{aligned}$$
:::

:::pause
Why does $\det f$ appear with the power $n$, the dimension of the *other* space?
+++
$f \otimes g = (f \otimes 1)(1 \otimes g)$. If the products $u_i \otimes v_1$ come first in the basis, then the $u_i \otimes v_2$, and so on, the matrix of $f \otimes 1$ has $n$ blocks on the diagonal, each equal to the matrix of $f$. So its determinant is $(\det f)^n$. In the same way, with another order of the basis, one finds $(\det g)^m$ for $1 \otimes g$. And the determinant of an operator does not depend on the basis.
:::

For the trace let $f(x) = \varphi(x)u$ and $g(y) = \psi(y)v$ with functionals $\varphi, \psi$ and vectors $u, v$. Then $f \otimes g$ sends $x \otimes y$ to $\varphi(x)\psi(y)\,u \otimes v$, and both sides are $\varphi(u)\psi(v)$. [This is enough](/read/dev.lin.tensors.maps.in-and-out), since both sides are linear in $f$ and in $g$.

In (a), if $f$ and $g$ are injective, they send bases to independent lists $f(u_i)$ and $g(v_j)$. These belong to bases, so the products $f(u_i) \otimes g(v_j)$ are independent too. If $f$ and $g$ are surjective, all products $u' \otimes v'$ are reached, and they span. For the rank go in two steps: first onto $\operatorname{im} f \otimes \operatorname{im} g$, which is surjective, and then into $U' \otimes V'$, which is injective.

## More numbers for the same space

The first factor may also be a larger field. A real matrix may have [no eigenvector](/read/dev.lin.invariant.field.quarter-turn) until one allows complex numbers. For a matrix this is easy to say: one takes the same entries and lets it act on $\mathbb{C}^n$. But what does one do with an operator on a real space without a chosen basis? What are "complex multiples" of its vectors?

:::atom lin.bilinear.scalars | More numbers for the same space
Let $K$ be a subfield of a field $L$, and let $V$ be a vector space over $K$. Then $L$ is a vector space over $K$ too. Put $V_L = L \otimes_K V$.

(a) $V_L$ is a vector space over $L$, with $b\,(a \otimes v) = (ba) \otimes v$ for $a, b \in L$ and $v \in V$.

(b) If $(v_i)_{i \in I}$ is a basis of $V$ over $K$, then $(1 \otimes v_i)_{i \in I}$ is a basis of $V_L$ over $L$. So $\dim_L V_L = \dim_K V$.

(c) For an operator $T$ on $V$ there is exactly one operator $T_L$ on $V_L$ over $L$ with $T_L(1 \otimes v) = 1 \otimes Tv$. If $V \ne 0$ has finite dimension, $T_L$ has in the basis $(1 \otimes v_i)$ the same matrix as $T$ in the basis $(v_i)$. So $T$ and $T_L$ have the same determinant and the same characteristic polynomial.
:::

In terms of maps, multiplication by $b$ is $(a \mapsto ba) \otimes 1$, and $T_L$ is $1 \otimes T$.

The sign $\otimes_K$ names the field whose numbers [may cross it][^cross]: $ca \otimes v = a \otimes cv$ for $c \in K$. The numbers of $L$ that do not lie in $K$ stay on their side.

:::aloud
$L \otimes_K V$ | L tensor V over K
$V_L$ | V sub L, or: V over L
:::

[^cross]: In $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}$ the elements $i \otimes i$ and $-1 \otimes 1$ are different: $1 \otimes 1$ and $i \otimes i$ belong to a basis. In $\mathbb{C} \otimes_{\mathbb{C}} \mathbb{C}$ they are equal.

:::pause
Let $l_1, \dots, l_d$ be a basis of $L$ over $K$ and $v_1, \dots, v_n$ one of $V$. Why are $1 \otimes v_1, \dots, 1 \otimes v_n$ a basis of $V_L$ over $L$?
+++
Over $K$ the products $l_k \otimes v_i$ are a basis. So each element is $\sum c_{ki}\,l_k \otimes v_i$ with exactly one table of $c_{ki} \in K$. Collect the terms with the same $v_i$: it is $\sum_i a_i \otimes v_i = \sum_i a_i(1 \otimes v_i)$ with $a_i = \sum_k c_{ki}l_k$ in $L$. The $a_i$ and the $c_{ki}$ determine each other. So there is exactly one list of $a_i$. (If a basis is infinite, the same proof works with finite sums.)
:::

::drills field

:::write whole-proof proof | Sums and products of algebraic numbers
Let $\alpha$ and $\beta$ be complex roots of polynomials $t^m + \dots$ and $t^n + \dots$ with rational coefficients, $m, n \ge 1$. Prove without looking back that $\alpha + \beta$ and $\alpha\beta$ are roots of such polynomials too. (You may use that $\alpha$ is an eigenvalue of a rational matrix of size $m$, and $\beta$ of one of size $n$.)
+++ hint
Let the two matrices act on the factors of $\mathbb{C}^m \otimes \mathbb{C}^n$. Why is $x \otimes y$ not $0$?
+++
Let $Ax = \alpha x$ and $By = \beta y$ with rational matrices $A$, $B$ and complex vectors $x, y \ne 0$. On $\mathbb{C}^m \otimes \mathbb{C}^n$ we get $(A \otimes 1 + 1 \otimes B)(x \otimes y) = Ax \otimes y + x \otimes By = (\alpha + \beta)(x \otimes y)$ and $(A \otimes B)(x \otimes y) = \alpha\beta\,(x \otimes y)$.

Since $x \ne 0$ and $y \ne 0$, they belong to bases, and $x \otimes y$ belongs to a basis of the tensor product. So it is not $0$, and $\alpha + \beta$ and $\alpha\beta$ are eigenvalues.

In the basis of the $e_i \otimes e_j$ the entries of $A \otimes B$ are products $a_{ki}b_{lj}$, and those of $A \otimes 1 + 1 \otimes B$ are sums of such products with entries of an identity matrix. So both matrices are rational. Their characteristic polynomials have rational coefficients and begin with $t^{mn}$, and the eigenvalues are roots of them.
:::

:::recall guess
This was your guess about $A + B$:
:::

For the matrices of the beginning $A + B$ has the rows $0, 5$ and $2, 0$. Its square is $10$, and its eigenvalues are $\sqrt{10}$ and $-\sqrt{10}$. Neither is $\sqrt2 + \sqrt3$. The two matrices have no eigenvector in common. On the tensor product $A \otimes 1$ and $1 \otimes B$ do have common eigenvectors: all $x \otimes y$, where $x$ is an eigenvector of $A$ and $y$ one of $B$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Two linear maps give one on the tensor product, $u \otimes v \mapsto f(u) \otimes g(v)$. Maps that work on different factors commute.
- From an eigenvalue $\lambda$ of $f$ and an eigenvalue $\mu$ of $g$ one gets the eigenvalue $\lambda\mu$ of $f \otimes g$ and the eigenvalue $\lambda + \mu$ of $f \otimes 1 + 1 \otimes g$.
- So sums and products of algebraic numbers are algebraic, and one can calculate a polynomial.
- Finite ranks are multiplied. In finite dimension traces are multiplied too, and in the determinant each factor gets the dimension of the other space as a power.
- $L \otimes_K V$ is the space $V$ with more numbers. Each basis $(v_i)$ of $V$ gives the basis $(1 \otimes v_i)$ over $L$, and in it an operator keeps its matrix.
:::

## Problems

:::write cube proof | Walks on a cube
The corners of the cube of dimension $d \ge 1$ are the lists of $d$ zeros and ones. Two corners are joined by an edge if they differ in exactly one place. Let $Q_d$ be the real matrix with one row and one column for each corner, which has $1$ where two corners are joined, and $0$ elsewhere.

(a) Write $Q_2$, and then $Q_d$, with tensor products of the matrix $J = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ and identity matrices.

(b) Find all eigenvalues of $Q_d$, and how often each one occurs.

(c) A walk of length $l$ goes $l$ times along an edge. In how many ways can one walk from a corner back to the same corner? Find a formula, and test it for $d = 3$ and $l = 4$.
+++ hint
(b) $J$ has the eigenvectors $(1, 1)$ and $(1, -1)$. (c) The number of walks of length $l$ from corner $a$ to corner $b$ is an entry of $Q_d^{\,l}$. What is the sum of the diagonal?
+++
(a) A corner is a list $(a_1, \dots, a_d)$, and we read it as the basis vector $e_{a_1} \otimes \dots \otimes e_{a_d}$ in a product of $d$ planes. The matrix $J$ exchanges $e_0$ and $e_1$. So $Q_2 = J \otimes 1 + 1 \otimes J$, and $Q_d$ is the sum of the $d$ maps that apply $J$ in one factor and $1$ in all others. (One forms products of several spaces one after the other, and may leave out the brackets.)

(b) $J$ has the eigenvalue $1$ with $x = (1, 1)$ and $-1$ with $y = (1, -1)$, and $x, y$ is a basis. So the products of $d$ vectors, each $x$ or $y$, are a basis. If $y$ occurs $k$ times, the product is an eigenvector for $(d - k) - k = d - 2k$. So the eigenvalues are $d - 2k$ for $k = 0, \dots, d$, and $d - 2k$ occurs $\binom dk$ times.

(c) By the rule for multiplying matrices the entry of $Q_d^{\,l}$ at $a$ and $b$ is the sum of all products $q_{ac_1}q_{c_1c_2} \cdots q_{c_{l-1}b}$. Each product is $1$ if $a, c_1, \dots, b$ is a walk, and $0$ otherwise. So the trace is the sum of the numbers of closed walks over all $2^d$ corners. All corners are alike: exchanging $0$ and $1$ at some places keeps all edges, and it can bring any corner to any other. So the number is

$$\frac1{2^d}\sum_{k=0}^d \binom dk (d - 2k)^l .$$

For $d = 3$ and $l = 4$ this is $\frac18(81 + 3 + 3 + 81) = 21$. Counted directly: a walk comes back exactly if each direction is used an even number of times. One direction four times gives $3$ walks, and two directions twice each give $3 \cdot 6 = 18$. Together these are $21$.
:::

:::write twice proof | The complex numbers, twice
(a) The map $(x, y) \mapsto (xy, x\overline y)$ from $\mathbb{C} \times \mathbb{C}$ to $\mathbb{C}^2$ is bilinear over $\mathbb{R}$. Show that it gives an isomorphism $\mu : \mathbb{C} \otimes_{\mathbb{R}} \mathbb{C} \to \mathbb{C}^2$ of real vector spaces.

(b) On $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}$ one can multiply by the rule $(x \otimes y)(x' \otimes y') = xx' \otimes yy'$, because the right side is linear over $\mathbb{R}$ in each of the four numbers. Show that $\mu$ respects products, if pairs are multiplied entry by entry.

(c) Find two elements of $\mathbb{C} \otimes_{\mathbb{R}} \mathbb{C}$ that are not $0$ and have the product $0$. Which elements have the square $1 \otimes 1$?
+++ hint
(c) Look for the elements that $\mu$ sends to $(1, 0)$ and $(0, 1)$, or to multiples of them. How many square roots has $(1, 1)$?
+++
(a) The basis vectors $1 \otimes 1$, $1 \otimes i$, $i \otimes 1$, $i \otimes i$ go to $(1, 1)$, $(i, -i)$, $(i, i)$ and $(-1, 1)$. These are independent over $\mathbb{R}$: from $a(1, 1) + b(i, -i) + c(i, i) + d(-1, 1) = 0$ follow $a - d = 0$ and $a + d = 0$ in the real parts, and $b + c = 0$ and $c - b = 0$ in the imaginary parts. And $\mathbb{C}^2$ has the real dimension $4$.

(b) Both sides are linear in each of the two elements, so it is enough to compare products of the form $x \otimes y$. There $(xx'yy', xx'\overline{yy'})$ is $(xy, x\overline y) \cdot (x'y', x'\overline{y'})$.

(c) $i \otimes 1 - 1 \otimes i$ goes to $(0, 2i)$ and $i \otimes 1 + 1 \otimes i$ to $(2i, 0)$. Their product goes to $(0, 0)$. The square roots of $(1, 1)$ are $(\pm1, \pm1)$, four elements. They come from $\pm(1 \otimes 1)$ and $\pm(i \otimes i)$. *So a tensor product of two fields need not be a field. This one is two copies of $\mathbb{C}$.*
:::

::problem x.lin.bilinear.equation
