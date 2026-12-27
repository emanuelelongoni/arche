---
id: dev.lin.tensors.maps.in-and-out
title: How does a linear map become a tensor?
status: draft
commission: the reading "how-map-become-tensor" of the inquiry "tensors" in docs/proposals/levels (issue 1297)
checks: dev.lin.tensors.maps.in-and-out/checks/
mathematics: dev.lin.tensors.maps.in-and-out/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Here are two real matrices with $P^2 = P$:

$$\frac1{10}\begin{pmatrix} 1 & 3 \\ 3 & 9 \end{pmatrix} \qquad \frac13\begin{pmatrix} 2 & -1 & -1 \\ -1 & 2 & -1 \\ -1 & -1 & 2 \end{pmatrix}$$

All their entries are fractions. But add the numbers on the diagonal. The first matrix gives $\frac1{10} + \frac9{10} = 1$, and the second $\frac23 + \frac23 + \frac23 = 2$. If you take other real matrices with $P^2 = P$, however ugly, you always find a whole number.

:::write guess line | What is being counted?
Fractions that add up to a whole number, every time: something is being counted. What is it, for these two matrices? What could the diagonal have to do with it?
:::

## Measure, then multiply

Let $V$ and $W$ be vector spaces over a field $K$. What is the simplest linear map $V \to W$ that is not $0$? Take [a functional][^functional] $f \ne 0$ on $V$ and a vector $w \ne 0$ in $W$. [Measure, and multiply $w$ by the result][^box]:

$$v \mapsto f(v)\,w .$$

[^functional]: A linear map $V \to K$, that is, an element of the dual space $V^*$. See [Which measurements read off the coordinates?](/read/dev.lin.dual.basis.three-heights)

[^box]: ![in-and-out]
  A vector goes in, a number passes through the middle, and a multiple of $w$ comes out.

Whatever goes in, only one number gets through. So the image is the line of $w$. (If $f$ or $w$ is $0$, the same rule gives the map $0$.)

:::pause
Let $V = K^n$ and $W = K^m$, let $f(v) = f_1v_1 + \dots + f_nv_n$ and $w = (w_1, \dots, w_m)$. What is the matrix of $v \mapsto f(v)\,w$?
+++
The $j$-th basis vector goes to $f_jw$. So in row $i$ and column $j$ stands $w_if_j$. It is the column $w$ times the row $f$.
:::

The map $v \mapsto f(v)w$ depends on the pair $(f, w)$, and it is linear in $f$ and in $w$. So [it passes through the tensor product](/read/dev.lin.tensors.universal.place-for-pairs): there is a linear map that sends $f \otimes w$ to it.

:::atom lin.multilinear.tensor-basis | Tensors as maps
Let $V$ and $W$ be vector spaces over a field $K$.

(a) There is exactly one linear map $\Phi : V^* \otimes W \to \operatorname{Hom}(V, W)$ with $\Phi(f \otimes w)(v) = f(v)w$. It is injective. Its image is the set of all linear maps $V \to W$ whose image has finite dimension.

(b) $\Phi$ is an isomorphism if $V$ or $W$ has finite dimension, and only then.
:::

[Here][^hom] $\operatorname{Hom}(V, W)$ is the space of all linear maps from $V$ to $W$.

[^hom]: Maps are added and multiplied by numbers value by value: $(S + T)(v) = S(v) + T(v)$ and $(cT)(v) = c\,T(v)$.

:::aloud
$V^*$ | V star, or: the dual of V
$f \otimes w$ | f tensor w
$\operatorname{Hom}(V, W)$ | hom V W, or: the linear maps from V to W
:::

:::pause
Let $T : V \to W$ have an image of finite dimension, with the basis $w_1, \dots, w_r$. Write $T$ as a sum of $r$ maps of the form $v \mapsto f(v)w$.
+++
Each $T(v)$ is $f_1(v)w_1 + \dots + f_r(v)w_r$ with exactly one list of coefficients. These coefficients depend linearly on $v$, because $T$ does. So the $f_k$ are functionals, and $T$ is the sum of the maps $v \mapsto f_k(v)w_k$. In other words, $T = \Phi(f_1 \otimes w_1 + \dots + f_r \otimes w_r)$.
:::

And $\Phi$ is injective because one may [collect a tensor][^collect] as $\sum f_k \otimes w_k$ with independent $w_k$. If then $\sum f_k(v)w_k = 0$ for all $v$, all $f_k$ are $0$.

[^collect]: As in [How many products does a tensor need?](/read/dev.lin.tensors.rank.tables-for-adding) The least number of products of a tensor in $V^* \otimes W$ is the dimension of the image of its map.

So in finite dimension *a linear map is a tensor*. From now on we write $f \otimes w$ also for the map. The matrix with a single $1$ in row $i$ and column $j$ is $e_j^* \otimes e_i$, where $e_j^*$ gives the $j$-th coordinate. In infinite dimension the identity of $V$ is not a tensor: too much gets through.

::drills measure

Choose $f$ and $w$ yourself, and send something through.

::live lin-tensors/own-through show=measure

## Lead the output back

Now let $W = V$. A linear map from $V$ to itself is called an *operator* on $V$. What comes out lies in $V$ again, so it can be [led back to the input][^loop], and $f$ can measure $w$. This gives a number, $f(w)$.

[^loop]: ![led-back]
  The output is led back to the input. No vector goes in or comes out any more. A number is left.

It is linear in $f$ and linear in $w$. And this is all that is needed.

:::atom lin.bilinear.trace | The trace without a basis
Let $V$ be a vector space of finite dimension over a field $K$. For $f \in V^*$ and $w \in V$ we read $f \otimes w$ as the operator $v \mapsto f(v)w$. So $V^* \otimes V$ is the space of all operators on $V$.

(a) There is exactly one linear map $\operatorname{tr} : V^* \otimes V \to K$ with $\operatorname{tr}(f \otimes w) = f(w)$ for all $f$ and $w$.

(b) For an operator $T$ the number $\operatorname{tr}(T)$ is the sum of the diagonal entries of the matrix of $T$, in every basis of $V$. It is called the *trace* of $T$.

(c) If $W$ has finite dimension too, and $T : V \to W$ and $S : W \to V$ are linear, then $\operatorname{tr}(ST) = \operatorname{tr}(TS)$.

(d) If $P$ is an operator on $V$ with $P^2 = P$, then $\operatorname{tr}(P) = \dim(\operatorname{im} P) \cdot 1$ in $K$.
:::

(In (d) the number $1$ of $K$ is added $\dim(\operatorname{im} P)$ times. In a field with two elements only the parity is left.)

:::pause
Prove (b). Let $T$ have the entries $a_{ij}$ in a basis $e_1, \dots, e_n$. Write $T$ as a tensor, and apply the rule in (a).
+++
$T = \sum a_{ij}\,e_j^* \otimes e_i$. So $\operatorname{tr}(T) = \sum a_{ij}\,e_j^*(e_i)$. Here $e_j^*(e_i)$ is $1$ for $i = j$ and $0$ otherwise. What is left is $\sum a_{ii}$.
:::

Look at what has happened. Nobody had to compare two bases. The number was there before any basis was chosen, and every basis has to show it. We have met the trace [once before][^volume], as a factor of volumes. There it needed volumes. Here it needs almost nothing.

[^volume]: Apply $T$ to one vector of a box at a time, and add up the volumes with their signs. The factor is the trace. See [What does a linear map do to every volume?](/read/dev.lin.det.maps.same-factor)

:::pause
Prove (c) for $T(v) = f(v)w$ and $S(y) = g(y)x$, with functionals $f$ on $V$ and $g$ on $W$ and vectors $w \in W$ and $x \in V$. Why is this enough?
+++
$ST(v) = f(v)g(w)x$, so $ST = g(w) \cdot f \otimes x$ and its trace is $g(w)f(x)$. $TS(y) = g(y)f(x)w$, so its trace is $f(x)g(w)$. They are equal. And both sides of (c) are linear in $S$ and in $T$, and all linear maps are sums of such maps.
:::

Imagine it as a picture: $T$ and $S$ stand on one closed loop, and nobody can say which comes first. And notice what made the proof short. *Two linear maps on a tensor product are equal if they agree on products.*

::proofs check-on-products

::drills trace

Look at your operator in a basis that is not made for it.

::live lin-tensors/own-through show=back

## One argument after the other

The product $V^* \otimes W$ was a space of maps. What are the linear maps *from* a tensor product? They correspond to the bilinear maps. And in a bilinear map $\beta(u, v)$ one can fill in one argument first. Then it still waits for the other. So $u$ gives a linear map $v \mapsto \beta(u, v)$.

:::atom lin.bilinear.curry | Two arguments, one after the other
Let $U$, $V$ and $W$ be vector spaces over a field $K$, and let $\operatorname{Hom}(V, W)$ be the vector space of all linear maps $V \to W$. The map

$$\begin{aligned} & \Psi : \operatorname{Hom}(U \otimes V, W) \\ & \qquad \to \operatorname{Hom}(U, \operatorname{Hom}(V, W)) , \\ & \Psi(\sigma)(u)(v) = \sigma(u \otimes v), \end{aligned}$$

is an isomorphism of vector spaces.
:::

:::pause
How do you find $\sigma$ if you know $\theta = \Psi(\sigma)$?
+++
$(u, v) \mapsto \theta(u)(v)$ is linear in $u$ and in $v$. So there is exactly one linear $\sigma$ on $U \otimes V$ with $\sigma(u \otimes v) = \theta(u)(v)$. This is the universal property once more, and it shows that $\Psi$ is injective and surjective. It is linear, because maps are added value by value.
:::

This holds in every dimension. For $W = K$ it says that a bilinear form on $U \times V$ is the same as a linear map $U \to V^*$: each $u$ becomes a measurement of the vectors in $V$. For example, an inner product on a real space $V$ of finite dimension turns each vector into a functional, and [every functional comes from exactly one vector](/read/dev.lin.spectral.adjoint.tests-for-an-equation). Sets have the same rule: a function of two variables is a function whose values are functions. Programmers call this step *currying*, after the logician Haskell Curry.

::drills one-by-one

:::write whole-proof proof | The trace from one rule
Let $V$ and $W$ be vector spaces of finite dimension over a field $K$. For $f \in V^*$ and $w \in V$ let $f \otimes w$ be the operator $v \mapsto f(v)w$. You may use that every linear map between spaces of finite dimension is a sum of maps $v \mapsto f(v)w$, with $w$ in the target space, and that $V^* \otimes V$ is the space of all operators on $V$. Prove without looking back:

(a) There is exactly one linear map $\operatorname{tr}$ from the operators on $V$ to $K$ with $\operatorname{tr}(f \otimes w) = f(w)$.

(b) In every basis $\operatorname{tr}(T)$ is the sum of the diagonal entries of $T$.

(c) $\operatorname{tr}(ST) = \operatorname{tr}(TS)$ for linear maps $T : V \to W$ and $S : W \to V$.

(d) If $P^2 = P$, then $\operatorname{tr}(P) = \dim(\operatorname{im} P) \cdot 1$.
+++ hint
(d) Write $P = \sum f_k \otimes w_k$ with a basis $w_1, \dots, w_r$ of the image. What is $Pw_j$?
+++
(a) The number $f(w)$ is linear in $f$ and in $w$. So there is exactly one linear map on $V^* \otimes V$ with these values.

(b) Let $Te_j = \sum_i a_{ij}e_i$. Then $T = \sum a_{ij}\,e_j^* \otimes e_i$, since both sides agree on each $e_j$. So $\operatorname{tr}(T) = \sum a_{ij}\,e_j^*(e_i) = \sum a_{ii}$.

(c) Both sides are linear in $S$ and in $T$, and every linear map is a sum of maps through one number. So let $T(v) = f(v)w$ and $S(y) = g(y)x$. Then $ST = g(w) \cdot f \otimes x$ and $TS = f(x) \cdot g \otimes w$, with the traces $g(w)f(x)$ and $f(x)g(w)$.

(d) Let $w_1, \dots, w_r$ be a basis of the image, and $Pv = \sum f_k(v)w_k$. Each $w_j$ is some $Pv$, so $Pw_j = P^2v = Pv = w_j$. This says that $f_k(w_j)$ is $1$ for $k = j$ and $0$ otherwise. So $\operatorname{tr}(P) = \sum f_k(w_k) = r \cdot 1$.
:::

:::recall guess
This was your guess about the fractions:
:::

What is counted is the dimension of the image. The first matrix projects the plane onto the line of $(1, 3)$, the second projects the space onto the plane $x + y + z = 0$. Take a basis of the image and add a basis of the kernel. Then the diagonal consists of ones and zeros, one $1$ for each dimension of the image. In another basis there may be fractions on the diagonal, but its sum stays.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A functional and a vector give a map: measure with $f$, and multiply $w$ by the result. In finite dimension every linear map is a sum of such maps. In general these are the maps with an image of finite dimension.
- In finite dimension the trace is the linear map that sends $f \otimes w$ to $f(w)$. So it needs no basis, and in every basis it is the sum of the diagonal.
- $\operatorname{tr}(ST) = \operatorname{tr}(TS)$, and it is enough to check this on products.
- If $P^2 = P$, the trace counts the dimension of the image. In a field in which $1 + \dots + 1$ can be $0$ it gives this number only as a multiple of $1$.
- A bilinear map $U \times V \to W$ is the same as a linear map $U \to \operatorname{Hom}(V, W)$.
:::

## Problems

:::write average proof | Averages that count
Let a finite group $G$ act on a real vector space $V$ of finite dimension: for each $g \in G$ there is an operator $T_g$ on $V$, with $T_{gh} = T_gT_h$, and $T_1$ is the identity. Let $P = \frac1{|G|}\sum_{g \in G} T_g$.

(a) Show that $T_gP = P$ for all $g$, and that $P^2 = P$. What is the image of $P$?

(b) Find a formula for the dimension of the space of all $v$ with $T_gv = v$ for all $g$.

(c) Let $G$ act on a finite set $X$, and let $V$ be the space with the basis $X$, on which $T_g$ sends the basis vector $x$ to $gx$. What does the formula in (b) say now? (An *orbit* consists of all $gx$ for one $x$.)
+++ hint
(a) If $h$ runs through $G$, so does $gh$. (c) When is $\sum c_xx$ fixed by all $T_g$? What stands on the diagonal of $T_g$?
+++
(a) $T_gP = \frac1{|G|}\sum_h T_{gh} = P$. So $P^2 = \frac1{|G|}\sum_g T_gP = P$. Each $Pv$ is fixed by all $T_g$. And if $v$ is fixed by all $T_g$, then $Pv = v$. So the image is the space of the fixed vectors.

(b) Since $P^2 = P$, its dimension is $\operatorname{tr}(P) = \frac1{|G|}\sum_g \operatorname{tr}(T_g)$. *The dimension of the fixed space is the average of the traces.*

(c) $\sum c_xx$ is fixed exactly if $c$ is constant on each orbit. So the sums over the single orbits are a basis of the fixed space, and the dimension of the fixed space is the number of orbits. On the diagonal of $T_g$ stands $1$ for each $x$ with $gx = x$, and $0$ for the others. So the number of orbits is the average number of points that an element of $G$ leaves fixed. This is the formula from [How do you count orbits of different sizes?](/read/dev.grp.actions.burnside.counting-orbits) There it was found by counting marks in a grid in two ways. *Here the row of $g$ in that grid is the diagonal of $T_g$, and the number of its marks is a trace.*
:::

:::write weyl proof | A difference that cannot be the identity
For operators on a space of finite dimension $n \ge 1$ over $\mathbb{R}$ it is impossible that $ST - TS = 1$, where $1$ is the identity, since the trace of the left side is $0$ and that of the right side is $n$.

(a) On the space of all real polynomials let $X$ multiply by $x$, and let $D$ be the derivative. Calculate $DX - XD$.

(b) Why is this no contradiction? Is $D$ a tensor, that is, a finite sum of maps $f \otimes w$? Is $X$? Is $DX - XD$?

(c) Now let $p$ be a prime number and $K$ the field with $p$ elements. Find two $p$ by $p$ matrices $S$ and $T$ over $K$ with $ST - TS = 1$.
+++ hint
(c) What is the derivative of $x^p$ over $K$? Look at the polynomials of degree less than $p$, and let $x^p$ count as $0$.
+++
(a) $D(xq) - xq' = q$ by the product rule. So $DX - XD = 1$.

(b) The space has infinite dimension. There $V^* \otimes V$ contains only the operators with an image of finite dimension, and only for them does the rule $f \otimes w \mapsto f(w)$ give a trace. $D$ takes every polynomial as a value, the image of $X$ contains $x, x^2, x^3, \dots$, and the image of $1$ is the whole space. So none of the three is a tensor.

(c) Take the polynomials over $K$ of degree less than $p$, with the basis $1, x, \dots, x^{p-1}$. Let $D$ be the derivative, and let $X$ send $x^k$ to $x^{k+1}$ for $k < p - 1$ and $x^{p-1}$ to $0$. For $k < p - 1$ we get $(DX - XD)x^k = (k + 1)x^k - kx^k = x^k$, also for $k = 0$. For $k = p - 1$ we get $0 - (p - 1)x^{p-1} = x^{p-1}$, because $-(p - 1) = 1$ in $K$. So $DX - XD = 1$, and we can take the matrices of $S = D$ and $T = X$. The trace of $1$ is $p \cdot 1 = 0$, and there is no contradiction.

In quantum mechanics position and momentum are operators $Q$ and $P$ with $QP - PQ = i\hbar$, a complex number that is not $0$. The argument with the trace holds over $\mathbb{C}$ too. *So there they cannot be matrices of finite size.*
:::

:::write only-one proof | Is there another trace?
Let $K$ be a field, $n \ge 1$, and $M$ the space of all $n$ by $n$ matrices over $K$.

(a) Let $A \in M$ with $\operatorname{tr}(AT) = 0$ for all $T \in M$. Show that $A = 0$.

(b) Conclude that for every linear $\varphi : M \to K$ there is exactly one $A \in M$ with $\varphi(T) = \operatorname{tr}(AT)$ for all $T$.

(c) Let $\varphi$ also satisfy $\varphi(ST) = \varphi(TS)$ for all $S, T$. Which $A$ are possible? What does this say about $\varphi$?
+++ hint
(a) Take the matrices with a single $1$. (c) $\operatorname{tr}(AST) = \operatorname{tr}(ATS)$ can be written as $\operatorname{tr}(\dots T) = 0$ for all $T$.
+++
(a) Let $E_{ij}$ have a single $1$, in row $i$ and column $j$. Then $\operatorname{tr}(AE_{ij}) = a_{ji}$. So all entries of $A$ are $0$.

(b) $A \mapsto (T \mapsto \operatorname{tr}(AT))$ is a linear map from $M$ to its dual space. By (a) it is injective. Both spaces have the dimension $n^2$, so it is bijective.

(c) $\operatorname{tr}(ATS) = \operatorname{tr}(SAT)$, by the rule for two factors $AT$ and $S$. So $\operatorname{tr}((AS - SA)T) = 0$ for all $T$, and by (a) $AS = SA$ for all $S$. A matrix that commutes with all others is a multiple $c$ of the identity. (Commuting with $E_{ij}$ gives $a_{ii} = a_{jj}$ and $a_{ki} = 0$ for $k \ne i$.) So $\varphi(T) = c\operatorname{tr}(T)$. And each $c$ is possible, since the trace itself has the property. *Up to a factor the trace is the only linear function that does not care about the order of two factors.*
:::
