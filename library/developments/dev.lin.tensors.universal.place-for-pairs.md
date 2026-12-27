---
id: dev.lin.tensors.universal.place-for-pairs
title: What is a tensor?
status: draft
commission: the reading "what-tensor" of the inquiry "tensors" in docs/proposals/levels (issue 1297)
checks: dev.lin.tensors.universal.place-for-pairs/checks/
mathematics: dev.lin.tensors.universal.place-for-pairs/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

A rectangle has the sides $a$ and $b$. If one side is doubled, the area is doubled. But if both are doubled, [the area is four times as large][^double]. So the area is not a linear function of the pair $(a, b)$, for a linear function would only double.

[^double]: ![double]
  A rectangle, then one side doubled, then both sides doubled.

The same happens with two vectors $u = (x_1, x_2)$ and $v = (y_1, y_2)$ in the plane. Their inner product $x_1y_1 + x_2y_2$, and the [area with a sign](/read/dev.lin.det.sign.two-squares) of the parallelogram that they span, $x_1y_2 - x_2y_1$, are not linear functions of the four numbers $x_1, x_2, y_1, y_2$.

:::write guess line
Can one calculate some *other* numbers from $u$ and $v$, so that the inner product, the area, and all functions of the same kind become linear functions of them? How many numbers would you take?
:::

## Other numbers for a pair

Take the four products:

$$s(u, v) = (x_1y_1,\; x_1y_2,\; x_2y_1,\; x_2y_2) .$$

This is a point $(p, q, r, t)$ of $\mathbb{R}^4$. On $\mathbb{R}^4$ the inner product is $p + t$, and the area is $q - r$. Both are linear. We have not changed the two functions. *We have given the pair a new place, and from there they look linear.* (The place does not tell the pair: $(2u, v)$ and $(u, 2v)$ have the same one.) For these two functions alone, two numbers would have been enough, namely their own values. But the four products can do more.

What kind of functions can be treated in this way?

:::atom lin.tensor.universal | Bilinear maps
Let $U$, $V$ and $W$ be vector spaces over a field $K$. A map $f : U \times V \to W$ is *bilinear* if it is linear in each of the two vectors while the other is held fixed.
:::

:::pause
Let $f : \mathbb{R}^2 \times \mathbb{R}^2 \to W$ be any bilinear map. Find a linear map $\sigma : \mathbb{R}^4 \to W$ with $\sigma(s(u, v)) = f(u, v)$ for all $u$ and $v$. Is there more than one?
+++
Write $u = x_1e_1 + x_2e_2$ and $v = y_1e_1 + y_2e_2$ and multiply out:

$$\begin{aligned} f(u, v) = {} & x_1y_1f(e_1, e_1) \\ & + x_1y_2f(e_1, e_2) \\ & + x_2y_1f(e_2, e_1) \\ & + x_2y_2f(e_2, e_2) . \end{aligned}$$

So let $\sigma(p, q, r, t)$ be $p\,f(e_1, e_1) + q\,f(e_1, e_2) + r\,f(e_2, e_1) + t\,f(e_2, e_2)$. There is no other: the four pairs $(e_i, e_j)$ go to the four basis vectors of $\mathbb{R}^4$, and [on a basis the values of $\sigma$ decide everything](/read/dev.lin.bases.maps.any-values).
:::

So the four products are enough for *all* bilinear maps at once, whatever $W$ is. And none of them is superfluous: with only some of the four, one could not get the others back as linear functions, and each of the four is itself bilinear.

::drills bilinear

Now a bilinear map of your own. It is known as soon as four numbers are known.

::live lin-tensors/own-bilinear

## A space made for one purpose

Can we do this for any two vector spaces, without choosing a basis? Let us first say exactly what we want. We look for a space $X$ and a bilinear map $s$ that gives each pair $(u, v)$ its place in $X$.

:::atom lin.tensor.universal | The universal property for bilinear maps
Let $s : U \times V \to X$ be bilinear. The pair $(X, s)$ has the *universal property for bilinear maps* on $U \times V$ if for every vector space $W$ over $K$ and every bilinear $f : U \times V \to W$ there is [exactly one linear map $\sigma : X \to W$][^triangle] with $\sigma(s(u, v)) = f(u, v)$ for all $u \in U$ and $v \in V$.
:::

[^triangle]: ![triangle]
  The curved arrows are bilinear, and the straight one is linear. Every $f$ goes through $X$, in exactly one way.

This says nothing about what the elements of $X$ are. It says what $X$ is *for*. For $\mathbb{R}^2$ and $\mathbb{R}^2$ we have found such a space, $\mathbb{R}^4$ with the four products. Now we build one for any $U$ and $V$.

## Build it

The idea is simple, and a little shameless. We take all pairs as basis vectors, and then we make equal what has to be equal.

Let $\mathcal F$ be the vector space that has the set of *all* pairs $(u, v)$ as a basis. Its vectors are finite formal sums such as $3\,(u, v) - 5\,(u', v')$. Here a pair is only a label. In $\mathcal F$ the vectors $(2u, v)$ and $2\,(u, v)$ have nothing to do with each other: the first is a basis vector, and the second is twice the basis vector $(u, v)$. Even $(0, 0)$ is a basis vector, and not the vector $0$.

But the place of a pair has to be bilinear in $u$ and $v$. So $(2u, v)$ and $2\,(u, v)$ must become equal. So let $S$ be the subspace of $\mathcal F$ that is spanned by all differences which bilinearity makes $0$:

$$\begin{aligned} & (au + bu',\, v) - a\,(u, v) - b\,(u', v) , \\ & (u,\, av + bv') - a\,(u, v) - b\,(u, v') . \end{aligned}$$

Here $u, u'$ are any vectors of $U$, $v, v'$ any vectors of $V$, and $a, b$ any scalars. And now [make $S$ zero](/read/dev.lin.spaces.quotient.make-it-zero).

:::atom lin.tensor.quotient | The tensor product
The *tensor product* of $U$ and $V$ is the quotient space $U \otimes V = \mathcal F / S$. Its elements are called [*tensors*][^names]. The coset of the pair $(u, v)$ is written $u \otimes v$.
:::

[^names]: One reads $u \otimes v$ as "$u$ tensor $v$" and calls it a *product*. But one multiplies a vector of $U$ by a vector of $V$, and gets a tensor. Nothing here says how to multiply two tensors of $U \otimes V$ with each other.

Because $S$ has become zero, the symbols now obey the rules

$$\begin{aligned} (au + bu') \otimes v &= a\,(u \otimes v) + b\,(u' \otimes v) , \\ u \otimes (av + bv') &= a\,(u \otimes v) + b\,(u \otimes v') . \end{aligned}$$

So $(u, v) \mapsto u \otimes v$ is bilinear. *With these rules one can transform one expression into another.* To show that two tensors are different one needs something else, and it comes in the next section.

:::aloud
$U \otimes V$ | U tensor V
$\mathcal F / S$ | F modulo S, or: F mod S
:::

:::pause
What is $0 \otimes v$? And multiply out $(u + u') \otimes (v + v')$.
+++
$0 \otimes v = (0 \cdot u) \otimes v = 0 \cdot (u \otimes v) = 0$, for any $u$. And

$$\begin{aligned} & (u + u') \otimes (v + v') \\ & = u \otimes v + u \otimes v' + u' \otimes v + u' \otimes v' . \end{aligned}$$
:::

:::atom lin.tensor.spans | The products span the tensor product
Every tensor in $U \otimes V$ is a finite sum $r_1\,(u_1 \otimes v_1) + \dots + r_n\,(u_n \otimes v_n)$.
:::

This is clear, since the pairs span $\mathcal F$. And $r\,(u \otimes v) = (ru) \otimes v$, so one can do without the factors $r_i$. But be careful: a tensor is a *sum* of products, and in general it is not one product. In $\mathbb{R}^4$ with the four products one sees the same thing, and we shall find that this space is a copy of $\mathbb{R}^2 \otimes \mathbb{R}^2$. The points $s(u, v) = (p, q, r, t)$ all satisfy $pt = qr$, since both sides are $x_1x_2y_1y_2$. The point $(1, 0, 0, 1)$ does not. It is a sum of two such points.

::drills rules

## Every bilinear map becomes linear

:::atom lin.bilinear.exists | Every bilinear map becomes linear
Let $f : U \times V \to W$ be bilinear. There is exactly one linear map $\sigma : U \otimes V \to W$ with $\sigma(u \otimes v) = f(u, v)$ for all $u \in U$ and $v \in V$.
:::

So $U \otimes V$ serves the purpose for which it was made.

:::pause
Prove it in two steps: first a linear map on $\mathcal F$, then one on $\mathcal F / S$. What do you use in each of them? And why is there only one $\sigma$?
+++
*First step.* The pairs are a basis of $\mathcal F$. [On a basis one may choose the values](/read/dev.lin.bases.maps.any-values). So there is a linear map $F : \mathcal F \to W$ that sends the basis vector $(u, v)$ to $f(u, v)$.

*Second step.* $F$ is $0$ on the vectors that span $S$. For example, $(au + bu', v) - a\,(u, v) - b\,(u', v)$ goes to $f(au + bu', v) - a f(u, v) - b f(u', v)$, and this is $0$ because $f$ is bilinear. So [$F$ passes to the quotient](/read/dev.lin.spaces.quotient.make-it-zero): $\sigma(z + S) = F(z)$ is well defined and linear.

*Only one.* Every tensor is a sum of multiples of products, and on the products the values of $\sigma$ are prescribed.
:::

This is how one defines a linear map on a tensor product. One writes down what it shall do with $u \otimes v$, and checks *one* thing: that the expression is bilinear. If it is, there is such a map, and only one. If it is not, there is none.

:::pause
Is there a linear map $\sigma$ from $U \otimes U$ to $U$ with $\sigma(u \otimes u') = u + u'$ for all $u, u'$? Let $U \ne 0$.
+++
No. If a vector $u' \ne 0$ is held fixed, $u + u'$ is not linear in $u$: for $u = 0$ it is not $0$. One also sees the contradiction directly. Take $u \ne 0$. Then $u \otimes 0 = 0$ would have to go to $u + 0 = u$, but a linear map sends $0$ to $0$.
:::

::drills define

Try to break some rules yourself.

::live lin-tensors/own-rule

## Forget how it was built

We now have two spaces for the pairs of vectors of the plane: $\mathbb{R}^4$ with the four products, and the quotient $\mathcal F / S$ of a gigantic space. They look very different. But they serve the same purpose, and this is enough.

:::atom lin.bilinear.only-one | The universal property leaves no choice
Suppose that $(X, s)$ and $(Y, t)$ both have the universal property for bilinear maps on $U \times V$. Then there is exactly one linear map $\varphi : X \to Y$ with $\varphi(s(u, v)) = t(u, v)$ for all $u \in U$ and $v \in V$. This map is an isomorphism.
:::

:::pause
Prove it. All that you know about $X$ and $Y$ is what they are for. Use it four times.
+++
*Once:* $t$ is bilinear. So by the property of $X$ there is exactly one linear $\varphi : X \to Y$ with $\varphi(s(u, v)) = t(u, v)$.

*Twice:* $s$ is bilinear. So by the property of $Y$ there is a linear $\psi : Y \to X$ with $\psi(t(u, v)) = s(u, v)$.

*Three times:* The map $\psi\varphi : X \to X$ sends $s(u, v)$ to $s(u, v)$. So does the identity map, for which we write $1$. By the property of $X$, applied to the bilinear map $s$ itself, there is only one linear map that does this. So $\psi\varphi = 1$.

*Four times:* In the same way $\varphi\psi = 1$, by the property of $Y$.
:::

The same argument works in many places. In [the reading on products](/read/dev.cat.products.comparison.known-by-arrows) it is used for the set of all pairs, and for its relatives in other parts of mathematics. Only the purpose is another one.

So "the tensor product" is not the name of one set. It is the name of a role. *Whoever plays the role is as good as anybody else, and between two of them there is exactly one translation that respects the places of the pairs.* The construction has shown that somebody can play it. After that one may forget it.

And this is useful at once. How large is $U \otimes V$?

:::pause
Let $(u_i)$ be a basis of $U$ and $(v_j)$ a basis of $V$, finite or infinite. Show that the products $u_i \otimes v_j$ are a basis of $U \otimes V$. Hint: look for another space with the universal property, as $\mathbb{R}^4$ was one.
+++
Let $X$ be a space with a basis of vectors $b_{ij}$, one for each pair $(i, j)$. For $u = \sum x_iu_i$ and $v = \sum y_jv_j$ put $s(u, v) = \sum x_iy_j\,b_{ij}$, a finite sum. This is bilinear, and $s(u_i, v_j) = b_{ij}$.

Let $f$ be bilinear. A linear $\sigma$ with $\sigma(s(u, v)) = f(u, v)$ has to send $b_{ij}$ to $f(u_i, v_j)$. There is exactly one such linear map. It gives $\sum x_iy_j\,f(u_i, v_j) = f(u, v)$. So $X$ has the universal property. The isomorphism from $X$ to $U \otimes V$ sends $b_{ij} = s(u_i, v_j)$ to $u_i \otimes v_j$. And an isomorphism sends a basis to a basis.
:::

So for finite dimensions $\dim(U \otimes V) = \dim U \cdot \dim V$. Try to prove directly in $\mathcal F / S$ that these products are independent, and you will see what the detour has saved.

::drills same

## One pattern, seen before

You have met this way of describing something by its purpose, perhaps without noticing it.

| | given | then there is exactly one |
|---|---|---|
| [a basis](/read/dev.lin.bases.maps.any-values) $B$ of $V$ | any map $B \to W$ | linear map $V \to W$ with these values |
| [the quotient](/read/dev.lin.spaces.quotient.make-it-zero) $V / S$ | a linear map $V \to W$ that is $0$ on $S$ | linear map $V / S \to W$ with $v + S \mapsto$ the value of $v$ |
| the tensor product $U \otimes V$ | a bilinear map $U \times V \to W$ | linear map $U \otimes V \to W$ with $u \otimes v \mapsto$ the value of $(u, v)$ |

[Look at the proof][^first] that every bilinear map becomes linear: it is the first line of the table, followed by the second. [Polynomials](/read/dev.ring.free.universal.what-goes-for-x) are described in the same way: a homomorphism is known from what it does to the coefficients and to the letter, and for the letter one may choose any value that commutes with the values of the coefficients.

[^first]: The first line gives $F$ on $\mathcal F$, and the second gives $\sigma$ on $\mathcal F / S$.

:::write whole-proof proof | Two spaces with one purpose
Let $U$ and $V$ be vector spaces over a field. Let $(X, s)$ and $(Y, t)$ both have the universal property for bilinear maps on $U \times V$: the maps $s : U \times V \to X$ and $t : U \times V \to Y$ are bilinear, and each bilinear map $f : U \times V \to W$ is $\sigma \circ s$ for exactly one linear $\sigma : X \to W$, and $\tau \circ t$ for exactly one linear $\tau : Y \to W$. Prove without looking back that there is exactly one linear $\varphi : X \to Y$ with $\varphi \circ s = t$, and that it is an isomorphism.
+++ hint
Go there and back. Then compare with the identity map.
+++
Since $t$ is bilinear, the property of $X$ gives exactly one linear $\varphi : X \to Y$ with $\varphi \circ s = t$. Since $s$ is bilinear, the property of $Y$ gives a linear $\psi : Y \to X$ with $\psi \circ t = s$.

Now $(\psi\varphi) \circ s = \psi \circ t = s$, and the identity of $X$ satisfies $1 \circ s = s$ too. By the property of $X$ for the bilinear map $s$ there is only one such linear map. So $\psi\varphi = 1$. In the same way $(\varphi\psi) \circ t = \varphi \circ s = t$, and the property of $Y$ gives $\varphi\psi = 1$. So $\varphi$ is bijective, and it is an isomorphism.
:::

:::recall guess
This was your guess about other numbers for a pair:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A tensor is an element of a space made for one purpose: every bilinear map on $U \times V$ becomes a linear map on $U \otimes V$, in exactly one way.
- Every tensor is a finite sum of products $u \otimes v$, but in general it is not a single product.
- To define a linear map on $U \otimes V$, say what it does with $u \otimes v$, and check that this is linear in $u$ and in $v$.
- How the space was built may be forgotten. Between two spaces with the same universal property there is exactly one isomorphism that respects the places of the pairs.
:::

## Problems

:::write functions proof | Functions of two variables
Let $A$ and $B$ be sets that are not empty, and $K$ a field. Let $K^A$ be the space of all functions from $A$ to $K$.

(a) Show that there is exactly one linear map $\Phi : K^A \otimes K^B \to K^{A \times B}$ with $\Phi(f \otimes g)(a, b) = f(a)\,g(b)$.

(b) Let $A$ and $B$ be finite. Show that $\Phi$ is an isomorphism.

(c) Show that $\Phi$ is always injective.

(d) Let $A = B = \mathbb{N}$, and let $h(a, b) = 1$ if $a = b$, and $0$ otherwise. Is $h$ in the image of $\Phi$? What about $h(a, b) = (a + b)^2$ for $K = \mathbb{Q}$?
+++ hint
For (c): write a tensor as $\sum f_i \otimes g_i$ with $g_i$ that are independent. For (d): if $h(a, b) = \sum_{i=1}^n f_i(a)g_i(b)$, look at the functions $b \mapsto h(a, b)$, one for each $a$.
+++
(a) Send the pair $(f, g)$ to the function with the values $f(a)g(b)$. This is linear in $f$ and linear in $g$, so there is exactly one such $\Phi$.

(b) $K^A$ has the basis of the functions $\delta_a$, which are $1$ at $a$ and $0$ elsewhere. In the same way $K^B$ has the basis $\delta_b$. So the $\delta_a \otimes \delta_b$ are a basis of the tensor product. The map $\Phi$ sends them to the functions that are $1$ at $(a, b)$ and $0$ elsewhere, and these are a basis of $K^{A \times B}$.

(c) Let $z = \sum f_i \otimes g_i$ be a tensor. Write the $g_i$ in a basis of their span and multiply out. So we may take the $g_i$ independent. If $\Phi(z) = 0$, then for each $a$ the function $\sum f_i(a)\,g_i$ is $0$. As the $g_i$ are independent, all $f_i(a)$ are $0$. This holds for each $a$, so all $f_i = 0$, and $z = 0$.

(d) The first is not. If $h(a, b) = \sum_{i=1}^n f_i(a)g_i(b)$, then all functions $b \mapsto h(a, b)$ lie in the span of $g_1, \dots, g_n$, which has dimension at most $n$. But here these functions are the $\delta_a$ for $a = 0, 1, 2, \dots$, and they are independent. The second is in the image: $(a + b)^2 = a^2 \cdot 1 + 2a \cdot b + 1 \cdot b^2$.

So the functions of two variables that are finite sums of products are a copy of $K^A \otimes K^B$. If both sets are infinite, there are others: choose different elements $a_0, a_1, \dots$ of $A$ and $b_0, b_1, \dots$ of $B$, and let $h$ be $1$ at all $(a_i, b_i)$ and $0$ elsewhere. The argument of (d) works for it too.
:::

:::write remainders proof | The same purpose for groups
Let $A$, $B$ and $C$ be commutative groups, written with $+$. Call a map $f : A \times B \to C$ *biadditive* if $f(a + a', b) = f(a, b) + f(a', b)$ and $f(a, b + b') = f(a, b) + f(a, b')$.

(a) Let $f : \mathbb{Z}/2 \times \mathbb{Z}/3 \to C$ be biadditive. Which maps are possible?

(b) Now let $f : \mathbb{Z}/4 \times \mathbb{Z}/6 \to C$ be biadditive. Show that $f$ is known from the one element $c = f(1, 1)$ of $C$. Which $c$ are possible?

(c) For $m, n \ge 1$ find a commutative group $T$ and a biadditive map $s : \mathbb{Z}/m \times \mathbb{Z}/n \to T$ such that each biadditive $f : \mathbb{Z}/m \times \mathbb{Z}/n \to C$, for each $C$, is $\sigma \circ s$ for exactly one homomorphism $\sigma : T \to C$.
+++ hint
$f(a, b)$ is a multiple of $f(1, 1)$. What are $2\,f(1, 1)$ and $3\,f(1, 1)$ in (a)?
+++
(a) Only $f = 0$. We have $2f(1, 1) = f(2, 1) = f(0, 1) = 0$ and $3f(1, 1) = f(1, 3) = f(1, 0) = 0$. So $f(1, 1) = 3f(1, 1) - 2f(1, 1) = 0$, and $f(a, b) = ab\,f(1, 1) = 0$.

(b) We have $f(a, b) = ab\,c$. As in (a), $4c = 0$ and $6c = 0$, so $2c = 0$. Conversely, let $2c = 0$. Then $ab\,c$ depends only on whether $ab$ is even or odd, and so only on $a$ modulo $4$ and $b$ modulo $6$. So $f(a, b) = ab\,c$ is well defined and biadditive. The possible $c$ are those with $2c = 0$.

(c) Let $d$ be the greatest common divisor of $m$ and $n$, let $T = \mathbb{Z}/d$ and $s(a, b) = ab$ modulo $d$. This is well defined, since $d$ divides $m$ and $n$, and it is biadditive. Let $f$ be biadditive and $c = f(1, 1)$. Then $mc = 0$ and $nc = 0$. As $d = xm + yn$ with integers $x$ and $y$, also $dc = 0$. So $\sigma(k) = k\,c$ is a well defined homomorphism on $\mathbb{Z}/d$, and $\sigma(s(a, b)) = ab\,c = f(a, b)$. It is the only one, because $\sigma(1) = \sigma(s(1, 1))$ has to be $f(1, 1)$, and $1$ generates $\mathbb{Z}/d$.

Such a $T$ is called a tensor product of the two groups. So in the world of commutative groups the place for the pairs from $\mathbb{Z}/2$ and $\mathbb{Z}/3$ is the group with one element. Two groups that are not $0$ can have the tensor product $0$. For vector spaces this cannot happen, as the bases show.
:::
