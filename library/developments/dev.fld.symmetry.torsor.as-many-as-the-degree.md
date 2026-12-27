---
id: dev.fld.symmetry.torsor.as-many-as-the-degree
title: When are there as many symmetries as the degree?
status: draft
commission: the reading "when-many-enough" of the inquiry "symmetric-extension" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.symmetry.torsor.as-many-as-the-degree/checks/
mathematics: dev.fld.symmetry.torsor.as-many-as-the-degree/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: fld.embeddings.normal, capability: apply}
  - {atom: fld.embeddings.separable, capability: apply}
  - {atom: fld.embeddings.count, capability: apply}
  - {atom: grp.actions.torsor, capability: recognise}
---

Take a calculator and the number $a=1.53208889$. Square it and subtract $2$. Do the same with the result, and once more.

$$\begin{aligned}1.53208889&\mapsto0.347296\dots\\&\mapsto-1.879385\dots\\&\mapsto1.532088\dots\end{aligned}$$

After three steps you are back. Another number will hardly do that. If you begin with $\sqrt[3]2=1.259\dots$, you are at $1.348\dots$ after three steps.

The number is $a=2\cos40^\circ$, up to rounding. By a formula for the cosine, $(2\cos\varphi)^2-2=2\cos2\varphi$. So each step [doubles the angle][^doubling]: from $40^\circ$ to $80^\circ$, $160^\circ$ and $320^\circ$. And $320^\circ$ has the same cosine as $40^\circ$.

[^doubling]: ![doubling]
  The angles $40^\circ$, $80^\circ$, $160^\circ$ and $320^\circ$. The dots on the axis are their cosines. The open point at $320^\circ$ has the same cosine as the one at $40^\circ$. Doubled, the cosines are the three numbers.

The three numbers are the roots of $X^3-3X+1$, which is irreducible over $\mathbb{Q}$. So there is an automorphism of $\mathbb{Q}(a)$ that sends $a$ to $a^2-2$. This field of real numbers has a hidden movement in it, which returns after three steps.

::live fld-symmetry/doubling

The field $\mathbb{Q}(\sqrt[3]2)$ has degree $3$ too. But its only automorphism is the identity.

:::write guess line
Both fields have degree $3$. What does the first one have that the second one lacks? Guess in one line.
:::

::drills symmetries

## Embeddings, symmetries, places

Let $L/K$ be a finite extension and $G=\operatorname{Aut}(L/K)$ the group of its automorphisms over $K$. We also call them the *symmetries* of $L$ over $K$. We can compare $G$ with something that we have counted already, the [embeddings][^embeddings] of $L$ over $K$ into a larger field.

[^embeddings]: Let $\Omega$ be a field that contains $K$ and is so large that the minimal polynomials over $K$ of the elements of $L$ split over it. Then there is at least one embedding of $L$ into $\Omega$ over $K$, and there are at most $[L:K]$. [In how many ways does a field embed?](/read/dev.fld.embeddings.count.consistent-choices)

Let $S$ be the set of the embeddings $x:L\to\Omega$ over $K$, with $\Omega$ large enough. If $g$ is an automorphism and $x$ an embedding, one can first move $L$ in itself and then embed it. This gives a new embedding. We write $g\cdot x=x\circ g^{-1}$, and so $G$ [acts][^inverse] on $S$.

:::aloud
$g\cdot x$ | g acting on x
$x\circ g^{-1}$ | x after g inverse
:::

[^inverse]: With $x\circ g$ instead, $gh$ would act as first $g$, then $h$, in the wrong order. The inverse repairs this.

:::pause
Can an automorphism $g$ other than the identity leave an embedding $x$ where it is? When can two embeddings $x$ and $y$ be carried into each other?
+++
If $x\circ g^{-1}=x$, then $x(g^{-1}(a))=x(a)$ for all $a$ in $L$. As $x$ is injective, $g^{-1}(a)=a$. So only the identity leaves an embedding where it is.

If $y=x\circ g^{-1}$, then $x$ and $y$ have the same image. Conversely, let $x(L)=y(L)$. Then $g=y^{-1}\circ x$ is an automorphism of $L$ over $K$, and $x\circ g^{-1}=y$. So two embeddings can be carried into each other exactly if they have the same image.
:::

The image of an embedding is a *place* of $L$ in $\Omega$. So [each place][^rows] has exactly as many embeddings as $G$ has elements, and

$$\text{embeddings}=\text{symmetries}\times\text{places} .$$

[^rows]: ![rows]
  The embeddings into $\mathbb{C}$ as dots, for three fields. Each band is one place. In the first row there are $4\cdot1$, in the second $2\cdot2$, in the third $1\cdot3$.

Here is what the field of $\sqrt[3]2$ lacks. It has three embeddings, but they are spread over three places, and at each place there is only one: the field contains only one of the three roots of $X^3-2$. In $\mathbb{Q}(a)$ the three embeddings share one place.

::drills places

::live fld-embeddings/places show=symmetries

## Three numbers in a row

We now have

$$|G|\;\le\;|S|\;\le\;[L:K] .$$

:::aloud
$|G|$ | the number of elements of G
:::

There are two reasons why a field may have too few symmetries, one for each sign $\le$. And we know both of them.

:::atom fld.symmetry.torsor | Where symmetries are lost
Let $L/K$ be a finite extension, $G$ its group of automorphisms over $K$, and $S$ the set of its embeddings over $K$ into a large enough field.

(a) $|G|=|S|$ if and only if $L/K$ is [normal][^normal].

(b) $|S|=[L:K]$ if and only if $L/K$ is [separable][^separable].
:::

[^normal]: An irreducible polynomial over $K$ with one root in $L$ splits over $L$. This is so exactly if $L$ has only one place. [Why does one root bring all the others?](/read/dev.fld.embeddings.normal.all-or-none)

[^separable]: No minimal polynomial over $K$ of an element of $L$ has a multiple root in any extension. [When can two roots coincide?](/read/dev.fld.embeddings.perfect.roots-coincide)

Look at the minimal polynomials over $K$ of the elements of $L$. We have $|G|=[L:K]$ exactly if none of their roots is *missing* in $L$ and no two *coincide*. In this case $S$ is a non-empty set on which $G$ acts so that any two elements differ by exactly one element of $G$. Such a set is called a [torsor](/read/dev.grp.actions.torsor.points-without-origin). If one embedding is chosen, all others get a name in $G$. But no embedding is the first by nature.

:::pause
Let $L$ be a finite field with $p^n$ elements, $p$ a prime, and $K$ the field $\{0,1,\dots,p-1\}$ in it. If a basis of $L$ over $K$ has $d$ elements, then $L$ has $p^d$. So $[L:K]=n$. Find $n$ automorphisms. You need only one idea: $\varphi(x)=x^p$.
+++
In characteristic $p$ the map $\varphi$ respects sums as well as products, and it is injective, so it is bijective on the finite set $L$. It fixes the element $1$, and so all sums of ones, which are the elements of $K$.

Its powers are $\varphi^k(x)=x^{p^k}$. If $\varphi^k$ is the identity with $k\ge1$, then all $p^n$ elements of $L$ are roots of $X^{p^k}-X$. So $p^n\le p^k$ and $n\le k$.

Hence $\operatorname{id},\varphi,\varphi^2,\dots,\varphi^{n-1}$ are different: if $\varphi^i=\varphi^j$ with $i<j$, then $\varphi^{j-i}$ would be the identity. These are $n$ automorphisms, and there cannot be more.
:::

So an extension of this kind always has the full number of symmetries, and one of them gives all the others.

## Seen from the other side

There is another way to say that a field has enough symmetries. It does not count anything.

An automorphism in $G$ fixes the elements of $K$. Does something else stay fixed by all of $G$? In $\mathbb{Q}(\sqrt[5]2)$ everything does, because there is only the identity. In $\mathbb{Q}(r)$ with $r=\sqrt[6]2$ the only automorphisms are $r\mapsto r$ and $r\mapsto-r$. So $r^2$ stays, and $r^2=\sqrt[3]2$ is not in $\mathbb{Q}$.

:::atom fld.galois.group | Galois extension
A finite extension $L/K$ is called *Galois* if the elements of $K$ are the only elements of $L$ that all $g\in\operatorname{Aut}(L/K)$ fix. The group $\operatorname{Aut}(L/K)$ is then its *Galois group*.
:::

This says that the symmetries know the small field: what they cannot move is in $K$. It is not clear that this has to do with a number. But it has.

:::atom fld.symmetry.torsor | Three ways to say Galois
For a finite extension $L/K$ the following are equivalent.

(a) $L/K$ is normal and separable.

(b) $|\operatorname{Aut}(L/K)|=[L:K]$.

(c) $L/K$ is Galois.
:::

That (a) and (b) say the same we have just seen.

*From (b) to (c).* Let $F$ be the field of all elements that $G$ fixes. So $K\subseteq F\subseteq L$. All of $G$ consists of automorphisms over $F$, and the bound holds for $L/F$ too. So $[L:K]=|G|\le[L:F]$. Since $[L:K]=[L:F]\,[F:K]$, we get $[F:K]=1$ and $F=K$.

*From (c) to (a).* Now we know only that nothing outside $K$ is fixed. How can one get a polynomial from this?

:::pause
Let $a$ be in $L$, and let $b_1,\dots,b_s$ be the *different* elements among the $g(a)$ with $g\in G$. Consider $h=(X-b_1)\cdots(X-b_s)$. Where do its coefficients lie? What follows for the minimal polynomial of $a$?
+++
An element $g$ of $G$ sends each $b_i$ to some $b_j$, and different ones to different ones. So it only permutes the factors of $h$. Therefore it fixes the coefficients of $h$. By (c) they lie in $K$.

One of the $b_i$ is $a$ itself. So $h$ is a polynomial over $K$ with the root $a$, and the minimal polynomial of $a$ over $K$ divides it. As $h$ is a product of *different* factors $X-b_i$ with $b_i$ *in $L$*, the same is true for the minimal polynomial. So no root is missing in $L$, and no two coincide. This holds for every $a$ in $L$.
:::

So one polynomial shows both at once, normal and separable.

:::note
*To get something invariant, take everything that the group makes of one element.* One element may be moved by the group. The set of all its images is not. So whatever is computed from the elements of this set by adding and multiplying, in a way in which the order plays no part, is fixed: the sum, the product, or the coefficients of this polynomial.
:::

There is a fourth way: $L$ is a splitting field over $K$ of a polynomial without multiple roots. It is often the quickest to use. [The proof that it says the same](/atom/fld.galois.equivalent)

::drills galois

:::recall guess
Two things can go wrong for a field with too few symmetries. Which one had you in mind?
:::

## What is lost on the way

Let $K\subseteq M\subseteq L$. If $L/K$ is Galois, is $L/M$? Yes: a minimal polynomial over $M$ divides the one over $K$. So it splits over $L$ without multiple roots if the other does.

But $M/K$ need not be Galois: take $\mathbb{Q}\subseteq\mathbb{Q}(\sqrt[4]2)\subseteq\mathbb{Q}(\sqrt[4]2,i)$. And two steps that are Galois need not make one: $\mathbb{Q}(\sqrt2)/\mathbb{Q}$ and $\mathbb{Q}(\sqrt[4]2)/\mathbb{Q}(\sqrt2)$ are Galois, both of degree $2$. But $\mathbb{Q}(\sqrt[4]2)/\mathbb{Q}$ has only two automorphisms and degree $4$.

:::pause
Which of the two properties, normal and separable, is lost here? Which one never gets lost in this way?
+++
In characteristic $0$ everything is separable, so $\mathbb{Q}(\sqrt[4]2)/\mathbb{Q}$ is separable and not normal. To be separable is never lost: if both steps are separable, [so is the whole](/read/dev.fld.embeddings.perfect.roots-coincide).
:::

::drills orbit

:::write whole-proof proof | From fixed elements to roots, without looking back
Let $L/K$ be a finite extension. Suppose that the elements of $K$ are the only elements of $L$ that are fixed by all automorphisms of $L$ over $K$. Let $f$ be an irreducible polynomial over $K$ that has a root $a$ in $L$. Prove that $f$ is, up to a constant, a product of different factors $X-b$ with $b$ in $L$.
+++ hint
Which polynomial over $K$ has $a$ as a root and can be written down at once as a product?
+++
There are at most $[L:K]$ automorphisms of $L$ over $K$. Let $b_1,\dots,b_s$ be the different elements among the images of $a$ under them. The identity is one of the automorphisms, so $a$ is among the $b_i$.

Let $h=(X-b_1)\cdots(X-b_s)$, and let $g$ be an automorphism of $L$ over $K$. For $b_i=g'(a)$ we have $g(b_i)=(gg')(a)$, which is again one of $b_1,\dots,b_s$. As $g$ is injective, it permutes them. So $g$ fixes each coefficient of $h$. By assumption all coefficients lie in $K$.

Now $f$ and $h$ are polynomials over $K$ with the common root $a$. As $f$ is irreducible, it is the minimal polynomial of $a$ over $K$, up to a constant, and so it divides $h$. The divisors of $h$ over $L$ are, up to constants, the products of some of the different factors $X-b_i$. So $f$ is such a product.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Each place of a finite extension belongs to the same number of embeddings, and this is the number of symmetries.
- If a number is smaller than it could be, find each step at which something may be lost.
- A finite extension has as many symmetries as its degree exactly if no root is missing and no two coincide.
- It is Galois if everything that all symmetries fix lies in the small field. This definition counts nothing, and yet it says the same.
- To make something invariant, use all images at once.
:::

## Problems

:::write angles proof | Seven corners and seventeen
Here $b=2\cos\frac{360^\circ}7$ and $c=2\cos\frac{360^\circ}{17}$. You may use that $b$ is a root of $X^3+X^2-2X-1$, and that the minimal polynomial of $c$ over $\mathbb{Q}$ has degree $8$ and the roots $c_k=2\cos\frac{k\cdot360^\circ}{17}$ with $k=1,\dots,8$.

(a) Show that $\mathbb{Q}(b)/\mathbb{Q}$ is Galois of degree $3$, and that the step $x\mapsto x^2-2$ gives an automorphism that generates its Galois group.

(b) Show that $\mathbb{Q}(c)/\mathbb{Q}$ is Galois of degree $8$. How many automorphisms does one get by repeating the one with $c\mapsto c^2-2$?

(c) Find a polynomial $q$ such that the automorphism with $c\mapsto q(c)$ gives all eight when it is repeated. Try the formula for $2\cos3\varphi$.
+++ hint
An angle and its negative have the same cosine. So for the multiples $k$ of $\frac{360^\circ}7$ the numbers $k$, $-k$ and $k+7$ count as the same. For seventeen it is $k$, $-k$ and $k+17$.
+++
(a) The polynomial has no rational root, as $1$ and $-1$ are none. So it is irreducible, and the degree is $3$. The three numbers $2\cos\frac{k\cdot360^\circ}7$ with $k=1,2,3$ are different, since the cosine falls from $0^\circ$ to $180^\circ$. Doubling the angle leads from $k=1$ to $2$, then to $4$, which counts as $-4+7=3$, then to $6$, which counts as $1$.

We must see that $b^2-2$ is a root of the polynomial too. We have $b^3=-b^2+2b+1$, so $b^4=-b^3+2b^2+b=3b^2-b-1$. With $d=b^2-2$ we get $d^2=b^4-4b^2+4=-b^2-b+3$ and $d^3=d\cdot d^2=-b^4-b^3+5b^2+2b-6=3b^2+b-6$. Then $d^3+d^2-2d-1=(3-1-2)b^2+(1-1)b+(-6+3+4-1)=0$.

So there is an automorphism with $b\mapsto b^2-2$. It moves the three numbers around in a circle. It and its powers are three automorphisms, as many as the degree.

(b) From $2\cos k\varphi\cdot2\cos\varphi=2\cos(k+1)\varphi+2\cos(k-1)\varphi$ one sees step by step that each $c_k$ is a polynomial in $c$ with integer coefficients. So $\mathbb{Q}(c)$ contains all eight roots, which are different. It is normal, and separable because the characteristic is $0$. There are eight automorphisms, one for each $k$.

Let $\sigma$ be the one with $\sigma(c)=c^2-2=c_2$. The formulas that lead from $c$ to $c_k$ lead in the same way from $c_2$ to $c_{2k}$. So $\sigma(c_k)=c_{2k}$. Doubling leads from $k=1$ to $2$, $4$, $8$ and $16$, which counts as $1$. So one gets only four.

(c) $2\cos3\varphi=(2\cos\varphi)^3-3(2\cos\varphi)$, so take $q=X^3-3X$. As in (b), this automorphism sends $c_k$ to $c_{3k}$. From $k=1$ one comes to $3$, then to $9$, which counts as $8$, and then to $7,4,5,2,6$ and back to $1$. All eight numbers are met. So this automorphism and its powers are all eight.
:::


:::write prime-roots proof | Square roots of different primes
Let $p_1,\dots,p_r$ be different prime numbers and $L=\mathbb{Q}(\sqrt{p_1},\dots,\sqrt{p_r})$, with the positive roots. Let $G$ be the group of automorphisms of $L$ over $\mathbb{Q}$. You may use that a product of different primes is not the square of a rational number.

(a) Show that $L/\mathbb{Q}$ is Galois. Let $I$ be a non-empty set of indices and $d_I$ the product of the $p_i$ with $i\in I$. Show that some $g$ in $G$ sends $\sqrt{d_I}$ to $-\sqrt{d_I}$.

(b) Show that $[L:\mathbb{Q}]=2^r$. So the signs of the square roots can be changed independently.

(c) Show that the single number $\sqrt{p_1}+\dots+\sqrt{p_r}$ generates $L$.
+++ hint
In (b), each element of $G$ is its own inverse. So $G$ is a vector space over the field with two elements. How many homomorphisms from $G$ to $\{1,-1\}$ are there at most? And how many do you know?
+++
(a) $L$ is a splitting field over $\mathbb{Q}$ of $(X^2-p_1)\cdots(X^2-p_r)$, which has no multiple root. So it is Galois. The number $\sqrt{d_I}$ is the product of the $\sqrt{p_i}$ with $i\in I$, so it lies in $L$. It is not rational. So some $g$ moves it. As its square is fixed, $g$ sends it to $-\sqrt{d_I}$.

(b) An element $g$ of $G$ is known by the signs in $g(\sqrt{p_i})=\pm\sqrt{p_i}$. So $G$ has at most $2^r$ elements, and each is its own inverse. Hence $G$ is commutative and a vector space over the field with two elements. If $k$ is its dimension, then $|G|=2^k$. A homomorphism from $G$ to $\{1,-1\}$ is known by its values on a basis, so there are at most $2^k$ of them.

Each set $I$ gives such a homomorphism $\chi_I$: let $\chi_I(g)$ be the sign with $g(\sqrt{d_I})=\chi_I(g)\sqrt{d_I}$, and $\chi_I=1$ for the empty set. It respects composition: $h$ gives a sign, $g$ gives another, and $g$ leaves the first sign where it is. And it is the product of the $\chi_{\{i\}}$ with $i\in I$. Suppose that $\chi_I=\chi_J$. In the product $\chi_I\chi_J=1$ the indices that lie in both sets cancel. So $\chi_M=1$, where $M$ consists of the indices that lie in exactly one of the two. By (a) $M$ is empty, and so $I=J$.

So there are at least $2^r$ different homomorphisms, and $2^r\le2^k$. With $|G|\le2^r$ we get $[L:\mathbb{Q}]=|G|=2^r$. So each choice of signs occurs, for exactly one $g$.

(c) Let $g$ fix the sum $s$. Then $s-g(s)=0$ is twice the sum of those $\sqrt{p_i}$ whose sign $g$ changes. They are positive, so there are none, and $g$ is the identity. Over $\mathbb{Q}(s)$ the extension $L$ is Galois too, and its only automorphism is the identity. So $[L:\mathbb{Q}(s)]=1$.
:::
