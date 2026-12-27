---
id: dev.fld.symmetry.tensor.one-coordinate-each
title: What does an extension look like from inside itself?
status: draft
commission: the reading "seen-from-itself" of the inquiry "symmetric-extension" in docs/proposals/levels, for issue 1294 (docs/commissions/first-readings/README.md)
checks: dev.fld.symmetry.tensor.one-coordinate-each/checks/
mathematics: dev.fld.symmetry.tensor.one-coordinate-each/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: lin.tensor.universal, capability: apply}
  - {atom: fld.symmetry.torsor, capability: apply}
  - {atom: ring.crt.family-product, capability: state}
---

Choose a square root of $2$, the positive or the negative one, and do not tell me which. I choose one too. Call yours $s$ and mine $t$.

Now let us calculate without telling. We know that $s^2=2$ and $t^2=2$. So

$$(s-t)(s+t)=s^2-t^2=0 .$$

One of the two factors is $0$, but nobody can say which. And look at this number:

$$e=\tfrac12+\tfrac14\,st .$$

:::pause
Calculate $e^2$ from $s^2=t^2=2$ alone. What is $e$ if we have chosen the same root, and what if we have not?
+++
$e^2=\frac14+\frac14st+\frac1{16}s^2t^2=\frac14+\frac14st+\frac4{16}=e$.

If $t=s$, then $st=2$ and $e=1$. If $t=-s$, then $st=-2$ and $e=0$.
:::

So $e$ answers a question: *did we choose the same?* It says $1$ for yes and $0$ for no. And we can go on calculating with it before we know the answer.

:::write guess line
Now each of us chooses in secret one of the three complex cube roots of $2$. Yours is $s$, mine is $t$. Two pairs $(s,t)$ count as the same case if they satisfy the same equations with rational coefficients. How many cases are there? Guess in one line.
:::

## Numbers that have not met

In which ring can one calculate like this without deciding? Not in a field. There a product is $0$ only if one of the factors is $0$, and we wanted to leave open which. We need a ring that contains both choices and knows nothing about how they are related.

We have the space for this. Let $K$ be a field, the *base*, and let $E$ and $L$ be two extensions of $K$. In the [tensor product][^tensor] $E\otimes_KL$ the element $x\otimes y$ stands for "$x$ from the first field times $y$ from the second".

:::aloud
$E\otimes_KL$ | E tensor L, over K
$x\otimes y$ | x tensor y
:::

[^tensor]: A vector space over $K$ with a bilinear map $(x,y)\mapsto x\otimes y$ through which every bilinear map on $E\times L$ passes in exactly one way. If $(x_i)$ and $(y_j)$ are bases of $E$ and $L$ over $K$, then the $x_i\otimes y_j$ are a basis of it. [What is a tensor?](/read/dev.lin.tensors.universal.place-for-pairs)

An element $c$ of $K$ may be moved from one side to the other, since $cx\otimes y=c\,(x\otimes y)=x\otimes cy$. Nothing else may be moved. And because $E$ and $L$ are fields, we can multiply two such products:

$$(x\otimes y)(x'\otimes y')=xx'\otimes yy' .$$

This is [well defined][^multiply], and $E\otimes_KL$ becomes a commutative ring with the identity $1\otimes1$. It contains a copy of $E$, the elements $x\otimes1$, and a copy of $L$, the elements $1\otimes y$.

[^multiply]: For fixed $x',y'$ the right side is linear in $x$ and in $y$. So there is a linear map with $x\otimes y\mapsto xx'\otimes yy'$. It depends linearly on $x'$ and on $y'$, and so one can multiply by any tensor.

:::atom fld.symmetry.false-tensor | Is the tensor product of two fields a field?
Let $E/K$ and $L/K$ be extensions of fields. Then $E\otimes_KL$, with this multiplication, is a field.
:::

This is false. Take $E=L=\mathbb{Q}(\sqrt2)$ and $K=\mathbb{Q}$. Then $s=\sqrt2\otimes1$ is your root, and $t=1\otimes\sqrt2$ is mine. The four elements $1,s,t,st$ are a basis over $\mathbb{Q}$. So $s-t$ and $s+t$ are not $0$, and their product is.

This ring does not decide. To decide is to go from the ring to a field. Let $\Omega$ be a field that contains $K$. A homomorphism of rings from $E\otimes_KL$ to $\Omega$ that fixes $K$ is [nothing else than a pair][^pairs]: an embedding of $E$ into $\Omega$ over $K$ and one of $L$.

[^pairs]: From $\varphi$ one gets $x\mapsto\varphi(x\otimes1)$ and $y\mapsto\varphi(1\otimes y)$. Conversely, from two embeddings $\alpha$ and $\beta$ one gets the homomorphism with $x\otimes y\mapsto\alpha(x)\beta(y)$.

::drills moving

## The same equation, with more coefficients

How does one see what such a ring looks like? Let $L=K(a)$, where $a$ has the minimal polynomial $m$ of degree $n$ over $K$. We now read the ring from the side of $E$: the elements of $E$ are the coefficients, and $a$ is what is new.

:::pause
Show that every element of $E\otimes_KK(a)$ is $c_0\otimes1+c_1\otimes a+\dots+c_{n-1}\otimes a^{n-1}$ for exactly one choice of $c_i$ in $E$. Which polynomials $h$ in $E[X]$ give $0$ if $1\otimes a$ is put in for $X$, and $c\otimes1$ for each coefficient $c$?
+++
Let $(x_j)$ be a basis of $E$ over $K$. The $x_j\otimes a^i$ with $i<n$ are a basis of the ring over $K$. Collect the terms with the same $a^i$. The coefficients of the $x_j$ make up one element $c_i$ of $E$, and each $c_i$ is known from its coefficients.

The polynomial $m$ gives $1\otimes m(a)=0$, and so do its multiples. A polynomial of degree less than $n$ gives $0$ only if all its coefficients are $0$, by the first part. Every $h$ is a multiple of $m$ plus a remainder of such a degree. So exactly the multiples of $m$ give $0$.
:::

So over the new base nothing happens to the generator. It obeys the same equation as before. But the equation has come into a larger world, in which it may have factors. If no two of these have a common factor of positive degree, [the ring falls apart as the equation does][^crt].

[^crt]: If $m=m_1\cdots m_r$ and any two of the factors are coprime, then $E[X]/(m)$ is the product of the rings $E[X]/(m_i)$: a polynomial is known modulo $m$ from its remainders modulo the $m_i$, and all lists of remainders occur. [What do many coprime ideals give?](/read/dev.ring.crt.family.many-ideals)

:::atom fld.symmetry.base-change | What becomes of a field when the base grows
Let $m$ be the minimal polynomial of $a$ over $K$, and let $E$ be an extension of $K$. Then

$$E\otimes_KK(a)\;\cong\;E[X]/(m),$$

where $1\otimes a$ corresponds to the class of $X$. Let $m=m_1^{e_1}\cdots m_r^{e_r}$ with different irreducible polynomials $m_i$ over $E$ with leading coefficient $1$. Then the ring is the product of the rings $E[X]/(m_i^{e_i})$.

- It is a field if and only if $m$ is irreducible over $E$.
- It is a product of fields if and only if all $e_i$ are $1$.
:::

For $E[X]/(m_i)$ is a field, since $m_i$ is irreducible. But if some $e_i$ is greater than $1$, then the class of $m_1\cdots m_r$ is not $0$, and a power of it is. This never happens in a product of fields.

Back to the cube roots of $2$. Put your root $s$ into the base: $E=\mathbb{Q}(s)$. Over $E$ the equation for mine is

$$X^3-2=(X-s)(X^2+sX+s^2),$$

and the second factor has no root in $E$, because $E$ contains [only one cube root][^only] of $2$. And it does not matter which root is yours. If $s'$ is another root of $X^3-2$, there is an isomorphism from $\mathbb{Q}(s)$ to $\mathbb{Q}(s')$ over $\mathbb{Q}$ with $s\mapsto s'$, and it carries the one factorisation to the other. So there are *two* cases, and not three. Either $t=s$, or $t$ is a root of $X^2+sX+s^2$. Which of the two others it is, no equation in $s$ and $t$ with rational coefficients can tell: the quadratic factor is irreducible over $E$, and so a polynomial over $E$ that is $0$ at one of its roots is $0$ at the other too.

[^only]: This is clear for the real root, since $\mathbb{Q}(\sqrt[3]2)$ consists of real numbers. For the two others $\mathbb{Q}(s)$ is another copy of the same field.

With $X^3-3X+1$ it is different. If $s$ is a root, then $s^2-2$ [is another][^cyclic], and the third is $-s-(s^2-2)$. All three lie in $\mathbb{Q}(s)$, and again it does not matter which root $s$ is. So there are [three cases][^arrays].

[^cyclic]: The roots are $2\cos40^\circ$, $2\cos80^\circ$ and $2\cos160^\circ$. To square and subtract $2$ doubles the angle.

[^arrays]: ![arrays]
  Your choice from left to right, mine from bottom to top. Pairs with the same kind of dot cannot be told apart. On the left the roots of $X^2-2$, then of $X^3-2$, and of $X^3-3X+1$, these in the order $r$, $r^2-2$, $(r^2-2)^2-2$.

:::pause
The same can be said with the group. Let $M$ be a splitting field of $X^3-2$ over $\mathbb{Q}$, and let its automorphisms move the pairs $(r,r')$ of roots. Describe the orbits. Then do the same for $X^3-3X+1$ with its own splitting field.
+++
For $X^3-2$ [all six permutations](/read/dev.fld.symmetry.relations.which-permutations) of the roots come from automorphisms. So $(r,r)$ can go to every pair of equal roots, and $(r,r')$ with $r\ne r'$ to every pair of different ones. There are two orbits.

For $X^3-3X+1$ there are three automorphisms, which move the roots around in a circle. Each of the nine pairs has an orbit with three elements. So there are three orbits.
:::

So there are as many orbits as cases, and this is no accident. Your root can go to every other root, so each orbit contains pairs that begin with one fixed $r$. The automorphisms that fix $r$ permute the possible choices for mine. And [their orbits belong to the irreducible factors](/read/dev.fld.symmetry.relations.which-permutations) of the equation over $\mathbb{Q}(r)$.

::live fld-symmetry/pairs

What if roots coincide? Let $K$ have characteristic $2$, and let $b$ lie in an extension of $K$ and not in $K$, but $b^2$ in $K$. Then $X^2-b^2=(X-b)^2$ has only one root. There is nothing to choose, and still we have not met. In $K(b)\otimes_KK(b)$ the element $z=b\otimes1-1\otimes b$ is not $0$, for $1$ and $b$ are a basis of $K(b)$, and so $b\otimes1$ and $1\otimes b$ belong to a basis of the ring. But $z^2=b^2\otimes1-1\otimes b^2=0$. A homomorphism to a field makes your root and mine equal. In the ring they differ by something so small that its square is $0$.

::drills factors

## Over itself

Now let $L/K$ be any finite extension, take $L$ itself as the new base, and let $G$ be the group of automorphisms of $L$ over $K$.

Each $g$ in $G$ is a way in which my choice may be related to yours. Suppose that whenever you have $x$ I have $g(x)$. Then $a\otimes b$ becomes the number $a\,g(b)$ in $L$. If we do not know which $g$ it is, we write down all these numbers.

:::atom fld.symmetry.tensor | One coordinate for each automorphism
Let $L/K$ be a finite extension of fields and $G=\operatorname{Aut}(L/K)$. Consider the map

$$\begin{aligned}\Phi:L\otimes_KL&\to\prod_{g\in G}L,\\a\otimes b&\mapsto\bigl(a\,g(b)\bigr)_{g\in G}.\end{aligned}$$

It is a homomorphism of rings, for $g(bb')=g(b)g(b')$, and it is surjective. It is an isomorphism if and only if $L/K$ is [Galois][^galois].

Here the product is the ring of all families $(c_g)$ of elements of $L$, one for each $g$, with the operations in each coordinate.
:::

:::aloud
$\prod_{g\in G}L$ | the product of copies of L, over all g in G
:::

[^galois]: For a finite extension this means that $L$ has as many automorphisms over $K$ as the degree $[L:K]$. [When are there as many symmetries as the degree?](/read/dev.fld.symmetry.torsor.as-many-as-the-degree)

So a finite Galois extension of degree greater than $1$, seen from inside itself, is no longer a field, but something simpler. It is a list of copies of the new base, and one adds and multiplies [in each place separately][^complex].

[^complex]: The smallest example: $\mathbb{C}\otimes_{\mathbb{R}}\mathbb{C}\cong\mathbb{C}\times\mathbb{C}$ by $a\otimes b\mapsto(ab,a\overline b)$. The element $\frac12(1\otimes1-i\otimes i)$ has the coordinates $(1,0)$.

*With a generator* one can see it from the equation. Let $L=K(a)$.

:::pause
Let $L=K(a)$ be Galois over $K$. How does the minimal polynomial $m$ of $a$ factor over $L$? What are the factors of the ring $L\otimes_KL$, and what is the coordinate of $1\otimes a$ in each?
+++
The images $g(a)$ with $g\in G$ are different, since $g$ is known from $g(a)$. There are $[L:K]$ of them, all are roots of $m$, and this is the degree of $m$. So $m$ is the product of the factors $X-g(a)$.

So the ring is the product of the rings $L[X]/(X-g(a))$, one for each $g$. Each is a copy of $L$, in which $X$ has become $g(a)$. The coordinate of $1\otimes a$ at $g$ is $g(a)$, as the map $\Phi$ says.
:::

*Without a generator* one can count. We look at both sides as vector spaces over $L$, by $c\,(a\otimes b)=ca\otimes b$ on the left. If $b_1,\dots,b_n$ is a basis of $L$ over $K$, then $1\otimes b_1,\dots,1\otimes b_n$ is a basis of the left side over $L$. So the dimension on the left is $[L:K]$, and on the right it is $|G|$, which is [finite][^finite]. It remains to see that $\Phi$ is surjective. This follows from a fact about automorphisms that we [use without proof][^independent]: different automorphisms are linearly independent.

[^finite]: There are never more automorphisms than the degree, $|G|\le[L:K]$. [The three numbers in a row](/read/dev.fld.symmetry.torsor.as-many-as-the-degree)

[^independent]: Let $g_1,\dots,g_k$ be different automorphisms of a field $L$, and $c_1,\dots,c_k$ in $L$ with $c_1g_1(b)+\dots+c_kg_k(b)=0$ for all $b$ in $L$. Then all $c_i$ are $0$. [The statement and its proof](/atom/fld.galois.independence)

:::pause
Let $W$ be the image of $\Phi$. Suppose that it is not everything. Then $W$, a subspace over $L$, satisfies some linear equation: there are $c_g$ in $L$, not all $0$, with $\sum_gc_gw_g=0$ for all families $(w_g)$ in $W$. Why is this impossible? And how does the theorem follow?
+++
The family of $1\otimes b$ is $(g(b))_g$. So $\sum_gc_g\,g(b)=0$ for all $b$ in $L$. Then the automorphisms would be linearly dependent.

So $\Phi$ is surjective, for every finite extension. A surjective linear map between spaces of finite dimension is an isomorphism exactly if the dimensions are equal. Here this says $[L:K]=|G|$, and so that $L/K$ is Galois.
:::

::proofs two-ways

::drills coordinates

:::recall guess
Your guess for the cube roots of $2$ was:
:::

## Pairs of points

There is a picture behind this.

[^torsor]: A set that is not empty, on which a group acts so that any two points differ by exactly one element of the group. [Points without an origin](/read/dev.grp.actions.torsor.points-without-origin)

Let $L/K$ be Galois, and let $S$ be the set of embeddings of $L$ over $K$ into a field $\Omega$, and suppose that there is at least one. A pair $(x,y)$ of points of $S$ is your choice and mine. As $L/K$ is normal, all embeddings have the same image. So there is exactly one $g$ in $G$ with $y=x\circ g$: the set $S$ is a [torsor][^torsor] under $G$. *A pair of points is the same as one point and one element of the group:*

$$\begin{aligned}S\times G&\to S\times S,\\(x,g)&\mapsto(x,x\circ g)\end{aligned}$$

is a bijection. In the square array of all pairs each $g$ has [its own places][^diagonals], one in each row and one in each column.

::live fld-symmetry/pairs show=group

[^diagonals]: ![diagonals]
  The pairs of points for a group with three elements. Dots of the same kind belong to the same $g$. They lie on diagonals: a dashed one that leaves the square at the top comes in again at the bottom. The main diagonal belongs to the identity.

And $\Phi$ is the counterpart for rings. A pair $(x,y)$ gives the homomorphism $L\otimes_KL\to\Omega$ with $a\otimes b\mapsto x(a)\,y(b)$. If $y=x\circ g$, this is

$$x(a)\,x(g(b))=x\bigl(a\,g(b)\bigr) .$$

So one takes the coordinate at $g$, and then applies $x$. The pair $(x,x\circ g)$ looks only at one coordinate. A family $(c_g)$ is a function on $G$ with values in $L$. The element $e$ of the beginning is the function that is $1$ at the identity and $0$ at the other element of $G$. On the pairs of points it is $1$ on the main diagonal and $0$ elsewhere.

| Points | Rings |
|---|---|
| the set $S$ of embeddings | the field $L$ |
| pairs $(x,y)$ | the ring $L\otimes_KL$ |
| pairs $(x,g)$ | families $(c_g)$ in $L$ |
| $(x,g)\mapsto(x,x\circ g)$ | $a\otimes b\mapsto(a\,g(b))_g$ |
| a bijection | an isomorphism |

A map of points lets one carry functions back. So the map of points *ends* at the pairs $(x,y)$, and the map of rings *begins* at $L\otimes_KL$.

The points alone do not tell everything. In the example with $b^2$ in $K$ and characteristic $2$ there is one automorphism, and one embedding at most. So any two points differ by exactly one element of the group, and still $\Phi$ sends $z$ to $0$. The ring remembers what the points have lost.

:::note
*Do not decide too early.* If something can be chosen in several ways, calculate with all choices at once. The ring in which this happens may fall apart, and its parts show which cases really differ.
:::

:::write whole-proof proof | One coordinate for each automorphism, without looking back
Let $L/K$ be a finite extension of fields and $G$ the group of its automorphisms over $K$. Show that there is a linear map $\Phi$ over $K$ from $L\otimes_KL$ to the space of all families $(c_g)_{g\in G}$ in $L$ with $\Phi(a\otimes b)=(a\,g(b))_g$. Show that it is bijective if and only if $|G|=[L:K]$. You may use that $G$ is finite and that different automorphisms of $L$ are linearly independent over $L$.
+++ hint
Look at both sides as vector spaces over $L$. If a subspace is not everything, it lies in the kernel of a linear form that is not $0$.
+++
For each $g$ the expression $a\,g(b)$ is linear over $K$ in $a$ and in $b$, because $g$ fixes the elements of $K$. So by the property of the tensor product there is exactly one linear map $\Phi$ with the given values.

On $L\otimes_KL$ let $c$ in $L$ act by $c\,(a\otimes b)=ca\otimes b$. Then $\Phi$ is linear over $L$. If $b_1,\dots,b_n$ is a basis of $L$ over $K$, then every element of $L\otimes_KL$ is $\sum c_i\otimes b_i$ for exactly one list of $c_i$ in $L$. So the dimension over $L$ is $n=[L:K]$. The families have the dimension $|G|$ over $L$.

Let $W$ be the image of $\Phi$. If $W$ were not the whole space, there would be $c_g$ in $L$, not all $0$, with $\sum_gc_gw_g=0$ for all $w$ in $W$. For $w=\Phi(1\otimes b)$ this says $\sum_gc_g\,g(b)=0$ for all $b$ in $L$, against the independence of the automorphisms. So $\Phi$ is surjective. Therefore it is bijective if and only if the two dimensions are equal, that is, if $[L:K]=|G|$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In $E\otimes_KL$ two extensions of $K$ are multiplied that know nothing of each other. Only elements of $K$ may change sides.
- Over a larger base the equation of a generator stays the same. If it gets coprime factors, the ring falls apart as they do.
- A finite Galois extension, seen from inside itself, is one copy of $L$ for each automorphism. No other finite extension becomes a product of copies of $L$ by this map.
- For a finite Galois extension two points differ by exactly one element of the group, and $L\otimes_KL$ is a product over the group. This is one fact, once for points and once for rings.
:::

## Problems

:::write same-root proof | Did we choose the same root?
Each of us chooses a root of $f=X^3-3X+1$. Yours is $s$, mine is $t$. We calculate in $R=L\otimes_{\mathbb{Q}}L$ with $L=\mathbb{Q}(2\cos40^\circ)$, where $s=2\cos40^\circ\otimes1$ and $t=1\otimes2\cos40^\circ$.

(a) Find a polynomial $q$ in two variables with rational coefficients such that $e=q(s,t)$ has the coordinate $1$ at the identity and $0$ at the two other automorphisms.

(b) Now let $s$ be a complex cube root of $2$, and $\omega=e^{2\pi i/3}$. Show that there is no polynomial $q$ in two variables with rational coefficients such that $q(s,\omega s)=1$ and $q(s,\omega^2s)=0$.
+++ hint
In (a), you need a polynomial in $t$, with coefficients that may contain $s$, that is $0$ at the two other roots and $1$ at $s$. Divide $f$ by $X-s$. To divide by a number that contains $s$, solve a small system of linear equations.
+++
(a) We have $f=(X-s)(X^2+sX+s^2-3)$. The second factor $h$ is $0$ at the two other roots. At $s$ it has the value $3s^2-3$. This is not $0$, for the roots are different, and it lies in the field $\mathbb{Q}(s)$, so one can divide by it. We look for $u,v,w$ with $(s^2-1)(us^2+vs+w)=1$. With $s^3=3s-1$ and $s^4=3s^2-s$ the left side is

$$(2u+w)s^2+(2v-u)s-v-w .$$

So $w=-2u$, $u=2v$ and $-v-w=1$. This gives $v=\frac13$, $u=\frac23$, $w=-\frac43$, and $\frac1{3s^2-3}=\frac19(2s^2+s-4)$. So

$$e=\tfrac19(2s^2+s-4)(t^2+st+s^2-3) .$$

This is the formula of [interpolation](/read/dev.ring.interpolation.crt.three-theorems), with your root as the place where the value is to be $1$.

(b) All six permutations of the three roots come from automorphisms of the splitting field of $X^3-2$ over $\mathbb{Q}$. So there is one that fixes $s$ and exchanges $\omega s$ and $\omega^2s$. It fixes the coefficients of $q$, so it sends $q(s,\omega s)$ to $q(s,\omega^2s)$. If the first is $1$, then so is the second.
:::

:::write eigenvectors proof | A matrix that gets its eigenvectors later
Let $c=\sqrt[3]2$ be the real root. Multiplication by $c$ is a linear map from $\mathbb{Q}(c)$ to itself.

(a) Write down its matrix $A$ in the basis $1,c,c^2$. Show that $A$ has no eigenvector with rational entries.

(b) Find all eigenvectors of $A$ with real and with complex entries.

(c) Let $E$ be a field that contains $\mathbb{Q}$. What has the matrix $A$ to do with the ring $E\otimes_{\mathbb{Q}}\mathbb{Q}(c)$? Explain (b) from the way in which this ring falls apart.
+++ hint
For (a) and (b), what is $A^3$? In (c), multiply by $1\otimes c$.
+++
(a) Multiplication by $c$ sends $1$ to $c$, $c$ to $c^2$ and $c^2$ to $2$. So

$$A=\begin{pmatrix}0&0&2\\1&0&0\\0&1&0\end{pmatrix}.$$

If $Av=rv$ with $v\ne0$, then $r^3v=A^3v=2v$, so $r^3=2$. If $v$ has rational entries, then so has $rv$, and $r$ is rational. But no rational number has the cube $2$.

(b) The equation $Av=rv$ for $v=(x,y,z)$ says $2z=rx$, $x=ry$ and $y=rz$. So $v$ is a multiple of $(r^2,r,1)$, and this vector satisfies all three equations if $r^3=2$. With real entries there is one line of eigenvectors, for $r=c$. With complex entries there are three, for $r=c,\omega c,\omega^2c$ with $\omega=e^{2\pi i/3}$.

(c) The ring has the basis $1\otimes1,1\otimes c,1\otimes c^2$ over $E$, and multiplication by $1\otimes c$ has the same matrix $A$, now with entries in $E$. The ring is isomorphic to $E[X]/(X^3-2)$, and $1\otimes c$ corresponds to $X$.

Over $\mathbb{C}$ it is a product of three copies of $\mathbb{C}$, in which $1\otimes c$ has the coordinates $(c,\omega c,\omega^2c)$. So multiplication by it has a diagonal matrix, and the three axes are the lines of eigenvectors. Over $\mathbb{R}$ the ring is $\mathbb{R}\times\mathbb{R}[X]/(X^2+cX+c^2)$, and the second factor is a field, a copy of $\mathbb{C}$. There $X$ is not a real number, and so only the first axis is left. Over $\mathbb{Q}$ the ring is the field $\mathbb{Q}(c)$ itself. An eigenvector $v$ with the eigenvalue $r$ would satisfy $(c-r)v=0$ in it, and so $v=0$ or $c=r$. But $r$ is rational and $c$ is not.
:::
