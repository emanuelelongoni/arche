---
id: dev.fld.layers.rings-of-maps.two-lists
title: Which spaces of derivations come from a field in between, and why does the answer resemble that of Galois?
status: draft
commission: the reading "one-theorem-behind-both" of the inquiry "separable" in docs/proposals/levels
mathematics: dev.fld.layers.rings-of-maps.two-lists/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.inseparable.derivations, capability: apply}
  - {atom: fld.galois.independence, capability: apply}
  - {atom: fld.galois.correspondence, capability: recall}
---

We calculate modulo $2$ with two variables $x$ and $y$. Let $L$ be the field of the rational functions in $x$ and $y$, and $K$ the field of those in $x^2$ and $y^2$. The square of every element of $L$ lies in $K$. So the only symmetry of $L$ over $K$ is the identity: an automorphism that fixes $a^2$ fixes $a$. But there are [derivations][^derivations], and one knows a derivation if one knows where it sends $x$ and $y$.

[^derivations]: Maps that are linear over $K$ and satisfy the product rule. The elements of $L$ move by an infinitely small amount. [What can move when there is only one embedding?](/read/dev.fld.layers.no-derivations.a-step-without-length)

Let $E$ send $x$ to $1$ and $y$ to $x^2$. Then it sends $y+x^3$ to $x^2+3x^2=0$. All elements that $E$ sends to $0$ form a field, and it has the degree $2$ over $K$. It lies between $K$ and $L$.

Let $D$ send $x$ to $1$ and $y$ to $x$. This looks just as harmless. But $D$ sends *nothing* to $0$ except the elements of $K$. It has found no field in between.

:::write guess line
What is the difference between $E$ and $D$? Before you search for a reason, apply $D$ twice, to $x$ and to $y$. What do you see?
:::

## Not every line

For a finite Galois extension [every subgroup][^galois] belongs to a field in between. What are the candidates here? The derivations of $L$ over $K$ form a vector space over $L$ of the dimension $2$, with the basis $\partial_x,\partial_y$. For a field $M$ in between take all derivations of $L$ over $M$. They form a subspace over $L$. For a subspace $\mathfrak g$ take all elements that every $D\in\mathfrak g$ sends to $0$. They form a field.

[^galois]: [Do the subgroups find every field in between?](/read/dev.fld.galois.correspondence.two-missing-fields)

:::pause no
"So the subspaces over $L$ correspond to the fields in between." Look at the line $LD$ from the opening, with $D=\partial_x+x\,\partial_y$. Calculate $D(D(x))$ and $D(D(y))$. Which derivation is $D^2$? Is the sentence right?
+++
$D^2(x)=D(1)=0$ and $D^2(y)=D(x)=1$. And $D^2$ is a derivation again: $D^2(ab)=D^2(a)b+2D(a)D(b)+aD^2(b)$, and $2=0$. So $D^2=\partial_y$. What $D$ sends to $0$, also $D^2$ sends to $0$. So $\partial_y$ does, and then also $\partial_x=D-x\,\partial_y$. So $D$ alone has as few elements as *all* derivations together. The line $LD$ and the whole plane have the same field $K$.
:::

So a line can only come from a field if with $D$ it also contains $D^2$. For $E=\partial_x+x^2\partial_y$ we have $E^2(x)=0$ and $E^2(y)=E(x^2)=0$, so $E^2=0$, and the condition is satisfied.

In characteristic $p$ it is the $p$-fold composition $D^p$ that is a derivation again, by [the formula for $D^p(ab)$][^leibniz]. And for two derivations $D$ and $E$ also the *commutator* $DE-ED$ is one.

[^leibniz]: $D^p(ab)=\sum_k\binom pkD^k(a)D^{p-k}(b)$, and the binomial coefficients for $0<k<p$ are divisible by $p$.

:::pause
Show that $DE-ED$ always satisfies the product rule. Then take $D$ and $E$ from the opening, and show that $DE$ need not satisfy it: calculate $DE(xy)$.
+++
$DE(ab)=DE(a)b+E(a)D(b)+D(a)E(b)+aDE(b)$. The two terms in the middle do not change if one exchanges $D$ and $E$. So they vanish in the difference. For the $D$ and $E$ from the opening $E(xy)=y+x^3$, so $DE(xy)=x+3x^2=x+x^2$. But $DE(x)=D(1)=0$ and $DE(y)=D(x^2)=0$, so the product rule would give $0$.
:::

::live fld-layers/line

::drills lines

## Rings of maps

What a field in between leaves alone is closed under more than we thought. Let us take the derivations in $\mathfrak g$ and also all multiplications $\ell_a\colon y\mapsto ay$ by elements $a\in L$. From these we collect *everything* that one can make by sums and compositions. The multiplications alone belong to it too, so for $\mathfrak g=0$ they are all that we get. All these are additive maps from $L$ to $L$. They form a ring $A$.

The same can be done with a group $G$ of automorphisms: take all sums $\sum c_\sigma\sigma$ with $c_\sigma\in L$. This is a ring as well, because $(c\,\sigma)\circ(d\,\tau)=c\,\sigma(d)\,\sigma\tau$.

In both cases the elements $m$ that belong to the field are exactly those that *pass through* every map in $A$:

$$T(my)=m\,T(y)\qquad\text{for all }T\in A\text{ and }y\in L .$$

:::pause
Check this for an automorphism $\sigma$ and for a derivation $D$. When is $\sigma(my)=m\sigma(y)$ for all $y$? When is $D(my)=mD(y)$ for all $y$?
+++
$\sigma(my)=\sigma(m)\sigma(y)$, so exactly if $\sigma(m)=m$. And $D(my)=D(m)y+mD(y)$, so exactly if $D(m)=0$. "Fixed" and "sent to $0$" are the same property in this language.
:::

So [two different things][^columns] have become one. Now one theorem suffices.

[^columns]: ![columns]
  Automorphisms on the left, derivations on the right. Together with the multiplications each family generates a ring of maps, and each ring belongs to a field.

:::atom fld.layers.rings-of-maps | Subfields are rings of maps
Let $L$ be a field, and let $A$ be a ring of additive maps $L\to L$ that contains all multiplications $\ell_a$ and has the finite dimension $r$ over $L$. Then
$$M=\{m\in L:T(my)=m\,T(y)\text{ for all }T\in A,\ y\in L\}$$
is a subfield of $L$ with $[L:M]=r$, and $A$ consists of all maps that are linear over $M$. So the subfields $M$ with $[L:M]$ finite correspond to the rings of this kind.
:::

[No symmetry, no characteristic, no roots.][^nothing] A dimension upstairs is a degree downstairs.

[^nothing]: The theorem also holds if there is no automorphism except the identity and no derivation except $0$, for example for $\mathbb{Q}\subset\mathbb{Q}(\sqrt[3]2)$. The ring of all linear maps is always there.

## Every value is a constant

The proof takes less than a page, and its third step is a small surprise.

*Before we begin: $M$ is a field.* The maps $T$ are additive, so sums and negatives of elements of $M$ lie in $M$. From the equation in the definition one also reads off $1\in M$, and $T(mm'y)=mT(m'y)=mm'T(y)$. And for $m\ne0$ in $M$ we have $m\,T(m^{-1}y)=T(mm^{-1}y)=T(y)$, so $T(m^{-1}y)=m^{-1}T(y)$.

*First, a dual basis.* Let $F_1,\dots,F_r$ be a basis of $A$ over $L$. Think of a table with $r$ rows and one column $(F_1(x),\dots,F_r(x))$ for each $x\in L$. The rows are linearly independent over $L$.

:::pause
Why are there $r$ columns that are linearly independent? What would follow if all columns lay in a proper subspace of $L^r$?
+++
A proper subspace satisfies a linear equation $c_1t_1+\dots+c_rt_r=0$ with coefficients that are not all $0$. Then $\sum c_iF_i(x)=0$ for all $x$, so the rows would be dependent. So the columns span $L^r$, and $r$ of them form a basis.
:::

So there are $x_1,\dots,x_r$ for which the matrix $(F_i(x_j))$ is invertible. With its inverse one changes the basis $F_1,\dots,F_r$ into a basis $E_1,\dots,E_r$ with

$$E_i(x_i)=1,\qquad E_i(x_j)=0\text{ for }i\ne j .$$

Then for each $T\in A$ we have $T=\sum_kT(x_k)E_k$. For $T$ is some combination of the $E_k$, and one finds the coefficients by inserting the $x_k$. *A map in $A$ is known if one knows its $r$ values at the $x_k$.*

*Then: the values are constants.* We claim that $E_i(y)\in M$ for all $y\in L$. Let $T\in A$ and $w\in L$. Look at the map $T\circ\ell_w\circ E_i$, which sends $y$ to $T(w\,E_i(y))$. It lies in $A$, since $A$ is a ring.

:::pause
Which values does this map have at $x_1,\dots,x_r$? So which map is it?
+++
At $x_k$ it is $T(w\cdot E_i(x_k))$. This is $T(w)$ for $k=i$, and $0$ otherwise. The map $T(w)E_i$ has the same values. So they are equal: $T(w\,E_i(y))=T(w)\,E_i(y)$ for all $y$. As this holds for all $T$ and $w$, the element $E_i(y)$ passes through every map. So it lies in $M$.
:::

*So we have a basis of $L$ over $M$.* The identity lies in $A$. So for it the formula reads $y=\sum_kE_k(y)\,x_k$ with coefficients $E_k(y)\in M$. So the $x_k$ span $L$ over $M$. And if $\sum m_kx_k=0$ with $m_k\in M$, one applies $E_i$ and gets $m_i=0$. So $[L:M]=r$.

*Then the ring.* All maps in $A$ are linear over $M$. The space of all linear maps over $M$ has the dimension $r$ over $L$ as well, since such a map is known by its values at $x_1,\dots,x_r$, and these can be prescribed. So $A$ is all of it.

*At last the way back.* Let us start with a subfield $F$ such that $[L:F]=n$ is finite. Let $A$ be the ring of all maps that are linear over $F$. For the same reason it has the dimension $n$ over $L$. The field $M$ that belongs to it contains $F$, and $[L:M]=n=[L:F]$. So $M=F$, and we are back where we started.

::drills rings

## The theorem of Artin in six lines

Let $G$ be a finite group of automorphisms of $L$. The ring $A$ of all $\sum c_\sigma\sigma$ is generated by the $\sigma\in G$ as a vector space over $L$. They are [linearly independent][^dedekind]. So $r=|G|$. The field $M$ is the fixed field $L^G$. So $[L:L^G]=|G|$. And if $\tau$ is any automorphism that fixes $L^G$, then $\tau$ is linear over $M$, so $\tau\in A$, so $\tau$ is a combination of the $\sigma$. By the independence it is one of them.

[^dedekind]: [What does a group of automorphisms fix?](/read/dev.fld.galois.artin.six-numbers) There a shortest solution gives the bound from above. [The proof by equations](/atom/fld.galois.artin.proof-by-equations) takes the bound from below from the independence of the automorphisms.

:::pause
Compare with the [proof by equations](/atom/fld.galois.artin.proof-by-equations). There the bound from above needs a shortest solution, and the bound from below needs the independence of the automorphisms. One can prove this independence with a shortest relation. Which of the two is still needed here?
+++
Only the independence, with its shortest relation. In place of the shortest solution for the bound from above we now have the dual basis.
:::

::proofs shortest-or-ring

## The same for derivations

Let now $L$ be a field of characteristic $p>0$, and $K$ a subfield with $L^p\subseteq K$ and $[L:K]$ finite. Take a line $LD$ with a derivation $D\ne0$ of $L$ *over $K$* such that $D^p\in LD$.

:::pause
Which maps are needed to span the ring $A$ that $D$ and all multiplications generate? Use $D\circ\ell_a=a\,D+D(a)$.
+++
With this rule one moves all multiplications to the left. So $A$ is spanned by $1,D,D^2,D^3,\dots$ And $D^p=cD$ for some $c\in L$. So $D^p$ and all higher powers can be expressed by $1,D,\dots,D^{p-1}$. So the dimension $r$ is at most $p$.
:::

By the theorem $[L:M]=r\le p$, where $M$ is the field of the elements that $D$ sends to $0$. It contains $K$. It is not $L$, as $D\ne0$. And since $L^p\subseteq M$, the degree is a power of $p$. So $[L:M]=p$, and the derivations of $L$ over $M$ form a space of the dimension $1$. So this space is $LD$. *The line comes from a field.*

In larger spaces one has to put a product of derivations into a fixed order. For this one uses $ED=DE+(ED-DE)$, and so the space must contain the commutators. In characteristic $2$ this is no separate condition: there $DE-ED=(D+E)^2-D^2-E^2$, so a subspace that contains all squares contains the commutators too. Otherwise nothing is new.

:::atom fld.inseparable.jacobson | Jacobson's correspondence
Let $L$ be a field of characteristic $p>0$, and $K$ a subfield with $L^p\subseteq K$ and $[L:K]$ finite. The fields $M$ between $K$ and $L$ correspond to the subspaces $\mathfrak g$ over $L$ of the derivations of $L$ over $K$ that contain with $D$ and $E$ also $DE-ED$ and $D^p$. To $M$ belong the derivations of $L$ over $M$, and to $\mathfrak g$ the elements that all $D\in\mathfrak g$ send to $0$. The larger the field, the smaller the space, and
$$[L:M]=p^{\dim_L\mathfrak g} .$$
:::

:::pause
Compare the two correspondences. What corresponds to the group, to its order, and to the condition that a subgroup contains with $\sigma$ and $\tau$ also $\sigma\tau$?
+++
The space $\mathfrak g$, the number $p^{\dim\mathfrak g}$, and the condition that $\mathfrak g$ is a subspace that contains $DE-ED$ and $D^p$. In both cases the condition says that the ring $A$ is not larger than it has to be: its dimension is $|H|$ in the one case and $p^{\dim\mathfrak g}$ in the other.
:::

Neither correspondence is a case of the other. For a finite separable extension $L/K$ the only derivation over $K$ is $0$, and here the only automorphism over $K$ is the identity. But both are cases of the theorem on rings. What remains special each time is to *recognise which rings occur*.

[Something similar][^flows] is known from geometry. In space a field of directions, in each point a plane, need not be tangent to surfaces. The condition for it is about $DE-ED$, too. But there is no $D^p$ there, and no degree.

[^flows]: This is the theorem of Frobenius on families of tangent planes. The two theorems are only alike. One does not follow from the other.

:::recall guess
This was your guess about $D$ and $E$. What does applying twice have to do with it?
:::

:::write whole-proof proof | A line that comes from a field, with nothing in front of you
Let $L$ be a field of characteristic $p>0$, and let $D\ne0$ be a derivation of $L$ with $D^p=cD$ for some $c\in L$. Let $M$ be the field of all $m\in L$ with $D(m)=0$. Prove that $[L:M]=p$. You may use the theorem on rings of maps, and that a field $M$ with $L^p\subseteq M\subseteq L$ has as $[L:M]$ a power of $p$ if this is finite.
+++ hint
Which ring do $D$ and the multiplications generate? Find a small set that spans it.
+++
Let $A$ be the set of all maps $a_0+a_1D+\dots+a_{p-1}D^{p-1}$ with $a_i\in L$. It contains the multiplications and $D$. It is closed under sums. We show that it is closed under composition. From $D(ay)=D(a)y+aD(y)$ we get $D\circ\ell_a=aD+\ell_{D(a)}$. So $D\circ(aD^i)=aD^{i+1}+D(a)D^i$. For $i=p-1$ we use $D^p=cD$. So $D\circ T\in A$ for each $T\in A$, and then also $D^i\circ T\in A$ and $aD^i\circ T\in A$. So $A$ is a ring, and its dimension $r$ over $L$ is at most $p$.

An element $m$ satisfies $T(my)=mT(y)$ for all $T\in A$ and $y\in L$ exactly if this holds for $T=D$, because $A$ is generated by $D$ and the multiplications. As $D(my)-mD(y)=D(m)y$, this means $D(m)=0$. So $M$ is the field that belongs to $A$, and $[L:M]=r\le p$.

For $x\in L$ we have $D(x^p)=px^{p-1}D(x)=0$, so $L^p\subseteq M$, and $[L:M]$ is a power of $p$. As $D\ne0$, $M\ne L$. So $[L:M]=p$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Not every space of derivations comes from a field. With $D$ and $E$ it must contain $D^p$ and $DE-ED$. Let $L$ be a finite extension of $K$ in characteristic $p>0$ with $L^p\subseteq K$. Then this is enough for a subspace over $L$ of the derivations of $L$ *over $K$*: it belongs to a field between $K$ and $L$.
- Automorphisms and derivations generate rings of maps, together with the multiplications.
- A ring of additive maps that contains all multiplications and has a *finite* dimension $r$ over $L$ belongs to exactly one subfield $M$, and $[L:M]=r$. This is the common core.
- In the proof a dual basis is chosen, and each of its values turns out to be a constant.
- If two theorems look alike, search for the object that both produce.
:::

## Problems

::problem x.fld.layers.lines

:::write whole-plane proof | Which lines find a field?
Let $L=\mathbb{F}_2(x,y)$ and $K=\mathbb{F}_2(x^2,y^2)$. For $c\in L$ let $D_c=\partial_x+c\,\partial_y$.

(a) Show that the line $LD_c$ belongs to a field in between exactly if $D_c(c)=0$.

(b) Let $D_c(c)=0$ and $c\notin K$. Show that the field is $K(c)$.

(c) Let $c\in K$. Show that the field is $K(y+cx)$.

(d) For which $k\in K$ does the line of $c=\frac yx+kx$ belong to a field?
+++ hint
$D_c^2$ sends $x$ to $0$. Which multiple of $D_c$ does so?
+++
(a) By the theorem the line belongs to a field exactly if $D_c^2\in LD_c$. (The square of $aD_c$ is $a^2D_c^2+aD_c(a)D_c$, and commutators of two multiples of $D_c$ are multiples of $D_c$.) We have $D_c^2(x)=D_c(1)=0$ and $D_c^2(y)=D_c(c)$. A multiple $aD_c$ sends $x$ to $a$. So $D_c^2=aD_c$ only for $a=0$, so only if $D_c(c)=0$. Conversely, if $D_c(c)=0$, then $D_c^2=0$ lies in the line.

(b) The field $M$ has the degree $2$ below $L$, so it has the degree $2$ over $K$. It contains $c$, and $c\notin K$. So $M=K(c)$.

(c) $D_c(y+cx)=c+c=0$, since $D_c(c)=0$ for $c\in K$. And $y+cx\notin K$, since $\partial_y(y+cx)=1$. So the field is $K(y+cx)$.

(d) For all. $D_c(c)=\partial_xc+c\,\partial_yc=\frac y{x^2}+k+\left(\frac yx+kx\right)\frac1x=\frac{2y}{x^2}+2k=0$.
:::

:::write heisenberg proof | Commutators are not enough
Let $p$ be an odd prime number, $L=\mathbb{F}_p(x,y)$ and $K=\mathbb{F}_p(x^p,y^p)$. Let $D=\partial_x+x^{p-1}\partial_y$.

(a) Show that the line $LD$ contains with any two elements also their commutator.

(b) Calculate $D^k(y)$ for $k=1,\dots,p$. Show that $D^p=-\partial_y$.

(c) Does the line belong to a field in between? Which field does the line fix?
+++ hint
$(p-1)!\equiv-1$ modulo $p$, by the theorem of Wilson.
+++
(a) $[aD,bD]=\left(aD(b)-bD(a)\right)D$.

(b) $D(y)=x^{p-1}$, and $D^k(y)=(p-1)(p-2)\cdots(p-k+1)\,x^{p-k}$ for $k=2,\dots,p$. For $k=p$ this is $(p-1)!=-1$. And $D^p(x)=D^{p-1}(1)=0$. $D^p$ is a derivation over $K$ with $x\mapsto0$ and $y\mapsto-1$. So $D^p=-\partial_y$.

(c) No. $D^p=-\partial_y$ is not a multiple of $D$: a multiple $aD$ that sends $x$ to $0$ is $0$. An element that $D$ sends to $0$ is sent to $0$ by $\partial_y$, so also by $\partial_x=D-x^{p-1}\partial_y$. So it lies in $K$. The line has the field $K$, as the whole plane does.
:::
