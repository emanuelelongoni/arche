---
id: dev.fld.galois.correspondence.two-missing-fields
title: Do the subgroups find every field in between?
status: draft
commission: the reading "why-nothing-lost-either-direction" of the inquiry "galois" in docs/proposals/levels
mathematics: dev.fld.galois.correspondence.two-missing-fields/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.galois.artin, capability: apply}
  - {atom: fld.symmetry.torsor, capability: apply}
  - {atom: fld.symmetry.relations, capability: recall}
---

Let $c=\sqrt[4]2$. The four complex roots of $X^4-2$ are $c$, $ic$, $-c$ and $-ic$. They are the corners of a square. Let $L$ be the field that they generate, $L=\mathbb{Q}(c,i)$. It has the degree $8$. Which fields lie between $\mathbb{Q}$ and $L$?

One sees $\mathbb{Q}$ and $L$ themselves. One sees $\mathbb{Q}(\sqrt2)$, $\mathbb{Q}(i)$ and $\mathbb{Q}(i\sqrt2)$. One sees $\mathbb{Q}(\sqrt2,i)$, $\mathbb{Q}(c)$ and $\mathbb{Q}(ic)$. These are eight fields.

The automorphisms of $L$ are [the eight symmetries of the square][^square]. This group has [*ten* subgroups][^count].

[^square]: An automorphism is known by the images of $c$ and $i$. There are four choices for $c$ and two for $i$, and all eight occur, since the degree is $8$. [Which permutations of the roots are symmetries?](/read/dev.fld.symmetry.relations.which-permutations)

[^count]: The rotations in a subgroup form a group $R$. This is $1$, or it consists of the identity and the half turn, or of all four rotations. So there are three subgroups without reflections. If a reflection $s$ is there too, the subgroup consists of $R$ and the reflections $Rs$, since the product of two reflections is a rotation. The four reflections are divided into such sets $Rs$ of $|R|$ elements, and each of them gives a group with $R$. So there are $4$, $2$ or $1$ of them, and $3+4+2+1=10$. [The ten subgroups](/atom/grp.zoo.eg-subgroups-of-d4)

:::write guess line
Eight fields and ten subgroups. Are there two more fields that one does not see? Or do two subgroups go without a field of their own? Guess.
:::

## Over and back

Two roads lead between the subgroups of the group $G$ and the fields between $\mathbb{Q}$ and $L$.

- From a subgroup $H$ to a field: $L^H$ consists of all elements that $H$ fixes.
- From a field $M$ to a subgroup: $\operatorname{Aut}(L/M)$ consists of all automorphisms that fix every element of $M$.

Both reverse the order. If $H_1\subseteq H_2$, then all that $H_2$ fixes is fixed by $H_1$, so $L^{H_2}\subseteq L^{H_1}$. If $M_1\subseteq M_2$, then every automorphism that fixes $M_2$ fixes $M_1$, so $\operatorname{Aut}(L/M_2)\subseteq\operatorname{Aut}(L/M_1)$.

What happens if one goes over and back again? For the groups the answer is [the theorem of Artin][^artin]. An automorphism that fixes everything that $H$ fixes lies in $H$. So the road $H\to L^H\to\operatorname{Aut}(L/L^H)$ ends where it began. In particular *different subgroups have different fields*. So there must be two more fields.

[^artin]: [What does a group of automorphisms fix?](/read/dev.fld.galois.artin.six-numbers) There are no more automorphisms over $L^H$ than those in $H$, and $[L:L^H]=|H|$.

Let us name the symmetries. Let $\rho$ be the quarter turn, $\rho(c)=ic$ and $\rho(i)=i$. Let $\kappa$ be the complex conjugation, $\kappa(c)=c$ and $\kappa(i)=-i$. The four reflections are $\kappa$ and $\rho^2\kappa$, whose axes go through corners, and $\rho\kappa$ and $\rho^3\kappa$, whose axes go between the corners. The fields of the last two are missing in our list. For by the theorem of Artin these fields have the degree $4$ over $\mathbb{Q}$. The three fields of degree $4$ in the list contain $i$, $c$ or $ic$, and each of the two reflections moves all three of these numbers.

:::pause
$\rho\kappa$ sends $c$ to $\rho(c)=ic$. Where does it send $i$, and where $ic$? Find a number that is not rational and that $\rho\kappa$ fixes. (Add up.)
+++
It sends $i$ to $-i$ and $ic$ to $-i\cdot ic=c$. So it exchanges the neighbours $c$ and $ic$, and it fixes the orbit sum $c+ic=(1+i)c$.
:::

So here is a new field: $\mathbb{Q}((1+i)c)$. How large is it? The four rotations $1,\rho,\rho^2,\rho^3$ send $(1+i)c$ to the four different numbers $i^k(1+i)c$. So its degree is at least $4$. And $\rho\kappa$ fixes it, so it is not all of $L$, and its degree is $4$. Its fourth power is

$$\bigl((1+i)c\bigr)^4=(1+i)^4\cdot2=-4\cdot2=-8 .$$

So this number is a root of $X^4+8$. *The group has announced a root of another equation before anybody saw it.* The field of $\rho^3\kappa$ is $\mathbb{Q}((1-i)c)$ in the same way.

::live fld-between/ten

::drills stabilisers

## Is there an eleventh?

Now there are ten fields. But this does not show that there is no eleventh. The ten were found from the groups. Perhaps there is a field $M$ that belongs to no group.

Let us go the other way round. Start with a field $M$, take its group $H=\operatorname{Aut}(L/M)$, and take the field of this group, $L^H$. It certainly contains $M$. Is it $M$?

:::pause no
"Both roads are defined by the same condition, *$\sigma$ fixes $a$*. So over and back is the identity in both directions, automatically." Test this with $\mathbb{Q}(\sqrt[3]2)$ in the place of $L$ and $M=\mathbb{Q}$. Is it right?
+++
It is wrong. $\mathbb{Q}(\sqrt[3]2)$ is a real field, and the other two cube roots of $2$ are not real. So the only automorphism is the identity. It fixes everything. The road leads from $M=\mathbb{Q}$ to the trivial group and back to $\mathbb{Q}(\sqrt[3]2)$. The definition gives only $M\subseteq L^H$.
:::

So for the fields there must be [another reason][^free]. It uses that $L$ contains *all* roots of a polynomial, and that these are simple. Let us recall: an extension $L$ of $K$ is called *Galois* if it is finite and $K$ is exactly the field that $\operatorname{Aut}(L/K)$ fixes. Equivalently, $L$ is generated by all roots of a polynomial over $K$ that has only simple roots.

[^free]: What follows from the definition alone holds for every relation: over, back and over again is the same as over once. How much more than this is true is the question of [another page](/read/dev.fld.between.closed-steps.one-step-as-good-as-all).

:::pause
Let $L$ be Galois over $K$, and let $M$ lie between $K$ and $L$. Why is $L$ Galois over $M$ as well?
+++
$L$ is generated over $K$ by all roots of a polynomial $f$ over $K$ with simple roots. The same $f$ is a polynomial over the larger field $M$, and its roots generate $L$ over $M$ as well. So $L$ is Galois over $M$.
:::

And this is all. That $L$ is Galois over $M$ says precisely that $\operatorname{Aut}(L/M)$ fixes nothing outside $M$. So the road $M\to\operatorname{Aut}(L/M)\to L^{\operatorname{Aut}(L/M)}$ also ends where it began. There is no eleventh field.

:::atom fld.galois.correspondence | One list, read in two directions
Let $L$ be a finite Galois extension of $K$ with the group $G$. The maps $H\mapsto L^H$ and $M\mapsto\operatorname{Aut}(L/M)$ are inverse to each other. They match the subgroups $H$ of $G$ with the fields $M$ between $K$ and $L$, and they reverse inclusions. If $H$ and $M$ belong together, then $L$ is Galois over $M$ with the group $H$, and
$$[L:M]=|H|,\qquad[M:K]=[G:H] .$$
:::

The proof has two halves, and they have *different reasons*. For the groups one needs only that they are finite. For the fields one needs that no root is missing and that the roots are simple. [The picture][^ten] shows the ten fields. Read upside down, it is the diagram of the ten subgroups.

[^ten]: ![ten]
  The ten fields. Each stands for its subgroup, and the large subgroups belong to the fields at the bottom. The two fields that were missing are marked.

Nobody would have found it obvious that there are only finitely many fields between $\mathbb{Q}$ and $L$. And now one can even count them without calculating with a single number.

## How to read the list

*The degree is an index.* So one knows the degree of a field before one knows a generator.

*Which field does a number generate?* Let $a\in L$. The automorphisms in $G$ fix all elements of $K$. So one of them fixes every element of $K(a)$ exactly if it fixes $a$. So the group of $K(a)$ is the stabiliser of $a$, and the degree of $a$ over $K$ is the index of the stabiliser, that is, *the number of different images of $a$*.

:::pause
Which field does $c+i$ generate? Find which of the eight symmetries fix it.
+++
An automorphism sends $c+i$ to $i^kc\pm i$. If this is equal to $c+i$, compare: $1,c,c^2,c^3$ and their products with $i$ are a basis of $L$ over $\mathbb{Q}$, so $i^kc=c$ and $\pm i=i$. Only the identity fixes it. So its field is all of $L$, and $c+i$ has the degree $8$.
:::

*Intersections and joins change places.* An automorphism fixes the field that $M_1$ and $M_2$ generate exactly if it fixes both. And an element is fixed by $H_1$ *and* by $H_2$ exactly if the group that both generate fixes it.

:::atom fld.between.meet-join | Intersections and joins
Let $L$ be a finite Galois extension of $K$, and let $M_1$ and $M_2$ be fields between $K$ and $L$, with the groups $H_1$ and $H_2$. The field that $M_1$ and $M_2$ generate has the group $H_1\cap H_2$. The field $M_1\cap M_2$ has the group that $H_1$ and $H_2$ generate.
:::

:::pause
What is $\mathbb{Q}(c)\cap\mathbb{Q}((1+i)c)$? Both fields have the degree $4$.
+++
The groups are $\{1,\kappa\}$ and $\{1,\rho\kappa\}$. Together they generate a group that contains $\rho\kappa\cdot\kappa=\rho$, so all of $G$. So the intersection is $\mathbb{Q}$. For $\mathbb{Q}(c)$ and $\mathbb{Q}(ic)$ it is different: $\kappa$ and $\rho^2\kappa$ generate a group of order $4$, and the intersection is $\mathbb{Q}(\sqrt2)$.
:::

::drills list

## Steps of two

Each of our fields of degree $4$ contains a field of degree $2$. This is true in every Galois extension of degree $4$, since a group with four elements has a subgroup with two. Is it true for every extension of degree $4$?

:::pause no
Let $a$ be a root of $X^4-2X-2$. This polynomial is [irreducible][^eisenstein], so $\mathbb{Q}(a)$ has the degree $4$. [All $24$ permutations][^resolvent] of its four roots are symmetries. A field of degree $2$ in $\mathbb{Q}(a)$ would belong to which kind of subgroup? Is there one?
+++
$\mathbb{Q}(a)$ belongs to the group of the permutations that fix $a$. It is a copy of $S_3$ and has the index $4$ in $S_4$. A field of degree $2$ below it would have a group with $12$ elements that contains this $S_3$. [The only subgroup of $S_4$ with $12$ elements](/atom/grp.classification.s4-index-two-is-a4) is that of the even permutations, and it does not contain an exchange of two roots. So there is no such field.
:::

[^eisenstein]: Eisenstein's criterion with the prime number $2$: it divides the coefficients $-2$ and $-2$ and not the leading one, and $4$ does not divide the last one.

[^resolvent]: The [cubic resolvent](/atom/fld.inverse-galois.resolvent) of $X^4-2X-2$ is $Y^3+8Y-4$. A rational root of it would be one of $\pm1,\pm2,\pm4$, and none of these is a root. So it is irreducible. Its [discriminant](/atom/fld.galois.cubic) $-4\cdot8^3-27\cdot4^2=-2480$ is not a square in $\mathbb{Q}$, so its roots generate a field of degree $6$. By the theorem on the resolvent the group of $X^4-2X-2$ is then $S_4$.

:::atom fld.between.false-middle-step | Always in two steps?
"Every extension of $\mathbb{Q}$ of degree $4$ contains a field of degree $2$ over $\mathbb{Q}$." This is false.
:::

So a question about numbers, which seems to require a search among infinitely many of them, was decided by looking at permutations of four things. This is what the correspondence is for. For a real number of degree $4$ it also decides [whether one can draw it with ruler and compass][^draw].

[^draw]: [Is a power of two enough?](/read/dev.fld.reach.quartic-test.two-ladders)

:::recall guess
This was your guess about the two missing fields. Which half of the theorem gives the answer?
:::

:::write whole-proof proof | The correspondence, with nothing in front of you
Let $L$ be a finite Galois extension of $K$ with the group $G$. Prove that $H\mapsto L^H$ is a bijection from the subgroups of $G$ to the fields between $K$ and $L$, and that $[L^H:K]=[G:H]$. You may use the theorem of Artin, and that an extension $L$ of a field $K$ is finite and Galois exactly if $L$ is generated over $K$ by all roots of a polynomial *with coefficients in $K$* that has only simple roots in every larger field.
+++ hint
Give the inverse map, and check both compositions. They need different reasons.
+++
Let $\Phi(H)=L^H$ and $\Psi(M)=\operatorname{Aut}(L/M)$. If $H$ is a subgroup of $G$, then $L^H$ is a field that contains $K$. If $M$ contains $K$, then $\Psi(M)$ is a subgroup of $G$.

*$\Psi\Phi$ is the identity.* By the theorem of Artin, every automorphism of $L$ that fixes $L^H$ lies in $H$. So $\operatorname{Aut}(L/L^H)=H$.

*$\Phi\Psi$ is the identity.* Let $K\subseteq M\subseteq L$. The field $L$ is generated over $K$ by all roots of a polynomial $f\in K[X]$ with simple roots. The same is true over $M$, since $f\in M[X]$. So $L$ is Galois over $M$, that is, $M$ is the fixed field of $\operatorname{Aut}(L/M)$.

So $\Phi$ is a bijection. For the degree use the theorem of Artin for $H$ and for $G$: $[L:L^H]=|H|$ and $[L:K]=|G|$, as $K=L^G$. So $[L^H:K]=\frac{|G|}{|H|}=[G:H]$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a finite Galois extension the subgroups and the fields in between are one list, read in two directions.
- From a group over and back: the theorem of Artin. From a field over and back: no root is missing, and the roots are simple.
- In a finite Galois extension the degree of a field in between is the index of its group, and the degree of a number is the number of its different images.
- The group announces fields that one has not seen. Orbit sums find them.
- An extension that is not Galois may hide nothing in between, even if its degree is not a prime number.
:::

## Problems

::problem x.fld.between.cube-root

:::write no-small proof | Fields that contain each other's copies
Let $L$ be a finite Galois extension of $K$ with the group $G$.

(a) Suppose that $G$ is cyclic of order $n$. Show that for every divisor $d$ of $n$ there is exactly one field of degree $d$ between $K$ and $L$, and that for two fields in between $M_1\subseteq M_2$ holds exactly if $[M_1:K]$ divides $[M_2:K]$.

(b) Suppose that between $K$ and $L$ there is no field except $K$ and $L$, and $L\ne K$. Show that $[L:K]$ is a prime number.

(c) Show that (b) is false if $L$ is not assumed to be Galois.
+++ hint
For (b), take an element of $G$ other than $1$.
+++
(a) A cyclic group of order $n$ has exactly one subgroup $H_e$ of each order $e$ that divides $n$, and $H_e\subseteq H_{e'}$ exactly if $e$ divides $e'$. The field of $H_e$ has the degree $\frac ne$. So there is one field for each divisor $d=\frac ne$. For $M_1$ and $M_2$ with the groups $H_{e_1}$ and $H_{e_2}$ we have $M_1\subseteq M_2$ exactly if $H_{e_2}\subseteq H_{e_1}$, so exactly if $e_2$ divides $e_1$. This is the same as that $\frac n{e_1}$ divides $\frac n{e_2}$.

(b) By the correspondence $G$ has no subgroup except $1$ and $G$, and $G\ne1$. Let $g\ne1$. Then $g$ generates $G$, so $G$ is cyclic, of the order $n$. A cyclic group has a subgroup for each divisor of $n$. So $n$ has only the divisors $1$ and $n$.

(c) Let $a$ be a root of $X^4-2X-2$. The degree is $4$. A field strictly between $\mathbb{Q}$ and $\mathbb{Q}(a)$ would have the degree $2$, and there is none, as we saw in "Steps of two".
:::

:::write infinite-many proof | Without Galois
(a) Let $p$ be a prime number, $L=\mathbb{F}_p(x,y)$ with two independent variables, and $K=\mathbb{F}_p(x^p,y^p)$. Show that $\operatorname{Aut}(L/K)$ is trivial, and that there are infinitely many fields between $K$ and $L$.

(b) Let $L$ be a finite extension of $K$, and let $G=\operatorname{Aut}(L/K)$, but let $L$ not be Galois over $K$. Which fields between $K$ and $L$ does the correspondence find? Show that they are exactly the fields that contain $L^G$.
+++ hint
In (b), $L$ is Galois over $L^G$.
+++
(a) An automorphism $\sigma$ over $K$ satisfies $\sigma(x)^p=\sigma(x^p)=x^p$, so $(\sigma(x)-x)^p=0$ and $\sigma(x)=x$. In the same way $\sigma(y)=y$. So $\sigma=1$.

The degree of $L$ over $K$ is $p^2$. For the $p^2$ products $x^iy^j$ with $0\le i,j<p$ span $L$ over $K$. And they are independent: in a relation one can take polynomials in $x^p$ and $y^p$ as coefficients, and then the exponents of $x$ or those of $y$ in different terms are different modulo $p$, so nothing cancels.

For $k\in K$ let $z=x+ky$. Then $z^p\in K$, so $K(z)$ has at most the degree $p$ over $K$. And $L=K(z,y)$ has at most the degree $p$ over $K(z)$, since $y^p\in K$. The product of the two degrees is $p^2$, so both are $p$. If the fields for $k\ne k'$ were equal, they would contain $(k-k')y$, so $y$ and $x$, and would be $L$, of degree $p^2$. As $K$ is infinite, there are infinitely many.

(b) $G$ is finite, and by the theorem of Artin $L$ has the degree $|G|$ over $L^G$, and $G$ is the group of all automorphisms over $L^G$. So $L$ is Galois over $L^G$ with the group $G$. The correspondence for this extension matches the subgroups of $G$ with the fields between $L^G$ and $L$. The field of each subgroup of $G$ contains $L^G$. So exactly these fields are found.
:::
