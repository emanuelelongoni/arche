---
id: fld.galois.artin
status: draft
reading:
  - id: dev.fld.galois.artin.six-numbers
    says: Six substitutions, their fixed functions, and the shortest solution.
  - id: dev.fld.galois.correspondence.two-missing-fields
    says: What follows for the fields in between.
  - id: dev.fld.between.closed-steps.one-step-as-good-as-all
    says: What happens if the group is infinite.
says: |-
  Let $G$ be a finite group of automorphisms of a field $L$, and let $K=L^G$ be the field of the elements that all automorphisms in $G$ fix. Then

  $$[L:K]=|G|,$$

  and every automorphism of $L$ that fixes all elements of $K$ lies in $G$.
needs: 'Nothing is assumed about $L$, neither its characteristic nor that it is algebraic over something. $[L:K]$ is the dimension of $L$ as a vector space over $K$.'
techniques:
  - name: Take a shortest relation
    says: 'Let the group act on a solution with as few entries other than $0$ as possible, one entry being $1$. The difference is shorter, so it is $0$. So the entries are fixed.'
  - name: Pin a field between two bounds
    says: 'A guessed field $F\subseteq L^G$ is all of $L^G$ if $[L:F]\le|G|$. For the inequality one needs only an equation.'
  - name: Add and multiply over the group
    atom: fld.between.orbit-sum
    says: 'Orbit sums, orbit products and the coefficients of $\prod_{\sigma\in G}(T-\sigma(a))$ are fixed. The orbit sums already give all of $K$.'
neighbours:
  weaker:
    items:
      - atom: fld.galois.independence
        name: Independence of automorphisms
        says: 'It gives one half: $n$ different automorphisms over $K$ need at least the degree $n$.'
  stronger:
    items:
      - atom: fld.between.closed-steps
        name: Finitely many steps above something closed
        says: 'The theorem is the case that begins with the trivial group. One may also begin with an infinite group that comes back.'
      - atom: fld.galois.correspondence
        name: The correspondence
        says: 'Artin&#8217;s theorem for all subgroups of a group at once, together with the way back from the fields.'
  confused:
    items:
      - name: Bounded elements, bounded extension
        says: 'Each element of $L$ has at most the degree $|G|$ over $K$. This alone does not give $[L:K]\le|G|$. One needs also that the extension is separable, or the direct proof.'
      - atom: fld.galois.equivalent
        name: The other inequality
        says: 'If one begins with an extension of $K$, only $|\operatorname{Aut}(L/K)|\le[L:K]$ holds. Equality needs that $K$ is the fixed field.'
  next:
    items:
      - atom: fld.galois.normal-basis
        name: A basis that the group permutes
        says: 'If $K$ is infinite, there is an element whose $|G|$ images are a basis of $L$ over $K$.'
      - atom: fld.galois.theorem-90
        name: When a product over the orbit is one
        says: 'For a cyclic group one knows which elements have the orbit product $1$.'
---

## Two elements, and the complex numbers

Let $\kappa$ be the complex conjugation. The group $\{1,\kappa\}$ has two elements, and it fixes exactly the real numbers. So the theorem says $[\mathbb{C}:\mathbb{R}]=2$, and this one knew.

But there are other groups with two elements, for example $\{1,\tau\kappa\tau^{-1}\}$ for a wild automorphism $\tau$ of $\mathbb{C}$. Nobody can write down such a $\tau$, and the field that this group fixes is a strange copy of $\mathbb{R}$ in $\mathbb{C}$. The theorem says all the same: $\mathbb{C}$ has the degree $2$ over it. One did not need to know the fixed field.

## The same thing in several places

| Field $L$ | Group $G$ | Order | Fixed field |
| --- | --- | --- | --- |
| $\mathbb{C}$ | the conjugation | $2$ | $\mathbb{R}$ |
| $\mathbb{F}_{p^n}$ | the powers of $a\mapsto a^p$ | $n$ | $\mathbb{F}_p$ |
| $k(x)$ | $x\mapsto\frac1x$ | $2$ | $k\bigl(x+\frac1x\bigr)$ |
| $k(x)$, $k$ of characteristic $p$ | $x\mapsto x+a$ with $a\in\mathbb{F}_p$ | $p$ | $k(x^p-x)$ |
| $k(x_1,\dots,x_n)$ | all permutations of the variables | $n!$ | the field of the elementary symmetric functions |
| $\mathbb{Q}(i,\sqrt[4]2)$ | the quarter turn $\sqrt[4]2\mapsto i\sqrt[4]2$, $i\mapsto i$ | $4$ | $\mathbb{Q}(i)$ |

:::pause
Verify the fourth row. Why is $x^p-x$ fixed, and why is there nothing that $x^p-x$ does not generate?
+++
$(x+a)^p-(x+a)=x^p+a^p-x-a=x^p-x$, since $a^p=a$. So $k(x^p-x)\subseteq L^G$. And $x$ is a root of $T^p-T-(x^p-x)$, so $[L:k(x^p-x)]\le p$. As $[L:L^G]=p$, the two fields are equal.
:::

::drills find

## What one can do with it

It turns the question "what is fixed?" into a comparison of two numbers. And it gives the minimal polynomial of each element at once:

:::claim orbit-polynomial | The minimal polynomial over the fixed field
Let $G$ be a finite group of automorphisms of $L$, let $a\in L$, and let $a_1,\dots,a_m$ be the *different* elements among the $\sigma(a)$ with $\sigma\in G$. Then $(T-a_1)\cdots(T-a_m)$ is the minimal polynomial of $a$ over $L^G$. So $a$ generates $L$ over $L^G$ exactly if only the identity in $G$ fixes $a$.
+++
$G$ permutes the $a_i$, so the coefficients of the product are fixed. If a polynomial over $L^G$ has the root $a$, it also has the roots $\sigma(a)$, so it is divisible by the product. So the product is the minimal polynomial. The degree of $a$ is $m$, and by the theorem $a$ generates $L$ exactly if $m=|G|$. This means that the $\sigma(a)$ are all different. If $\sigma(a)=\tau(a)$, then $\tau^{-1}\sigma$ fixes $a$.
:::

And finiteness is not only convenient:

:::claim infinite | An infinite group reaches infinitely far
If $G$ is an infinite group of automorphisms of $L$, then $L$ has an infinite degree over $L^G$.
+++
Let $u_1,\dots,u_m$ be a basis of $L$ over $L^G$, and let $\sigma_1,\dots,\sigma_{m+1}\in G$ be different. The $m$ equations $\sum_ic_i\sigma_i(u_j)=0$ have a solution $(c_1,\dots,c_{m+1})\ne0$ in $L$. The $\sigma_i$ are linear over $L^G$. So $\sum_ic_i\sigma_i(a)=0$ for all $a\in L$. But different automorphisms are independent. This is a contradiction.
:::

:::pause no
Let $H$ be a subgroup of an infinite group $G$, both acting on $L$, and let $L^H=L^G$. Does $H=G$ follow?
+++
No. On $\mathbb{Q}(x)$ the powers of $x\mapsto x+1$ fix only the constants, and so do all substitutions $x\mapsto\frac{ax+b}{cx+d}$. For finite groups it follows, since $|H|=[L:L^H]=[L:L^G]=|G|$.
:::

::drills use

## Two proofs

That $[L:K]$ is not smaller than $|G|$ follows from the independence of the automorphisms. That it is not larger has two proofs.

*By a shortest solution.* Let $n=|G|$ and take $n+1$ elements $u_j$ of $L$. The $n$ equations $\sum_j\sigma(u_j)x_j=0$ have a solution in $L$ other than $0$. Take one with as few entries other than $0$ as possible, one of them being $1$. For $\tau\in G$ the image under $\tau$ is again a solution, because $\tau$ only exchanges the equations. The difference is shorter, so it is $0$. So all $x_j$ lie in $K$, and the equation for $\sigma=1$ is a linear relation between the $u_j$ over $K$.

*By one generator.* Each $a\in L$ is a root of a polynomial over $K$ of degree at most $n$ with simple roots. Choose $a$ with the largest degree over $K$. For every $b\in L$ the field $K(a,b)$ is generated by one element, because everything is separable. Its degree is not larger than that of $a$, so $b\in K(a)$. So $L=K(a)$, and $[L:K]\le n$.

::proofs shortest-or-generator

## Why these conditions?

| What if … | What happens |
| --- | --- |
| $G$ is infinite | $[L:L^G]$ is infinite, and automorphisms outside $G$ can fix $L^G$. |
| $G$ is only a set of automorphisms, not a group | What the set fixes is also fixed by the group that it generates. The degree is the order of this group, not the size of the set. |
| $L$ is only a commutative ring | The invariants form a subring, but $L$ need not have a basis over it. |
| one begins with $K$ and takes all automorphisms over $K$ | They may fix more than $K$. For $\mathbb{Q}(\sqrt[3]2)$ over $\mathbb{Q}$ they fix everything. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write affine proof | All affine substitutions over a finite field
Let $\mathbb{F}$ be a field with $q$ elements and $L=\mathbb{F}(x)$. Let $G$ be the group of the substitutions $x\mapsto ax+b$ with $a,b\in\mathbb{F}$ and $a\ne0$.

(a) Find a function $u$ with $L^G=\mathbb{F}(u)$.

(b) For $q=2$ and for $q=3$ write down the polynomial over $L^G$ whose roots are all images of $x$.
+++ hint
First look for a function that all substitutions $x\mapsto x+b$ fix. What does $x\mapsto ax$ do to it?
+++
(a) Let $v=x^q-x$. As $c^q=c$ for $c\in\mathbb{F}$, the substitution $x\mapsto ax+b$ sends $v$ to $ax^q+b-ax-b=av$. So it fixes $u=v^{q-1}=(x^q-x)^{q-1}$, because $a^{q-1}=1$. So $\mathbb{F}(u)\subseteq L^G$. And $x$ is a root of $(T^q-T)^{q-1}-u$, a polynomial of degree $q(q-1)$ over $\mathbb{F}(u)$. So $[L:\mathbb{F}(u)]\le q(q-1)=|G|=[L:L^G]$. So $L^G=\mathbb{F}(u)$.

(b) The degree is $|G|$, so $(T^q-T)^{q-1}-u$ is the minimal polynomial of $x$. Its roots are the images of $x$. For $q=2$ it is $T^2+T+u$ with $u=x^2+x$. For $q=3$ it is $(T^3-T)^2-u=T^6+T^4+T^2-u$ with $u=(x^3-x)^2$.
:::

:::write image-determinant proof | A basis seen in its images
Let $G=\{\sigma_1,\dots,\sigma_n\}$ be a group of $n$ automorphisms of $L$, and let $K=L^G$. For $u_1,\dots,u_n\in L$ let $A$ be the matrix with the entries $\sigma_i(u_j)$.

(a) Show that $u_1,\dots,u_n$ is a basis of $L$ over $K$ if and only if $\det A\ne0$.

(b) Show that $(\det A)^2$ lies in $K$.

(c) What is $(\det A)^2$ for $L=\mathbb{Q}(\sqrt d)$, $K=\mathbb{Q}$ and the basis $1,\sqrt d$, where $d$ is an integer that is not a square?
+++ hint
In (a), one direction is a relation between the columns, and the other one between the rows.
+++
(a) Let $\det A\ne0$. If $\sum_ja_ju_j=0$ with $a_j\in K$, then $\sum_ja_j\sigma_i(u_j)=0$ for all $i$. So the vector $(a_j)$ is $0$. So the $u_j$ are independent over $K$. As $[L:K]=n$, they are a basis.

Let $u_1,\dots,u_n$ be a basis, and let $c_1,\dots,c_n\in L$ with $\sum_ic_i\sigma_i(u_j)=0$ for all $j$. The $\sigma_i$ are linear over $K$, so $\sum_ic_i\sigma_i(a)=0$ for all $a\in L$. Since different automorphisms are independent, all $c_i$ are $0$. So the rows of $A$ are independent, and $\det A\ne0$.

(b) $\tau\in G$ sends $A$ to the matrix with the entries $\tau\sigma_i(u_j)$. Its rows are those of $A$ in another order. So $\tau(\det A)=\pm\det A$, and the square is fixed.

(c) $A$ has the rows $(1,\sqrt d)$ and $(1,-\sqrt d)$. So $\det A=-2\sqrt d$, and the square is $4d$.
:::

::problem x.fld.galois.six-functions
