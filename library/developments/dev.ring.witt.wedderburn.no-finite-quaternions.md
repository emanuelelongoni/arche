---
id: dev.ring.witt.wedderburn.no-finite-quaternions
title: Can there be finite quaternions?
status: draft
commission: the reading "why-finite-division-ring-commutative" of the inquiry "finite-fields" in docs/proposals/levels
mathematics: dev.ring.witt.wedderburn.no-finite-quaternions/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: ring.multiple.field-size, capability: apply}
  - {atom: grp.actions.class-equation, capability: apply}
  - {atom: fld.power.returning, capability: recall}
  - {atom: ring.poly.division, capability: apply}
---

Hamilton's quaternions are the sums $x+yi+zj+wk$ with real $x,y,z,w$, where

$$i^2=j^2=k^2=-1,\qquad ij=k=-ji .$$

One can add, subtract and multiply, and one can divide by everything except $0$. But the order matters: $ij$ and $ji$ are different, and so are $jk$ and $kj$, $ki$ and $ik$.

Now take the coefficients modulo $3$. There are $3^4=81$ such quaternions. Can one still divide? Take $1+i+j$ and multiply it by $1-i-j$:

$$\begin{aligned}(1+i+j)(1-i-j)&=1-(i+j)^2\\&=1-(i^2+j^2+ij+ji)\\&=1+1+1=0 .\end{aligned}$$

So $1+i+j$ [has no inverse][^noinverse]. Perhaps $3$ is too small. Take $7$, and multiply $1+2i+3j$ by $1-2i-3j$. This gives $1+4+9=14$, and this is $0$ again.

[^noinverse]: Let $\alpha\beta=0$ and $\beta\ne0$. If $\alpha$ had an inverse, then $\beta=\alpha^{-1}\alpha\beta=0$.

:::write guess line
Will some larger prime do it? Or some quite different finite system, with all the usual rules for adding, multiplying and dividing, except that $ab$ and $ba$ are not always equal? What do you believe?
:::

## Every prime fails

What went wrong with $3$ and $7$? For $\alpha=x+yi+zj+wk$ let $\bar\alpha=x-yi-zj-wk$. Then $\alpha\bar\alpha=x^2+y^2+z^2+w^2$. For real numbers this is $0$ only if all four are $0$. Modulo a prime a sum of squares can come round to $0$.

:::pause
Let $p$ be an odd prime. Show that there are $y,z$ with $1+y^2+z^2=0$ modulo $p$. How many values can $y^2$ have? And how many can $-1-z^2$ have?
+++
$y$ and $-y$ have the same square, and no third element has it. So the squares have $1+\frac{p-1}2=\frac{p+1}2$ values, with $0$ among them. The numbers $-1-z^2$ also have $\frac{p+1}2$ values. Together these are $p+1$ values, but there are only $p$ remainders. So one value is in both lists: $y^2=-1-z^2$.
:::

So for each odd prime $1+yi+zj$ has no inverse, for a suitable $y$ and $z$. Modulo $2$ it is even worse: there $-1=1$, so $ij=ji$, and $(1+i)^2=1+2i+i^2=0$.

So Hamilton's recipe fails for each prime. This does not mean that every recipe fails. Let us look at what *any* such system would have to be.

A ring with $1\ne0$ in which every element except $0$ has an inverse is called a *division ring*. If also $ab=ba$ for all elements, it is a field. Let $D$ be a finite division ring. We want to know whether it must be a field.

:::pause no
"The elements of $D$ other than $0$ form a finite group under multiplication. A finite group of elements of a field is cyclic. In a cyclic group $ab=ba$." Is this a proof?
+++
No. That finite groups of nonzero elements [are cyclic][^cyclic] was proved for fields. The proof uses that $X^d-1$ has at most $d$ roots. In a division ring this is wrong. In Hamilton's quaternions $\pm i,\pm j,\pm k$ have the square $-1$. So these six and $\pm1$ are roots of $X^4-1$, and that is more than four. There are even infinitely many: for each real $t$ the element $(i+tj)/\sqrt{1+t^2}$ has the square $-1$, since $ij+ji=0$. And there the eight elements $\pm1,\pm i,\pm j,\pm k$ form a group that is not cyclic.
:::

[^cyclic]: [Why are the units modulo a prime cyclic?](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime) The line that breaks is the one that puts a second root into $(X-i)(X+i)$. One may put in $j$ only if $j$ commutes with $i$.

::drills quaternions

## A field in the middle

We cannot use what we know about fields. But is there not a field inside $D$? Take the *centre* $Z$, the set of the elements that commute with all others. Sums, products and inverses of such elements also commute with everything. So $Z$ is a division ring in which $ab=ba$. It is a finite field. Let it have $q$ elements.

:::pause
How many elements can $D$ have then?
+++
$D$ is a vector space over $Z$. If $n$ is its dimension, then $D$ has $q^n$ elements.
:::

Let $n$ be the dimension of $D$ over $Z$. Then $D$ is a field exactly if $D=Z$, that is, if $n=1$. So the whole question is about *one number*: we want to exclude $n\ge2$.

Take an element $x$ that is not in $Z$. Let $C(x)$ be the set of the elements that commute with $x$. This is a division ring too, by the same reasons. It contains $Z$, and it contains $x$, but it is not all of $D$. So it has $q^d$ elements with $1<d<n$.

Which $d$ are possible? The nonzero elements of $C(x)$ form a subgroup of the nonzero elements of $D$. So $q^d-1$ divides $q^n-1$. We know the [greatest common divisor of such numbers][^gcd]. It is $q^g-1$ with $g=\gcd(d,n)$. If it is $q^d-1$, then $g=d$, and so *$d$ divides $n$*.

[^gcd]: [Which finite field lies in which?](/read/dev.fld.power.returning.steps-that-return)

:::pause
Now many dimensions $n$ are already impossible. Which ones?
+++
$n=2,3,5,7,\dots$, all primes. A prime has no divisor $d$ with $1<d<n$. So there can be no $x$ outside $Z$. The first dimension that needs work is $4$.
:::

::drills centre

## Counting by classes

We need one more tool, and it comes from groups. Let $G$ be the group of the $q^n-1$ nonzero elements of $D$. Two elements $x$ and $y$ are *conjugate* if $y=gxg^{-1}$ for some $g\in G$. This divides $G$ into classes. [The class of $x$][^class] has as many elements as $G$ has, divided by the number of those that commute with $x$:

$$\frac{q^n-1}{q^d-1} .$$

[^class]: Two elements $g,h$ give the same $gxg^{-1}=hxh^{-1}$ exactly if $h^{-1}g$ commutes with $x$. So each member of the class is counted as often as there are elements that commute with $x$. [What does a group learn by conjugating itself?](/read/dev.grp.actions.class-equation.conjugating-itself)

The $q-1$ elements of $Z$ other than $0$ are alone in their classes. All others lie in classes of such a size, with a divisor $d$ of $n$ and $1<d<n$. So

$$q^n-1=(q-1)+\sum\frac{q^n-1}{q^d-1},$$

with one summand for each class that has more than one element.

Is this possible? Try it for $q=2$ and $n=6$. There would be $64$ elements. Two of them are in the centre. The other $62$ would have to be used up by classes with $\frac{63}{3}=21$ or $\frac{63}{7}=9$ elements.

::live fld-finite/classes

:::pause
Can $62$ be written as a sum of numbers $21$ and $9$? Find one reason that does it without trying.
+++
Both $21$ and $9$ are multiples of $3$, and $62$ is not.
:::

:::pause
Do $n=4$ for every $q$. Which sizes are possible? What divides all of them, and does it divide the rest?
+++
Only $d=2$ is possible, with the size $\frac{q^4-1}{q^2-1}=q^2+1$. So all classes with more than one element have $q^2+1$ elements. This number also divides $q^4-1=(q^2+1)(q^2-1)$. So by the equation it divides $q-1$. But $q^2+1$ is larger than $q-1$, and $q-1$ is not $0$. This is impossible.
:::

So that is the pattern. *Find a number that divides all sizes and also $q^n-1$, but is too large to divide $q-1$.* For $n=4$ it was $q^2+1$. For $n=6$ the sizes are $\frac{q^6-1}{q^2-1}=q^4+q^2+1$ and $\frac{q^6-1}{q^3-1}=q^3+1$. Their common factor is $q^2-q+1$:

$$\begin{aligned}q^4+q^2+1&=(q^2-q+1)(q^2+q+1),\\q^3+1&=(q^2-q+1)(q+1) .\end{aligned}$$

For $q=2$ this is the $3$ that divides $21$ and $9$. For $q\ge2$ it is larger than $q-1$, since $q^2-q+1-(q-1)=(q-1)^2+1$. So $n=6$ is excluded too.

And for $n=12$, or $n=60$? Where do the numbers $q^2+1$ and $q^2-q+1$ come from?

## The factor that nobody else has

Write $X$ for $q$. We look for a factor of $X^n-1$ that also stays in $\frac{X^n-1}{X^d-1}$, for each divisor $d<n$ of $n$. So we must not lose it when we divide by $X^d-1$.

Over the complex numbers the factors are in full view. The roots of $X^n-1$ are the $n$ [corners of a regular polygon][^circle] on the unit circle. Dividing by $X^d-1$ takes away those corners $\zeta$ with $\zeta^d=1$.

[^circle]: ![circle]
  The six solutions of $z^6=1$. The two dark ones have the order $6$. They are never taken away. The point $q=2$ lies outside. Its distance from each corner except $1$ is greater than $q-1$.

:::pause
Which corners survive, whichever divisor $d<n$ of $n$ one takes?
+++
Those with $\zeta^n=1$ but $\zeta^d\ne1$ for each divisor $d<n$. These are the $\zeta$ whose powers are *all* the corners. One says that $\zeta$ has the order $n$.
:::

So collect them:

$$\Phi_n=\prod_{\zeta\text{ of order }n}(X-\zeta) .$$

These are the *cyclotomic polynomials*. For $n=4$ the factors belong to $i$ and $-i$, and $\Phi_4=X^2+1$. For $n=6$ the numbers are $\frac{1\pm\sqrt{-3}}2$, with the sum $1$ and the product $1$. So $\Phi_6=X^2-X+1$. There are our two factors.

Each solution of $z^n=1$ has some order $e$, and $e$ divides $n$. So we can sort the corners by their orders:

:::atom ring.witt.product | Sort the corners
For each $n\ge1$ the polynomial $X^n-1$ is the product of the $\Phi_e$, where $e$ runs through the divisors of $n$.
:::

But we want to divide *whole numbers*, that is, integers. They may be negative. For this the complex numbers $\zeta$ must disappear. In $\Phi_4$ and $\Phi_6$ they did. They always do:

:::atom ring.witt.integral | Whole coefficients
All coefficients of $\Phi_n$ are whole numbers.
:::

:::pause
Prove it by induction. Suppose that it is true for all $\Phi_e$ with $e<n$. How can one calculate $\Phi_n$ from them, and why do no fractions appear?
+++
Let $Q$ be the product of the $\Phi_e$ over the divisors $e<n$ of $n$. It has whole coefficients and the leading coefficient $1$. And $X^n-1=Q\Phi_n$. So one finds $\Phi_n$ by dividing $X^n-1$ by $Q$. As the leading coefficient of $Q$ is $1$, no step of this division makes a fraction. And the result of a division is unique, whether one calculates with whole or with complex numbers. The induction begins with $\Phi_1=X-1$.
:::

Now let $d<n$ be a divisor of $n$. The factors of $X^d-1$ are the $\Phi_e$ with $e$ dividing $d$, and $\Phi_n$ is not among them. So

$$\frac{X^n-1}{X^d-1}=\Phi_n\cdot(\text{other }\Phi_e) ,$$

and all these polynomials have whole coefficients. Put $X=q$. So the whole number $\Phi_n(q)$ divides $\frac{q^n-1}{q^d-1}$, for each divisor $d<n$. It also divides $q^n-1$.

::drills factor

## Too large to divide

Return to the equation

$$q^n-1=(q-1)+\sum\frac{q^n-1}{q^d-1} .$$

The number $\Phi_n(q)$ divides the left side and each term of the sum. So it divides $q-1$.

:::pause
Let $n\ge2$. Show that $\Phi_n(q)$ has an absolute value larger than $q-1$. Look at the point $q$ and at the unit circle.
+++
$|\Phi_n(q)|$ is the product of the distances $|q-\zeta|$, where $\zeta$ runs through the numbers of order $n$. There is at least one, the first corner after $1$: its powers go round through all $n$ corners. And $1$ is not of order $n$, as it has the order $1$ and $n\ge2$. The point of the unit circle that is nearest to $q$ is $1$, at the distance $q-1$. All others are farther away. So each distance is larger than $q-1$, and $q-1\ge1$. So the product is larger than $q-1$ too.
:::

A whole number whose absolute value is larger than $q-1$ does not divide $q-1$, because $q-1$ is not $0$. So $n\ge2$ is impossible. We have $n=1$ and $D=Z$.

:::atom ring.witt.wedderburn | Finite division rings commute
Every finite division ring is a field: if in a finite ring with $1\ne0$ every element except $0$ has an inverse, then $ab=ba$ for all elements.
:::

This is *Wedderburn's little theorem*. Joseph Wedderburn proved it in 1905. The proof with the unit circle is due to Ernst Witt.

Look back at the way. The question was about a system in which $ab$ and $ba$ may differ. It became a question about a sum of whole numbers, and it was decided by *a distance in the plane*.

:::pause
Where was it used that $D$ is finite? What happens at these places for Hamilton's quaternions?
+++
At every count. Hamilton's quaternions have the centre $\mathbb{R}$ and the dimension $4$ over it. The element $i$ commutes with the $x+yi$, which have the dimension $2$. So $n=4$ and $d=2$ do occur. But the classes cannot be counted. Each class outside the centre has [infinitely many elements][^infinite], there are infinitely many classes, and there is no equation of whole numbers.
:::

[^infinite]: Let $x$ be outside the centre. Then one of $i,j,k$ does not commute with $x$. Call it $u$. For real $s\ne t$ we have $(1+su)^{-1}(1+tu)=\frac{1+st+(t-s)u}{1+s^2}$, and this does not commute with $x$. So $1+su$ and $1+tu$ give different conjugates of $x$. And the elements $ri$ with real $r>0$ lie in different classes. For $(ri)^2=-r^2$ is in the centre, so all conjugates of $ri$ have the same square.

::drills whole

:::recall guess
This was what you believed at the beginning. At which point of the proof did you see that it must be so?
:::

:::write whole-proof proof | Every finite division ring is a field, with nothing in front of you
Let $D$ be a finite division ring with the centre $Z$, let $Z$ have $q$ elements and $D$ have $q^n$. Prove that $n=1$.

You may use: for $x\notin Z$ the elements that commute with $x$ are $q^d$ many, where $d$ divides $n$ and $d<n$. The polynomials $\Phi_e$ have whole coefficients, and $X^m-1=\prod_{e\mid m}\Phi_e$ for every $m\ge1$.
+++ hint
Count the nonzero elements by conjugacy classes, and keep the $q-1$ in the centre apart. Which factor of $q^n-1$ divides the size of every other class?
+++ hint
How far is $q$ from a point of the unit circle?
+++
Suppose $n\ge2$. The nonzero elements of $D$ form a group with $q^n-1$ elements. The class of $x$ has $\frac{q^n-1}{q^d-1}$ elements, if $q^d-1$ nonzero elements commute with $x$. The $q-1$ nonzero elements of $Z$ form classes with one element. So
$$q^n-1=(q-1)+\sum_i\frac{q^n-1}{q^{d_i}-1}$$
with divisors $d_i<n$ of $n$.

For a divisor $d<n$ of $n$, every divisor of $d$ divides $n$ and is different from $n$. So $X^n-1=(X^d-1)\,\Phi_n\,R$, where $R$ is the product of the $\Phi_e$ with $e\mid n$, $e\nmid d$, $e\ne n$. All these polynomials have whole coefficients. With $X=q$ we see that $\Phi_n(q)$ divides $\frac{q^n-1}{q^d-1}$. It also divides $q^n-1$. So it divides $q-1$.

But $|\Phi_n(q)|=\prod|q-\zeta|$ over the complex numbers $\zeta$ of order $n$. There is at least one, $e^{2\pi i/n}$. For such a $\zeta$ we have $|\zeta|=1$ and $\zeta\ne1$, so its real part is less than $1$, and $|q-\zeta|\ge q-\operatorname{Re}\zeta>q-1\ge1$. So $|\Phi_n(q)|>q-1>0$, and $\Phi_n(q)$ cannot divide $q-1$. This is a contradiction, and $n=1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a finite ring one can divide by everything except $0$ only if $ab=ba$ for all elements. There are finite rings of quaternions, but in each of them some elements other than $0$ have no inverse.
- The centre of a finite division ring is a field, say with $q$ elements. The whole ring, and the ring of the elements that commute with a given one, are vector spaces over it. So their sizes are powers of $q$. This turns the structure into arithmetic.
- $\Phi_n$ is the part of $X^n-1$ that no $X^d-1$ with a smaller $d$ contains. So $\Phi_n(q)$ divides the size of each class that has more than one element.
- To exclude an equation of whole numbers, look for a number that divides all terms but one, if that one is not $0$ and has a smaller absolute value.
:::

## Problems

::problem x.fld.power.cyclic-again

::problem x.fld.power.small-dimensions

:::write what-they-are proof | What the quaternions modulo $p$ are
Let $p$ be an odd prime, and let $H$ be the ring of the quaternions $a+bi+cj+dk$ with coefficients in $\mathbb{F}_p$. Choose $y,z\in\mathbb{F}_p$ with $y^2+z^2=-1$.

(a) Consider the matrices
$$I=\begin{pmatrix}0&-1\\1&0\end{pmatrix},\qquad J=\begin{pmatrix}y&z\\z&-y\end{pmatrix}$$
over $\mathbb{F}_p$. Show that $I^2=J^2=-1$ and $IJ=-JI$.

(b) Show that $H$ is isomorphic to the ring of all $2\times2$ matrices over $\mathbb{F}_p$.

(c) How many elements of $H$ have an inverse?
+++ hint
For (b), show that $1,I,J,IJ$ are linearly independent. How many matrices are there?
+++
(a) $I^2=\begin{pmatrix}-1&0\\0&-1\end{pmatrix}$. In $J^2$ the entries on the diagonal are $y^2+z^2=-1$, and the others are $yz-zy=0$. Further $IJ=\begin{pmatrix}-z&y\\y&z\end{pmatrix}$ and $JI=\begin{pmatrix}z&-y\\-y&-z\end{pmatrix}=-IJ$.

(b) Let $h:H\to M_2(\mathbb{F}_p)$ be the linear map with $1\mapsto1$, $i\mapsto I$, $j\mapsto J$, $k\mapsto IJ$. By (a) the images satisfy the rules $I^2=J^2=-1$, $IJ=-JI$, from which all products of $i,j,k$ follow. For example $k^2=ijij=-i^2j^2=-1$. So $h$ respects products. Suppose $a+bI+cJ+dIJ=0$. The two entries off the diagonal are $-b+cz+dy$ and $b+cz+dy$. Both are $0$, so $2b=0$, and $b=0$, because $p$ is odd. The two on the diagonal are $a+cy-dz$ and $a-cy+dz$, so $2a=0$ and $a=0$. There remain $cz+dy=0$ and $cy-dz=0$. Multiply the first by $z$, the second by $y$ and add: $c(z^2+y^2)=0$, so $c=0$. In the same way $d(y^2+z^2)=0$ and $d=0$. So $h$ is injective. Both rings have $p^4$ elements. So $h$ is bijective, an isomorphism.

(c) As many as there are invertible $2\times2$ matrices. The first column can be any of the $p^2-1$ columns other than $0$, and the second any that is not a multiple of the first, so $p^2-p$. This gives $(p^2-1)(p^2-p)$. For $p=3$ there are $48$ of the $81$.
:::

:::write primes proof | Primes in a progression
Let $n\ge2$ be a whole number.

(a) Let $a$ be a whole number and $\ell$ a prime that divides $\Phi_n(a)$ but not $n$. Show that $n$ is the least $e\ge1$ with $a^e\equiv1$ modulo $\ell$, and that $\ell\equiv1$ modulo $n$.

(b) Show that there are infinitely many primes $\ell$ with $\ell\equiv1$ modulo $n$.
+++ hint
In (a), if a smaller $e$ would do, then $a$ is a root of $X^n-1$ modulo $\ell$ twice.
+++ hint
In (b), let $a$ be a multiple of $n$ and of all primes that you know already. What is $\Phi_n(a)$ modulo $a$?
+++
(a) $\Phi_n(a)$ divides $a^n-1$. So $a^n\equiv1$ modulo $\ell$, and $\ell$ does not divide $a$. Let $e$ be the least number $\ge1$ with $a^e\equiv1$. Then $e$ divides $n$. Suppose $e<n$. Then $X^n-1=(X^e-1)\,\Phi_n\,R$ with a polynomial $R$ with whole coefficients. Modulo $\ell$ the element $a$ is a root of $X^e-1$ and of $\Phi_n$. So it is a multiple root of $X^n-1$, and therefore a root of the derivative $nX^{n-1}$. But $na^{n-1}\not\equiv0$, since $\ell$ divides neither $n$ nor $a$. This is a contradiction, so $e=n$. By Fermat $a^{\ell-1}\equiv1$, so $n$ divides $\ell-1$.

(b) Let $\ell_1,\dots,\ell_r$ be primes that are $1$ modulo $n$, perhaps none. Put $a=n\ell_1\cdots\ell_r\ge2$. As in the text $|\Phi_n(a)|>a-1\ge1$. So some prime $\ell$ divides $\Phi_n(a)$. The constant term of $\Phi_n$ is $1$ or $-1$, because it divides the constant term $-1$ of $X^n-1$ in whole numbers. So $\Phi_n(a)\equiv\pm1$ modulo $a$, and $\ell$ does not divide $a$. So $\ell$ does not divide $n$ and is none of the $\ell_i$. By (a) $\ell\equiv1$ modulo $n$. So to any finite list one can find another one.
:::
