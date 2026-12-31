---
id: dev.ana.complex.fundamental-algebra.unseen-roots
title: Why does one square root pay for all real equations?
status: draft
commission: the reading "one-square-root-for-all" of the inquiry "adjoin" in docs/proposals/levels
mathematics: dev.ana.complex.fundamental-algebra.unseen-roots/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: ring.splitting.one, capability: apply}
  - {atom: fld.symmetry.torsor, capability: apply}
  - {atom: ana.cont.odd-degree, capability: apply}
---

The polynomial $X^4+X+1$ has no real root. [Its values are all positive][^positive].

[^positive]: For $x\ge-1$ neither $x^4$ nor $x+1$ is negative, and they are not both $0$. For $x<-1$ we have $x^4>|x|=-x$, so $x^4+x+1>1$.

Suppose nevertheless that there are four roots *somewhere*, and nobody tells you where. From four roots one can form six pairs. Let $y$ be the sum of the two roots in one pair. It is not hard to find an equation for $y$, and you will find it in a moment:

$$y^6-4y^2-1=0 .$$

For $y=0$ the left side is $-1$, and for $y=2$ it is $47$. So this equation has a *real* solution between $0$ and $2$. It is [the only positive one][^one], and it is about $1.4543$.

[^one]: The equation says $y^2(y^2-2)(y^2+2)=1$. For $0<y\le\sqrt2$ the left side is not positive. For $y>\sqrt2$ all three factors are positive and grow with $y$, so the value $1$ is taken only once. At $y=1.454272$ the left side is still smaller than $1$, and at $y=1.454273$ it is larger.

So two roots that nobody has ever seen could have a sum that you know. Is this enough to catch them?

:::write guess line
Would you allow somebody to calculate in this way with roots of which nobody knows whether they exist? Say yes or no, and why.
:::

## Catching two roots

Let the four roots be put into two pairs. Then $X^4+X+1$ is the product of two polynomials of degree $2$, one for each pair. The coefficient of $X^3$ is $0$, so the sum of all four roots is $0$. If the first pair has the sum $y$, the second has the sum $-y$. Let $u$ and $v$ be the products of the two pairs. So

$$X^4+X+1=(X^2-yX+u)(X^2+yX+v) .$$

:::pause
Compare the coefficients. Which three equations do you get for $y,u,v$? Remove $u$ and $v$ from them.
+++
The coefficient of $X^2$ gives $u+v-y^2=0$, the one of $X$ gives $yu-yv=1$, and the last one gives $uv=1$. So

$$u+v=y^2,\qquad u-v=\frac1y,\qquad uv=1 .$$

Now $4uv=(u+v)^2-(u-v)^2$, so $4=y^4-\frac1{y^2}$. Multiplied by $y^2$ this is $y^6-4y^2-1=0$.
:::

Now forget the roots, and read the calculation backwards. Take the positive solution $y\approx1.4543$ of $y^6-4y^2-1=0$, which we know. Put

$$u=\frac12\Bigl(y^2+\frac1y\Bigr)\approx1.4013,\qquad v=\frac12\Bigl(y^2-\frac1y\Bigr)\approx0.7136 .$$

Then the three equations are true. So the factorisation above is true, with real numbers $y,u,v$. This we can check without believing in anything. Each factor has degree $2$, and its roots need only a square root. So the [four roots are complex numbers][^plane].

[^plane]: ![plane]
  The four roots, and as small rings the middles of the six pairs. Two of the middles lie on the real line and not at $0$. They are $\pm\frac y2$.

The roots have led us to their sum before we knew whether there are any. When it was found, we no longer needed them.

::live fld-adjoin/quartic

::drills catch

## Is it allowed?

In 1799 the young Gauss objected to several proofs of older mathematicians. They calculated with roots of an arbitrary equation, as if there were such things, and concluded that these must be complex numbers. But who says that there are any?

Today there is an answer. For every nonconstant polynomial $f$ over a field $K$ [there is an extension field][^exists] in which $f$ has all its roots, that is, over which it is a product of factors of degree $1$. It may be $K$ itself. It is made for this purpose, by imposing equations. We know nothing about its elements except how to calculate with them. In particular nobody claims that they are complex numbers. But they exist, and we may calculate with them.

[^exists]: One divides $f$ by its leading coefficient, takes the ring in which the roots of $f$ are imposed, and divides by a maximal ideal. [What do all the roots cost together?](/read/dev.fld.adjoin.all-roots.numberings-that-obey)

So the plan of the old proofs is sound. Let us see whether it works for every real polynomial.

## The sum alone is not enough

For $X^4+X+1$ a real sum $y$ made the products $u$ and $v$ real as well. Is this always so? Two roots $x_1,x_2$ satisfy the equation

$$X^2-(x_1+x_2)X+x_1x_2=0 .$$

If one knows the sum *and* the product, a square root gives the two roots. The sum alone need not determine them.

:::pause no
Two roots of a real polynomial have a real sum. Must their product be real? Try $X^4+4=(X^2-2X+2)(X^2+2X+2)$, which has the roots $1+i$, $1-i$, $-1+i$ and $-1-i$.
+++
No. The roots $1+i$ and $-1-i$ have the sum $0$, and their product is $-(1+i)^2=-2i$. In the calculation for $X^4+X+1$ we divided by $y$. For $y=0$ this is not possible, and then the sum tells nothing about $u-v$.
:::

One could look for a better pair. But in a polynomial of high degree it is hard to say which pair is a good one. There is a trick that finds a good pair without looking for it.

Do not ask for the sum alone. Ask for a mixture of the sum and the product,

$$x_j+x_k+t\,x_jx_k ,$$

with an integer $t$ that we choose. Suppose we know for some reason that for *each* $t$ there is a pair whose mixture is a complex number. The pair may depend on $t$. But there are infinitely many numbers $t$, and only [finitely many pairs][^pairs].

[^pairs]: *More questions than answers.* If infinitely many questions have finitely many possible answers, two of them have the same answer. We need no more than two.

:::pause
So one pair serves two different numbers $t$ and $t'$. What follows for this pair?
+++
$x_j+x_k+t\,x_jx_k$ and $x_j+x_k+t'\,x_jx_k$ are both complex numbers. Their difference is $(t-t')\,x_jx_k$. We may divide by $t-t'\ne0$, so the product $x_jx_k$ is complex. Then the sum $x_j+x_k$ is complex too. So $x_j$ and $x_k$ are the roots of an equation of degree $2$ with complex coefficients, and such an equation is solved by a square root.
:::

But why should there be such a pair for a given $t$? Let $f$ be a real polynomial of positive degree $d$, and let $x_1,\dots,x_d$ be the list of its roots, each as often as it occurs. A *pair* is a choice of two different places $j<k$ in this list, even if the same number stands in both. The mixtures of all pairs are the roots of the polynomial

$$g_t=\prod_{j<k}\bigl(X-(x_j+x_k+t\,x_jx_k)\bigr) .$$

If we knew that *this* polynomial has a complex root, we should be done. So the question about $f$ has become a question about $g_t$. Is this progress? For degree $4$ the new polynomial has degree $6$. For degree $6$ it has degree $15$. It gets worse.

## It gets better

A real polynomial of [odd degree has a real root][^odd]. For large $x$ it has the sign of its first term, and for large negative $x$ the other sign, and in between it cannot skip the value $0$. So odd degrees cause no trouble at all, however large they are. What matters is *how often the degree can be divided by $2$*.

[^odd]: This is where the real numbers come in, by the theorem on intermediate values. [Real polynomials of odd degree](/atom/ana.cont.odd-degree)

Let the degree $d$ of $f$ be even. The list of roots has $d$ places, so there are $\frac{d(d-1)}2$ pairs. The factor $d-1$ is odd. So [this number contains the factor $2$ one time less][^stairs] than $d$ does.

[^stairs]: ![stairs]
  Three staircases. Each step leads from $d$ to $\frac{d(d-1)}2$. The height is the number of factors $2$. From an even $d\ge4$ the degree grows, but every staircase ends on the ground.

From $4$ we come to $6$ and then to $15$, and $15$ is odd. From $8$ we come to $28$, to $378$ and to $71253$. The degrees become enormous, but after finitely many steps one of them is odd. Nobody has to write down these polynomials. It is enough that they exist.

::drills stairs

One thing is missing. Real numbers entered through polynomials with *real* coefficients. Does $g_t$ have real coefficients?

Let $L$ be a field that is generated over $\mathbb{R}$ by all roots of $f$ and an $i$ with $i^2=-1$. So $\mathbb{C}=\mathbb{R}(i)$ lies in $L$, and $L$ is a splitting field over $\mathbb{R}$ of $(X^2+1)f$.

:::pause
What does an automorphism of $L$ over $\mathbb{R}$ do to the roots $x_1,\dots,x_d$ of $f$? What does it do to the pairs, and to the coefficients of $g_t$?
+++
It sends roots of $f$ to roots of $f$, each with its multiplicity, and only changes the order of the list. So it also permutes the pairs and the factors of $g_t$. The product $g_t$ remains the same. So its coefficients are fixed by every automorphism of $L$ over $\mathbb{R}$. As $L$ is a splitting field, and the characteristic is $0$, [only real numbers are fixed by all of them](/read/dev.fld.symmetry.torsor.as-many-as-the-degree).
:::

Now everything is there.

:::atom ana.complex.fundamental-algebra | Real polynomials
Every polynomial with real coefficients that is not constant has a root in $\mathbb{C}$.
:::

*Proof.* We may take $f$ monic. Let $d=2^mu$ with an odd $u$. We use [induction on $m$][^induction], for all real polynomials at once. If $m=0$, the degree is odd, and there is a real root.

[^induction]: Not on the degree, which grows for every even $d\ge4$. The induction runs on the exponent of $2$, which becomes smaller in every step.

Let $m\ge1$. For each integer $t$ the polynomial $g_t$ is real, and its degree is $2^{m-1}u(d-1)$, where $u(d-1)$ is odd. By induction $g_t$ has a root in $\mathbb{C}$. This root is one of the mixtures. So for each $t$ there is a pair with $x_j+x_k+t\,x_jx_k\in\mathbb{C}$. One pair serves two different $t$. So its sum and its product lie in $\mathbb{C}$, and $x_j$ is a root of $X^2-(x_j+x_k)X+x_jx_k$. This polynomial splits over $\mathbb{C}$, so $x_j\in\mathbb{C}$. $\blacksquare$

The last step uses that every complex number has [a complex square root][^sqrt].

[^sqrt]: For $a+bi$ let $s=\sqrt{a^2+b^2}$. As $s\ge|a|$, there are real $p,q\ge0$ with $p^2=\frac{s+a}2$ and $q^2=\frac{s-a}2$. Then $p^2-q^2=a$ and $(2pq)^2=b^2$. So $(p+qi)^2$ or $(p-qi)^2$ is $a+bi$. Only square roots of positive real numbers are needed.

## Complex coefficients

We began with the real numbers and bought one number, $i$. It was meant for one equation, $X^2+1=0$. Now it has paid for all real equations. But with $i$ came new equations, with complex coefficients. Do we have to go on buying?

Let $p$ be a polynomial over $\mathbb{C}$, and let $\bar p$ be the polynomial with the conjugate coefficients. The product $p\,\bar p$ is its own conjugate, so its coefficients are real. If $p$ is not constant, the product has a complex root $z$. If $p(z)=0$, we are done. Otherwise $\bar p(z)=0$, and conjugating this equation gives $p(\bar z)=0$.

:::atom ana.complex.fundamental-algebra | The fundamental theorem of algebra
Every nonconstant polynomial with complex coefficients has a complex root.
:::

Take $w=z$ if $p(z)=0$, and $w=\bar z$ otherwise. Then $p(w)=0$, as we have just seen. Split off the factor $X-w$, and go on with what is left as long as it is not constant. So every nonconstant complex polynomial is a product of factors of degree $1$ over $\mathbb{C}$. So all nonconstant real polynomials split over one field of degree $2$ over $\mathbb{R}$. In this sense their roots cost $2$ together.

:::note
*Several proofs.* Most proofs of this theorem come from analysis: they look for the place where $|p(z)|$ is smallest, or count how often a curve goes around $0$. The one told here goes back to Laplace. It uses as little about the real numbers as possible. [All proofs](/atom/ana.complex.fundamental-algebra)
:::

## Why not for the rational numbers?

What did the proof use? Everything was calculation, symmetry and counting, except for two facts:

- a real polynomial of odd degree has a real root;
- a positive real number has a real square root.

For the rational numbers both are false. The polynomial $X^3-2$ has no rational root, and $2$ has no rational square root. So the proof breaks. But could the result still be true, with some other field of finite degree in the place of $\mathbb{C}$? No.

:::atom fld.adjoin.never-finite | No finite price over the rational numbers
Let $E$ be an extension of $\mathbb{Q}$ of finite degree. Then some nonconstant rational polynomial has no root in $E$.
:::

Let $n$ be larger than $[E:\mathbb{Q}]$. The polynomial $X^n-2$ is [irreducible over $\mathbb{Q}$][^eisenstein]. A root of it generates a field of degree $n$, and this does not fit into $E$. So the real numbers are a very special field: they are almost complete in the sense of algebra, and lack a single square root.

[^eisenstein]: This is true for every $n\ge1$. The prime $2$ divides all coefficients except the first, and $4$ does not divide the last. By [the criterion of Eisenstein](/atom/ring.reduction.eisenstein), $X^n-2$ is no product of two polynomials of smaller degree over $\mathbb{Z}$. By [the lemma of Gauss](/atom/ring.content.fraction-degree) it is then irreducible over $\mathbb{Q}$.

::drills needs

:::recall guess
Would you give the same answer now?
:::

:::write whole-proof proof | The descent, with nothing in front of you
You may use: a real polynomial of odd degree has a real root; every polynomial of degree $2$ over $\mathbb{C}$ splits over $\mathbb{C}$; for every nonconstant real polynomial $f$ there is a splitting field $L\supseteq\mathbb{C}$ of $(X^2+1)f$ over $\mathbb{R}$, and only the real numbers are fixed by all automorphisms of $L$ over $\mathbb{R}$. Prove that every nonconstant real polynomial has a complex root.
+++ hint
Which number becomes smaller if one passes from the roots to the pairs of roots?
+++ hint
You need the sum and the product of two roots. Ask for a mixture, and ask often.
+++
Let $f$ be monic of degree $d=2^mu$ with odd $u$. We use induction on $m$. For $m=0$ the degree is odd, and $f$ has a real root.

Let $m\ge1$, and let the statement be true for all real polynomials whose degree contains the factor $2$ exactly $m-1$ times. Let $x_1,\dots,x_d$ be the roots of $f$ in $L$, each as often as it occurs. For an integer $t$ let $g_t$ be the product of the factors $X-(x_j+x_k+t\,x_jx_k)$ over all pairs $j<k$. An automorphism of $L$ over $\mathbb{R}$ permutes the list of the roots, and so the factors of $g_t$. So it fixes the coefficients of $g_t$, which are therefore real. The degree of $g_t$ is $\frac{d(d-1)}2=2^{m-1}u(d-1)$, and $u(d-1)$ is odd, since $d$ is even. By induction $g_t$ has a root in $\mathbb{C}$. In the field $L$ the only roots of $g_t$ are the $x_j+x_k+t\,x_jx_k$. So one of these lies in $\mathbb{C}$.

This holds for every integer $t$. There are only finitely many pairs, so there are a pair $j<k$ and integers $t\ne t'$ with $x_j+x_k+t\,x_jx_k\in\mathbb{C}$ and $x_j+x_k+t'\,x_jx_k\in\mathbb{C}$. The difference is $(t-t')x_jx_k$, so $x_jx_k\in\mathbb{C}$, and then $x_j+x_k\in\mathbb{C}$. So $X^2-(x_j+x_k)X+x_jx_k=(X-x_j)(X-x_k)$ has coefficients in $\mathbb{C}$. It splits over $\mathbb{C}$, and so $x_j\in\mathbb{C}$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- You may calculate with roots before you know where they lie, because there is a field that has them.
- If you cannot find a thing, ask for a symmetric combination of several such things. It sometimes satisfies an equation that is easier in some respect.
- Look for the number that becomes smaller, even if other numbers grow. This is the number for the induction.
- To know two quantities, ask for a mixture of them, with infinitely many weights. If there are finitely many candidates, one of them answers twice.
- When a proof is finished, list what it has used. Here this shows what is special about the real numbers.
:::

## Problems

::problem x.fld.adjoin.real-factors

:::write ordered proof | Another field with the same luck
Let $M$ be the field of all real numbers that are algebraic over $\mathbb{Q}$.

(a) Show that a positive element of $M$ has a square root in $M$, and that every polynomial of odd degree over $M$ has a root in $M$.

(b) Conclude that every nonconstant polynomial over $M(i)$ has a root in $M(i)$. Which sentences of the proof have to be read again?

(c) Show that $[M:\mathbb{Q}]$ is infinite. Why is this no contradiction to the statement that $M$ lacks only one square root?
+++ hint
In (a), the root exists as a real number. Why does it lie in $M$?
+++
(a) Let $w\in M$ be positive, and let $r$ be its real square root. Then $r$ is algebraic over $\mathbb{Q}(w)$, and $w$ is algebraic over $\mathbb{Q}$. So $r$ is [algebraic over $\mathbb{Q}$](/read/dev.fld.extensions.algebraic-elements.sum-of-two-roots), and $r\in M$. A polynomial of odd degree over $M$ has a real root $r$. It is algebraic over the field generated by the coefficients, and these are algebraic over $\mathbb{Q}$. So again $r\in M$.

(b) The proof uses about $\mathbb{R}$ only that it is a field with an order, in which positive elements have square roots and polynomials of odd degree have roots. The square root of $a+bi$ needs $s=\sqrt{a^2+b^2}$, $\sqrt{\frac{s+a}2}$ and $\sqrt{\frac{s-a}2}$, all square roots of elements of $M$ that are not negative. The roots of $f$ lie in a splitting field $L$ of $(X^2+1)f$ over $M$, which has characteristic $0$, so again only the elements of $M$ are fixed by all automorphisms of $L$ over $M$. Then the induction goes through with $M$ and $M(i)$ in the place of $\mathbb{R}$ and $\mathbb{C}$. The step from $M$ to $M(i)$, with $p\,\bar p$, uses only the conjugation of $M(i)$.

(c) For every $n\ge1$ the real number $\sqrt[n]2$ lies in $M$ and has degree $n$ over $\mathbb{Q}$. If $[M:\mathbb{Q}]$ were finite, it would be at least $n$ for every $n$, which is impossible. So over $\mathbb{Q}$ the field $M(i)$ is not cheap at all. Only the last step, from $M$ to $M(i)$, costs $2$.
:::

:::write quadratics proof | How many real factorisations?
Let $f$ be a real monic polynomial of degree $4$ with four different complex roots.

(a) In how many ways can $f$ be written as a product of two real monic polynomials of degree $2$, if the order does not matter? Distinguish the cases of $0$, $2$ and $4$ real roots.

In (b) and (c) roots may be repeated. List them as often as they occur, and let "two of the roots" be two different places in the list.

(b) Show that for a polynomial $X^4+qX+r$ with real $q\ne0$ and $r$, a real number $y\neq 0$ is the sum of two of the roots with a real product if and only if $y^6-4ry^2-q^2=0$.

(c) How many real solutions $y$ has the equation in (b), if $X^4+qX+r$ has no real root?
+++ hint
A real factor of degree $2$ contains with a root also its conjugate.
+++
(a) A factorisation into two monic factors of degree $2$ is a division of the four roots into two pairs. The factors are real exactly if each pair is carried to itself by conjugation. The roots that are not real come in conjugate pairs. With no real root, each root must be together with its conjugate: one way. With two real roots, the other two are conjugate and must be together, so the real ones are together: one way. With four real roots, every division is allowed, and there are three.

(b) Let $x_1,x_2$ be two roots with the sum $y\ne0$ and the product $u$, both real, and let $v$ be the product of the two others. Their sum is $-y$. So $X^4+qX+r=(X^2-yX+u)(X^2+yX+v)$. Comparing coefficients gives $u+v=y^2$, $y(u-v)=q$ and $uv=r$. So $4r=(u+v)^2-(u-v)^2=y^4-\frac{q^2}{y^2}$, which is the equation. Conversely let $y$ be a real solution. As $q\ne0$, $y\ne0$. Put $u=\frac12(y^2+\frac qy)$ and $v=\frac12(y^2-\frac qy)$. The three equations are true, so $f$ has the factor $X^2-yX+u$, and its two roots have the sum $y$ and the real product $u$.

(c) Two. By (b) the real solutions $y$ are the sums of the pairs that belong to a real factor $X^2-yX+u$. Without real roots, a real factor of degree $2$ belongs to a root and its conjugate. Let the roots be $z,\bar z,w,\bar w$. The factors are $(X-z)(X-\bar z)$ and $(X-w)(X-\bar w)$, with the sums $y$ and $-y$. These are different, as $y\ne0$. If two of the four roots were equal, then $w$ would be $z$ or $\bar z$, and both sums would be equal, so $y=-y=0$, which is excluded by $q\ne0$. So there are exactly two solutions, $y$ and $-y$.
:::
