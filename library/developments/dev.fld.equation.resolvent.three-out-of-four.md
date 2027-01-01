---
id: dev.fld.equation.resolvent.three-out-of-four
title: What does an expression in the roots tell about the group?
status: draft
commission: the reading "what-one-expression-asks" of the inquiry "group-of-equation" in docs/proposals/levels
mathematics: dev.fld.equation.resolvent.three-out-of-four/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.equation.values, capability: apply}
  - {atom: fld.inverse-galois.discriminant, capability: apply}
  - {atom: fld.galois.equivalent, capability: apply}
---

The equation $x^4+8x+12=0$ has four complex roots, and [none of them is real][^notreal]. Divide the four roots into two pairs. Multiply the two numbers of each pair, and add the two products. There are three ways to do this, and one gets three numbers. Rounded to three decimal places they are

$$7.518,\qquad-1.389,\qquad-6.128 .$$

[^notreal]: The derivative $4x^3+8$ is $0$ at only one real number, $x=-\sqrt[3]2$. There the function takes its smallest value, $12-6\sqrt[3]2>0$. In particular the four roots are different, for a multiple root would be a root of $4x^3+8$ too. From $x^3=-2$ one gets $x^4+8x+12=6x+12$, and this is $0$ only for $x=-2$, whose cube is $-8$.

All three are real. And exactly they are

$$8\cos20°,\qquad8\cos100°,\qquad8\cos140° .$$

There is no angle in the equation.

:::write guess line
Where could the angle come from? And what do these three numbers say about the four roots? Write down whatever occurs to you.
:::

## Three things made from four

Name the roots $\alpha_1,\dots,\alpha_4$. The three numbers are

$$\begin{aligned}\beta_1&=\alpha_1\alpha_2+\alpha_3\alpha_4,\\\beta_2&=\alpha_1\alpha_3+\alpha_2\alpha_4,\\\beta_3&=\alpha_1\alpha_4+\alpha_2\alpha_3 .\end{aligned}$$

If one exchanges the names of the roots in any way, one gets the same three numbers, at most in another order. So [one can find an equation for them][^values]. Its coefficients are symmetric expressions in the $\alpha_i$. Here the elementary symmetric values are $s_1=0$, $s_2=0$, $s_3=-8$ and $s_4=12$.

[^values]: [What can one know about the roots of an equation without finding them?](/read/dev.fld.equation.symmetric.whole-sums) If the permutations of the letters only change the order of a list of polynomials, the polynomial with their values as roots is known.

:::pause
The sum $\beta_1+\beta_2+\beta_3$ is easy. Which elementary symmetric value is it? And what is $\beta_1\beta_2+\beta_1\beta_3+\beta_2\beta_3$, if you know that it is [$s_1s_3-4s_4$][^second]?
+++
The sum contains each product of two different roots once. So it is $s_2=0$. The second number is $0-48=-48$.
:::

[^second]: Multiply out $s_1s_3$. Each term is a root times a product of three different roots. If the root is not among the three, the term is $s_4$, and this happens four times. The other terms are the $12$ products $\alpha_i^2\alpha_j\alpha_k$ with $i,j,k$ different and $j<k$. And these are exactly the terms of $\beta_1\beta_2+\beta_1\beta_3+\beta_2\beta_3$.

The product $\beta_1\beta_2\beta_3$ is [$s_3^2+s_1^2s_4-4s_2s_4$][^third] $=64$. So the three numbers are the roots of

$$y^3-48y-64 .$$

[^third]: Of the eight terms of the product, four are $\alpha_i^2$ times $s_4$, for example $\alpha_1\alpha_2\cdot\alpha_1\alpha_3\cdot\alpha_1\alpha_4$. The other four are squares of products of three different roots, for example $\alpha_1\alpha_2\cdot\alpha_1\alpha_3\cdot\alpha_2\alpha_3$. The sum of the $\alpha_i^2$ is $s_1^2-2s_2$. The sum of the four squares is $s_3^2-2s_2s_4$. Together this is $s_4(s_1^2-2s_2)+s_3^2-2s_2s_4$.

Now the angle appears. Put $y=8\cos\theta$. As $4\cos^3\theta-3\cos\theta=\cos3\theta$, we get

$$512\cos^3\theta-384\cos\theta-64=128\cos3\theta-64 .$$

This is $0$ exactly if $\cos3\theta=\frac12$. So $3\theta$ can be $60°$, $300°$ or $420°$, and $\theta$ can be $20°$, $100°$ or $140°$. The angle was hidden in *a cubic* that belongs to the quartic.

This looks like the end of the story. But we can ask: which permutations of the four roots keep $\beta_1$? And what do we learn if we know that a symmetry moves the $\beta_i$?

## An expression is a question

Let us keep two things apart. An *expression* is a polynomial $P$ in letters $x_1,\dots,x_n$ whose coefficients lie in the field $K$ of the equation, for example in $\mathbb{Q}$. Its *value* is the number that one gets by putting $\alpha_i$ for $x_i$. A permutation $\pi$ acts on the expression: $\pi P$ arises if every $x_i$ is replaced by $x_{\pi(i)}$.

The permutations with $\pi P=P$ form a subgroup $H$. It *keeps* $P$. The different expressions among all $\pi P$ correspond to [the cosets of $H$][^cosets], so there are $[S_n:H]$ of them.

[^cosets]: $\pi P=\rho P$ holds exactly if $\rho^{-1}\pi$ keeps $P$. [Is every transitive action an action on cosets?](/read/dev.grp.actions.coset-action.every-transitive-action)

| Expression | Kept by | Different expressions |
| --- | --- | --- |
| $x_1x_2+x_3x_4$ | $8$ of $24$ permutations | $3$ |
| $x_1+x_2$ (four letters) | $4$ | $6$ |
| $(x_1-x_2)(x_1-x_3)(x_2-x_3)$, if $2\ne0$ | $3$ of $6$ | $2$ |
| $x_1$ ($n$ letters) | $(n-1)!$ | $n$ |

:::pause
Find an expression in three letters that is kept by the three cyclic permutations and by no other permutation. (Do not use the product of the differences.)
+++
For instance $x_1^2x_2+x_2^2x_3+x_3^2x_1$. The exchange of $x_1$ and $x_2$ turns it into $x_2^2x_1+x_1^2x_3+x_3^2x_2$, which is another polynomial.
:::

This recipe always works. Let $H$ be any group of permutations of the letters. Take the monomial $M=x_1x_2^2x_3^3\cdots x_n^n$, in which all exponents are different. So the $n!$ monomials $\pi M$ are different. Add up those with $\pi\in H$. A permutation $\rho$ turns this sum into the sum of the $\pi M$ with $\pi\in\rho H$. This is the same polynomial exactly if $\rho H=H$, that is, if $\rho\in H$. So *for every group of permutations there is an expression to ask*.

## What the answer says

Let $f$ be a polynomial of degree $n$ over a field $K$ with $n$ different roots $\alpha_1,\dots,\alpha_n$, and let $L$ be the field that they generate over $K$. The group $G$ of $f$ over $K$ consists of the automorphisms of $L$ that fix each element of $K$, seen as permutations: $\sigma(\alpha_i)=\alpha_{\sigma(i)}$.

:::pause
Let $\sigma\in G$, and let $v$ be the value of $P$. Which expression has the value $\sigma(v)$?
+++
$\sigma$ fixes the coefficients of $P$. So $\sigma(P(\alpha_1,\dots,\alpha_n))=P(\alpha_{\sigma(1)},\dots,\alpha_{\sigma(n)})$, and this is the value of $\sigma P$.
:::

This is the whole proof of the next theorem: *a symmetry moves the value as it moves the expression.*

:::atom fld.equation.resolvent | What one expression asks the group
Let $f$ be a polynomial of degree $n$ over $K$ with $n$ different roots, and $G$ its group over $K$. Let $P$ be a polynomial in $x_1,\dots,x_n$ with coefficients in $K$. Let $P_1,\dots,P_k$ be the different expressions that arise from $P$ by permuting the letters, and let $v_1,\dots,v_k$ be their values at the roots. Let $r=(y-v_1)\cdots(y-v_k)$.

(a) $r$ has its coefficients in $K$.

(b) If the group $G$ keeps $P_j$, then $v_j\in K$. If $v_j\in K$ and no other value is equal to $v_j$, then $G$ keeps $P_j$.

(c) If the values $v_1,\dots,v_k$ are all different, the irreducible factors of $r$ over $K$ correspond to the orbits of $G$ on $P_1,\dots,P_k$. The degree of a factor is the size of the orbit.
:::

In (b) one uses that [what all symmetries fix][^fixed] lies in $K$. In (c) the group moves the values as it moves the expressions, and [the elements of an orbit][^orbit] are the roots of one irreducible polynomial.

[^fixed]: [When are there as many symmetries as the degree?](/read/dev.fld.symmetry.torsor.as-many-as-the-degree)

[^orbit]: The polynomial with these roots has coefficients that $G$ fixes. And a polynomial over $K$ that has one of these roots has all of them.

::live fld-ask/expression

For $x^4+8x+12$ over $\mathbb{Q}$ the cubic $y^3-48y-64$ has no rational root: with $y=4t$ it becomes $64\,(t^3-3t-1)$, and neither $1$ nor $-1$ is a root of $t^3-3t-1$. So the cubic is irreducible, and $G$ carries each of the three pairings to every other one. So the number of elements of $G$ is divisible by $3$. That $G$ carries each of the four *roots* to every other one would not be enough for this: it is so for $x^4-2$ too, and there the group has $8$ elements. For $x^4+8x+12$ [the whole group][^twelve] can now be found.

[^twelve]: The polynomial has no whole root, since $x^4+8x+12$ leaves the remainder $4$ or $5$ on division by $8$. If it had a quadratic factor over $\mathbb{Q}$ with the roots $\alpha_1,\alpha_2$, then $\alpha_1\alpha_2$ and $\alpha_3\alpha_4$ would be rational, and so would $\beta_1$. So it is irreducible, and the number of symmetries is divisible by $4$ and by $3$. So there are $12$ or $24$. The discriminant is $-27\cdot8^4+256\cdot12^3=576^2$, so all symmetries are even, and there are $12$. In the same way $x^4+8x-12$ belongs to the cubic $t^3+3t-1$ without a rational root and has the discriminant $-552960$, which is not a square. So not all of its $12$ or $24$ symmetries are even. But a group of $12$ permutations of four things consists of the even ones: it has the index $2$, so it is the kernel of a homomorphism from all $24$ permutations onto $\{1,-1\}$. The exchanges of two things are conjugate, so they all have the same value there, and they generate everything, so this value is $-1$. So the homomorphism is the sign. So $x^4+8x-12$ has $24$ symmetries.

:::pause
Let $f$ have degree $3$, leading coefficient $1$ and three different roots, and let $2\ne0$ in $K$. The product $\delta$ of the differences of the roots, with $D=\delta^2$, is a question of this kind. What are $H$, $k$ and $r$? What does part (b) say?
+++
$H$ consists of the even permutations, $k=2$, the values are $\delta$ and $-\delta$, and $r=y^2-D$. The two values are different. So (b) says that $D$ is a square in $K$ exactly if all symmetries are even. This is the theorem on the discriminant.
:::

::drills keep

## An answer that misleads

:::pause no
"If the value of $P$ lies in $K$, then the group keeps $P$. For the value does not change under a symmetry." Test this with $x^4-2$ over $\mathbb{Q}$. Its roots are $\alpha_1=c$, $\alpha_2=ic$, $\alpha_3=-c$, $\alpha_4=-ic$ with $c=\sqrt[4]2$. Take $P=x_1+x_3$. Is the sentence right?
+++
It is wrong. The value of $x_1+x_3$ is $c-c=0$, a rational number. But [the quarter turn][^turn] sends $c$ to $ic$ and turns $P$ into $x_2+x_4$. The *value* did not change, but the expression did.
:::

[^turn]: The degree of $\mathbb{Q}(c)$ is $4$, by Eisenstein's criterion for the prime $2$. The field $\mathbb{Q}(c)$ is real, so with $i$ one gets the degree $8$. So $c$ still has the degree $4$ over $\mathbb{Q}(i)$, and there is a symmetry that fixes $i$ and sends $c$ to $ic$. It turns the square of the roots by a quarter. Its four powers and their products with the complex conjugation are all $8$ symmetries.

:::atom fld.equation.false-rational-value | Does a value in $K$ show that the group keeps the expression?
"If the value of $P$ at the roots lies in $K$, then $\sigma P=P$ for all $\sigma$ in the group." This is false.
:::

It goes wrong because [two different expressions][^square] have the same value. So before one reads the answer one must check that no other expression has the same value. If one has, the group still permutes the expressions with this value among themselves, but it need not keep each one. And if $K$ is infinite, one can take [another expression][^better] that is kept by the same permutations and whose different forms have different values.

[^better]: For $t\in K$ let $\ell=tx_1+t^2x_2+\dots+t^nx_n$. For two different permutations $\pi$ and $\rho$ the values of $\pi\ell$ and $\rho\ell$ differ by a polynomial in $t$ that is not zero, because the roots are different. So all but finitely many $t$ give $n!$ different values. Fix such a $t$. Let $H$ be the group that keeps $P$, and let $Q$ be the product of all $u-h\ell$ with $h\in H$, for a number $u\in K$. Every $h\in H$ keeps $Q$. For two different cosets $\pi H$ and $\rho H$ the values of $\pi Q$ and $\rho Q$ are two polynomials in $u$ with leading coefficient $1$ and no common root. So they are different polynomials, and they agree only for finitely many $u$. Choose $u$ outside all these finite sets.

[^square]: ![square]
  The roots of $x^4-2$ and the middles of the six segments between them. A middle is half of the sum of two roots. The middles of the two diagonals fall together.

For the three pairings this trouble never arises. The difference of two of the $\beta_i$ is a product, for example $\beta_1-\beta_2=(\alpha_1-\alpha_4)(\alpha_2-\alpha_3)$, and different roots have differences other than $0$. This makes the pairings such a good question for equations of degree four. [What they know][^quartic] is almost everything.

[^quartic]: [What does a cubic know about an equation of degree four?](/read/dev.fld.inverse-galois.resolvent.three-colours)

:::pause
For $x^4-2$ find the polynomial of degree $6$ whose roots are the sums of two different roots. Which are its factors over $\mathbb{Q}$?
+++
The sums are $0$ twice and $\pm(1+i)c$, $\pm(1-i)c$. The fourth power of each of the last four is $-4\cdot2=-8$. So the polynomial is $y^2(y^4+8)$. The factor $y^4+8$ is irreducible, since the powers of the quarter turn carry each of its four roots to every other one: they are the sums of two *neighbouring* roots.
:::

::drills read

## An equation of your own

Put the question of the three pairings to [the equation that you chose][^own], $x^4+px^2+qx+r$. Here $s_1=0$, $s_2=p$, $s_3=-q$ and $s_4=r$.

[^own]: If you have not chosen one yet, do it here. It is kept in this browser, for the other pages about the group of an equation as well.

:::pause
Find the cubic with the roots $\beta_1,\beta_2,\beta_3$ for your equation. Does it have a rational root? What do you conclude?
+++
The sum of the $\beta_i$ is $s_2=p$. The sum of the products of pairs is $s_1s_3-4s_4=-4r$. The product is $s_3^2+s_1^2s_4-4s_2s_4=q^2-4pr$. So the cubic is $y^3-py^2-4ry+(4pr-q^2)$. If $q=0$, then $p$ is a root. If the last coefficient is $0$, then $0$ is a root, and one divides by $y$ and goes on with what is left. Otherwise a rational root is a whole number that divides the last coefficient, since $p$, $q$ and $r$ are whole.

Now let the four roots of your equation be different. Then the three values are different too. If none of them is rational, the cubic is irreducible, and for any two pairings there is a symmetry that carries the first to the second. If exactly one is rational, every symmetry keeps its pairing, and some symmetry exchanges the other two. If all three are rational, every symmetry keeps all three pairings. For this your equation need not be irreducible: for $x^4-2x$ the cubic is $y^3-4$.
:::

::live fld-ask/own show=three

:::recall guess
These were your thoughts about the angle and the three numbers. What do the three numbers say about the group?
:::

:::write whole-proof proof | A question and its answer, with nothing in front of you
Let $f$ be a polynomial of degree $n$ over $K$ with $n$ different roots $\alpha_1,\dots,\alpha_n$, and let $G$ be its group over $K$. Let $P$ be a polynomial in $x_1,\dots,x_n$ over $K$, and let $P=P_1,\dots,P_k$ be the different polynomials that arise from it by permuting the letters. Let their values $v_1,\dots,v_k$ at the roots be different. Prove that $v_1\in K$ if and only if $G$ keeps $P$. Then prove that the minimal polynomial of $v_1$ over $K$ has as its degree the number of the $P_j$ into which $G$ can carry $P$.
+++ hint
First calculate $\sigma(v_j)$ for $\sigma\in G$.
+++
Let $\sigma\in G$ and $\sigma P_j=P_i$. As $\sigma$ fixes the coefficients of $P_j$, $\sigma(v_j)=P_j(\alpha_{\sigma(1)},\dots,\alpha_{\sigma(n)})$, and this is the value of $\sigma P_j$, so it is $v_i$.

The field of all roots is generated by the roots of a polynomial with different roots, so $K$ consists of the elements that all of $G$ fixes. So $v_1\in K$ exactly if $\sigma(v_1)=v_1$ for all $\sigma\in G$. As the values are different, this holds exactly if $\sigma P_1=P_1$ for all $\sigma\in G$.

Let $B$ be the set of all $\sigma(v_1)$ with $\sigma\in G$, and $h=\prod_{v\in B}(y-v)$. The elements of $G$ permute $B$, so the coefficients of $h$ lie in $K$. A polynomial over $K$ with the root $v_1$ has all elements of $B$ as roots, so $h$ divides it. So $h$ is the minimal polynomial of $v_1$. Its degree is the number of the elements of $B$. As the values are different, this is the number of the different $\sigma P_1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An expression in the roots is a question to the group. The number of expressions that arise from it is the index of the group that keeps it.
- The values are the roots of a polynomial that one can find from the coefficients.
- A symmetry moves the value as it moves the expression. So the irreducible factors of this polynomial over $K$ show the orbits on the different values. If different expressions have different values, these are the orbits on the expressions.
- If a value lies in $K$, check whether another expression has the same value. If none has, the group keeps the expression. Otherwise it only permutes the expressions with this value among themselves.
- For every group of permutations there is an expression that it keeps, and no other permutation does.
:::

## Problems

::problem x.fld.equation.two-values

:::write lagrange proof | What one expression knows of another
Let $f$ be a polynomial of degree $n$ over $K$ with $n$ different roots, and let $P$ and $Q$ be polynomials in $x_1,\dots,x_n$ over $K$. Suppose that every permutation that keeps $P$ also keeps $Q$, and that the different expressions that arise from $P$ have different values.

(a) Show that the value of $Q$ is a polynomial in the value of $P$ with coefficients in $K$.

(b) Let the equation have degree three, with the roots $a,b,c$, and let $K$ have a characteristic other than $2$. What does (a) say about $\delta=(a-b)(a-c)(b-c)$ and $a^2b+b^2c+c^2a$?

(c) Let $f=x^4-2$ over $\mathbb{Q}$, with the roots numbered as in the text. The expressions $P=x_1+x_3$ and $Q=x_1x_3$ are kept by the same permutations. Is the conclusion of (a) true for them?
+++ hint
Which symmetries fix the value of $P$? Use the correspondence between groups and fields.
+++
(a) Let $v$ and $w$ be the values of $P$ and $Q$, and let $\sigma\in G$ with $\sigma(v)=v$. The value of $\sigma P$ is $\sigma(v)=v$, so $\sigma P=P$, since different expressions have different values. So $\sigma$ keeps $Q$, and $\sigma(w)=w$. So $w$ is fixed by every automorphism that fixes $K(v)$. The field $L$ of all roots is Galois over $K(v)$, so $w\in K(v)$. As $v$ is algebraic over $K$, $w$ is a polynomial in $v$ with coefficients in $K$.

(b) Both expressions are kept by exactly the even permutations, and the two values $\delta$ and $-\delta$ are different. So $a^2b+b^2c+c^2a=u+v\delta$ with $u,v\in K$. (In fact it is $\frac12(s_1s_2-3s_3+\delta)$.)

(c) No. The value of $P$ is $0$, and that of $Q$ is $-\sqrt2$, which is not rational. The hypothesis on different values fails: $x_1+x_3$ and $x_2+x_4$ have the same value.
:::

:::write two-quadratics proof | A quartic that falls apart over one square root
Let $f=x^4+ax^3+bx^2+cx+d$ over $\mathbb{Q}$ have four different roots, and let $\beta_1=\alpha_1\alpha_2+\alpha_3\alpha_4$ be rational.

(a) Show that there is a field $E$ of degree at most $2$ over $\mathbb{Q}$ in which $(x-\alpha_1)(x-\alpha_2)$ has its coefficients. So $f$ is a product of two quadratic polynomials over $E$.

(b) Let $f=x^4+4x-1$. The three numbers $\beta_i$ are the roots of $y^3+4y-16$. Find the two quadratic factors.
+++ hint
In (a), the group keeps the pairing $\{1,2\},\{3,4\}$. Which of its elements do not exchange the two pairs?
+++ hint
In (b), $2$ is a root of the cubic. So you know the sum and the product of $\alpha_1\alpha_2$ and $\alpha_3\alpha_4$.
+++
(a) The three expressions have different values, as we saw. So every $\sigma\in G$ keeps $x_1x_2+x_3x_4$, that is, it carries the pair $\{1,2\}$ to itself or to $\{3,4\}$. Those that carry it to itself form a subgroup $G_0$ of index $1$ or $2$. Let $E$ be the field that $G_0$ fixes. By [the correspondence of Galois](/atom/fld.galois.correspondence) its degree over $\mathbb{Q}$ is the index of $G_0$ in $G$, so it is $1$ or $2$. The coefficients of $(x-\alpha_1)(x-\alpha_2)$ and of $(x-\alpha_3)(x-\alpha_4)$ are fixed by $G_0$, so they lie in $E$.

(b) For $\beta_1=2$ the numbers $\alpha_1\alpha_2$ and $\alpha_3\alpha_4$ have the sum $2$ and the product $d=-1$. So they are $1\pm\sqrt2$. Let $\alpha_1+\alpha_2=-u$ and $\alpha_3+\alpha_4=u$. The coefficient of $x^2$ is $0=\beta_1-u^2$, so $u^2=2$. So
$$\begin{gathered}x^4+4x-1=\bigl(x^2+\sqrt2\,x+v\bigr)\bigl(x^2-\sqrt2\,x+w\bigr),\\\sqrt2\,(w-v)=4 .\end{gathered}$$
So $w-v=2\sqrt2$, that is, $v=1-\sqrt2$ and $w=1+\sqrt2$.
:::
