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

The equation $x^4+8x+12=0$ has four complex roots, and none of them is real. Divide the four roots into two pairs. Multiply the two numbers of each pair, and add the two products. There are three ways to do this, and one gets three numbers:

$$7.518\ldots,\qquad-1.389\ldots,\qquad-6.128\ldots$$

All three are real. And they are

$$8\cos20°,\qquad8\cos100°,\qquad8\cos140° .$$

There is no angle in the equation.

:::write guess line
Where could the angle come from? And what do these three numbers say about the four roots? Write down whatever occurs to you.
:::

## Three things made from four

Name the roots $\alpha_1,\dots,\alpha_4$. The three numbers are

$$\begin{aligned}\beta_1&=\alpha_1\alpha_2+\alpha_3\alpha_4,\\\beta_2&=\alpha_1\alpha_3+\alpha_2\alpha_4,\\\beta_3&=\alpha_1\alpha_4+\alpha_2\alpha_3 .\end{aligned}$$

If one exchanges the names of the roots in any way, one gets the same three numbers, at most in another order. So [one can find an equation for them][^values]. Its coefficients are symmetric expressions in the $\alpha_i$. Here the elementary symmetric values are $s_1=0$, $s_2=0$, $s_3=-8$ and $s_4=12$.

[^values]: [What can one know about the roots of an equation without finding them?](/read/dev.fld.equation.symmetric.whole-sums) If the permutations only exchange some values, the polynomial with these values as roots is known.

:::pause
The sum $\beta_1+\beta_2+\beta_3$ is easy. Which elementary symmetric value is it? And what is $\beta_1\beta_2+\beta_1\beta_3+\beta_2\beta_3$, if you know that it is $s_1s_3-4s_4$?
+++
The sum contains each product of two different roots once. So it is $s_2=0$. The second number is $0-48=-48$.
:::

The product $\beta_1\beta_2\beta_3$ is $s_3^2+s_1^2s_4-4s_2s_4=64$. So the three numbers are the roots of

$$y^3-48y-64 .$$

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

Let $f$ be a polynomial over a field $K$ with $n$ different roots $\alpha_1,\dots,\alpha_n$. Its group $G$ consists of the automorphisms of the field of all roots, seen as permutations: $\sigma(\alpha_i)=\alpha_{\sigma(i)}$.

:::pause
Let $\sigma\in G$, and let $v$ be the value of $P$. Which expression has the value $\sigma(v)$?
+++
$\sigma$ fixes the coefficients of $P$. So $\sigma(P(\alpha_1,\dots,\alpha_n))=P(\alpha_{\sigma(1)},\dots,\alpha_{\sigma(n)})$, and this is the value of $\sigma P$.
:::

This is the whole proof of the next theorem: *a symmetry moves the value as it moves the expression.*

:::atom fld.equation.resolvent | What one expression asks the group
Let $P$ be a polynomial in $x_1,\dots,x_n$ with coefficients in $K$. Let $P_1,\dots,P_k$ be the different expressions that arise from $P$ by permuting the letters, and let $v_1,\dots,v_k$ be their values at the roots. Let $r=(y-v_1)\cdots(y-v_k)$.

(a) $r$ has its coefficients in $K$.

(b) If the group $G$ keeps $P_j$, then $v_j\in K$. If $v_j\in K$ and no other value is equal to $v_j$, then $G$ keeps $P_j$.

(c) If the values $v_1,\dots,v_k$ are all different, the irreducible factors of $r$ over $K$ correspond to the orbits of $G$ on $P_1,\dots,P_k$. The degree of a factor is the size of the orbit.
:::

In (b) one uses that [what all symmetries fix][^fixed] lies in $K$. In (c) the group moves the values as it moves the expressions, and [the elements of an orbit][^orbit] are the roots of one irreducible polynomial.

[^fixed]: [When are there as many symmetries as the degree?](/read/dev.fld.symmetry.torsor.as-many-as-the-degree)

[^orbit]: The polynomial with these roots has coefficients that $G$ fixes. And a polynomial over $K$ that has one of these roots has all of them.

::live fld-ask/expression

For $x^4+8x+12$ the cubic $y^3-48y-64$ has no rational root. So $G$ carries each of the three pairings to every other one. So the number of elements of $G$ is divisible by $3$. The four roots alone do not show this.

:::pause
The product $\delta$ of the differences of three roots is a question of this kind. What are $H$, $k$ and $r$? What does part (b) say?
+++
Let $2\ne0$ in $K$. Then $H$ consists of the even permutations, $k=2$, the values are $\delta$ and $-\delta$, and $r=y^2-D$. The two values are different. So (b) says that $D$ is a square in $K$ exactly if all symmetries are even. This is the theorem on the discriminant.
:::

::drills keep

## An answer that misleads

:::pause no
"If the value of $P$ lies in $K$, then the group keeps $P$. For the value does not change under a symmetry." Test this with $x^4-2$. Its roots are $\alpha_1=c$, $\alpha_2=ic$, $\alpha_3=-c$, $\alpha_4=-ic$ with $c=\sqrt[4]2$. Take $P=x_1+x_3$. Is the sentence right?
+++
It is wrong. The value of $x_1+x_3$ is $c-c=0$, a rational number. But the quarter turn sends $c$ to $ic$ and turns $P$ into $x_2+x_4$. The *value* did not change, but the expression did.
:::

:::atom fld.equation.false-rational-value | Does a value in $K$ show that the group keeps the expression?
"If the value of $P$ at the roots lies in $K$, then $\sigma P=P$ for all $\sigma$ in the group." This is false.
:::

It goes wrong because [two different expressions][^square] have the same value. So before one reads the answer one must check that the values are different. If they are not, and $K$ is infinite, one can take another expression that is kept by the same permutations and has different values. (We only report this here.)

[^square]: ![square]
  The roots of $x^4-2$ and the middles of the six segments between them. A middle is half of the sum of two roots. The middles of the two diagonals fall together.

For the three pairings this trouble never arises. The difference of two of the $\beta_i$ is a product, for example $\beta_1-\beta_2=(\alpha_1-\alpha_4)(\alpha_2-\alpha_3)$, and different roots have differences other than $0$. This makes the pairings such a good question for equations of degree four. [What they know][^quartic] is almost everything.

[^quartic]: [What does a cubic know about an equation of degree four?](/read/dev.fld.inverse-galois.resolvent.three-colours)

:::pause
For $x^4-2$ find the polynomial of degree $6$ whose roots are the sums of two different roots. Which are its factors over $\mathbb{Q}$?
+++
The sums are $0$ twice and $\pm(1+i)c$, $\pm(1-i)c$. The fourth power of each of the last four is $-4\cdot2=-8$. So the polynomial is $y^2(y^4+8)$. The factor $y^4+8$ is irreducible, since the symmetries carry its four roots into each other: they are the sums of two *neighbouring* roots.
:::

::drills read

## An equation of your own

Put the question of the three pairings to [the equation that you chose][^own], $x^4+px^2+qx+r$. Here $s_1=0$, $s_2=p$, $s_3=-q$ and $s_4=r$.

[^own]: If you have not chosen one yet, do it here. It is kept in this browser, for the other pages about the group of an equation as well.

:::pause
Find the cubic with the roots $\beta_1,\beta_2,\beta_3$ for your equation. Does it have a rational root? What do you conclude?
+++
The sum of the $\beta_i$ is $s_2=p$. The sum of the products of pairs is $s_1s_3-4s_4=-4r$. The product is $s_3^2+s_1^2s_4-4s_2s_4=q^2-4pr$. So the cubic is $y^3-py^2-4ry+(4pr-q^2)$. If $q=0$, then $p$ is a root. A rational root must divide the last coefficient, if this is not $0$. If the three values are different, a rational one is kept by every symmetry.
:::

::live fld-ask/own show=three

:::recall guess
These were your thoughts about the angle and the three numbers. What do the three numbers say about the group?
:::

:::write whole-proof proof | A question and its answer, with nothing in front of you
Let $f$ be a polynomial over $K$ with different roots $\alpha_1,\dots,\alpha_n$, and let $G$ be its group. Let $P$ be a polynomial in $x_1,\dots,x_n$ over $K$, and let $P=P_1,\dots,P_k$ be the different polynomials that arise from it by permuting the letters. Let their values $v_1,\dots,v_k$ at the roots be different. Prove that $v_1\in K$ if and only if $G$ keeps $P$. Then prove that the minimal polynomial of $v_1$ over $K$ has as its degree the number of the $P_j$ into which $G$ can carry $P$.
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
- A symmetry moves the value as it moves the expression. So the factors of this polynomial show the orbits.
- First check that the values are different. Otherwise an answer in $K$ says nothing.
- For every group of permutations there is an expression that it keeps, and no other permutation does.
:::

## Problems

::problem x.fld.equation.two-values

:::write lagrange proof | What one expression knows of another
Let $f$ have different roots over $K$, and let $P$ and $Q$ be polynomials in $x_1,\dots,x_n$ over $K$. Suppose that every permutation that keeps $P$ also keeps $Q$, and that the different expressions that arise from $P$ have different values.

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
(a) The three expressions have different values, as we saw. So every $\sigma\in G$ keeps $x_1x_2+x_3x_4$, that is, it carries the pair $\{1,2\}$ to itself or to $\{3,4\}$. Those that carry it to itself form a subgroup $G_0$ of index $1$ or $2$. Let $E$ be the field that $G_0$ fixes. It has the degree $1$ or $2$. The coefficients of $(x-\alpha_1)(x-\alpha_2)$ and of $(x-\alpha_3)(x-\alpha_4)$ are fixed by $G_0$, so they lie in $E$.

(b) For $\beta_1=2$ the numbers $\alpha_1\alpha_2$ and $\alpha_3\alpha_4$ have the sum $2$ and the product $d=-1$. So they are $1\pm\sqrt2$. Let $\alpha_1+\alpha_2=-u$ and $\alpha_3+\alpha_4=u$. The coefficient of $x^2$ is $0=\beta_1-u^2$, so $u^2=2$. So
$$\begin{gathered}x^4+4x-1=\bigl(x^2+\sqrt2\,x+v\bigr)\bigl(x^2-\sqrt2\,x+w\bigr),\\\sqrt2\,(w-v)=4 .\end{gathered}$$
So $w-v=2\sqrt2$, that is, $v=1-\sqrt2$ and $w=1+\sqrt2$.
:::
