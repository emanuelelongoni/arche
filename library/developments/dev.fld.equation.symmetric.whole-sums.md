---
id: dev.fld.equation.symmetric.whole-sums
title: What can one know about the roots of an equation without finding them?
status: draft
commission: the reading "which-expressions-survive-when-roots" of the inquiry "group-of-equation" in docs/proposals/levels
mathematics: dev.fld.equation.symmetric.whole-sums/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: ring.characteristic.additive-power, capability: apply}
  - {atom: grp.actions.fermat-congruence-by-rotating-words, capability: recall}
---

The equation $x^3=x+1$ has three complex roots. [One is real][^roots], $1.3247\ldots$, and it is not a fraction. The other two are $-0.6623\ldots\pm0.5622\ldots i$. Call them $a,b,c$, and add up their powers.

| $n$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ | $12$ | $13$ |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| $a^n+b^n+c^n$ | $0$ | $2$ | $3$ | $2$ | $5$ | $5$ | $7$ | $10$ | $12$ | $17$ | $22$ | $29$ | $39$ |

[^roots]: At $1.324717$ the value of $x^3-x-1$ is negative, at $1.324718$ it is positive. So there is a root $a$ in between. Then $x^3-x-1=(x-a)(x^2+ax+a^2-1)$, and the second factor has the roots $\frac{-a\pm i\sqrt{3a^2-4}}2$. They are not real, because $a^2>\frac43$, and $\frac12\sqrt{3a^2-4}$ lies between $0.56227$ and $0.56228$. A rational root would be a whole number that divides $1$. But neither $1$ nor $-1$ is a root.

All of these are whole numbers. (On this page the whole numbers are $0,\pm1,\pm2,\dots$) And look at the columns $2,3,5,7,11,13$: each of these primes divides the number below it. The numbers $4,6,8,9,10,12$ do not.

:::write guess line
Two riddles. Why are the sums whole? And why do the primes divide them? For which of the two do you have an idea?
:::

## Whole numbers without a look at the roots

For the first riddle the equation itself is enough. Multiply $a^3=a+1$ by $a^n$, do the same for $b$ and $c$, and add. With $P(n)=a^n+b^n+c^n$ this gives

$$P(n+3)=P(n+1)+P(n) .$$

So all sums are whole as soon as $P(0)$, $P(1)$ and $P(2)$ are. And $P(0)=3$. For the next two we compare coefficients in $x^3-x-1=(x-a)(x-b)(x-c)$:

$$a+b+c=0,\qquad ab+ac+bc=-1,\qquad abc=1 .$$

So $P(1)=0$. And $P(2)=(a+b+c)^2-2(ab+ac+bc)=2$.

We have found $a^{13}+b^{13}+c^{13}$ without knowing $a$, $b$ or $c$. But for the second riddle this rule helps little. It passes from $P(10)$ and $P(11)$ to $P(13)$, and nothing in it notices that $13$ is a prime.

## Three numbers are enough

What did we use for $P(2)$? We wrote $a^2+b^2+c^2$ with the help of the three sums that stand in the equation. Let us do it with letters. For $t_1,t_2,t_3$ let

$$s_1=t_1+t_2+t_3,\qquad s_2=t_1t_2+t_1t_3+t_2t_3,\qquad s_3=t_1t_2t_3 .$$

These are the *elementary symmetric polynomials*. In general $s_k$ is the sum of all products of $k$ different letters. Let $x^n+a_1x^{n-1}+\dots+a_n=(x-\alpha_1)\cdots(x-\alpha_n)$. If one puts $\alpha_1,\dots,\alpha_n$ in the places of the letters and compares the coefficients, one gets $s_k=(-1)^ka_k$. So *these* values are known, from the equation alone.

A polynomial in the letters is called *symmetric* if it does not change when the letters are exchanged, in whatever way. For example $t_1^3+t_2^3+t_3^3$ is symmetric.

:::pause
Write $t_1^3+t_2^3+t_3^3$ with $s_1$, $s_2$ and $s_3$. Begin with $s_1^3$ and take away what is too much.
+++
In $s_1^3$ the product $t_1^2t_2$ and its relatives occur three times each, and $t_1t_2t_3$ occurs six times. The product $s_1s_2$ contains $t_1^2t_2$ and its relatives once each, and $t_1t_2t_3$ three times. So $s_1^3-3s_1s_2$ is $t_1^3+t_2^3+t_3^3+(6-9)\,t_1t_2t_3$, and
$$t_1^3+t_2^3+t_3^3=s_1^3-3s_1s_2+3s_3 .$$
For our equation this gives $0-0+3=3$.
:::

Does this always end? Here is a rule for the game. Order the terms as in a dictionary: first compare the exponents of $t_1$, then those of $t_2$, and so on. At the first difference the larger exponent comes first. The term that comes first of all is the *leading term*. In a symmetric polynomial its exponents never increase from left to right, since otherwise an exchange of two letters would give a term that comes earlier.

So one can draw the leading term [as a staircase][^stairs], one column for each letter. Now read the staircase by *rows*. For a row of length $k$ write the factor $s_k$. The product of these factors has the same letters with the same exponents in its leading term, and there the coefficient is $1$.

[^stairs]: ![stairs]
  The term $t_1^4t_2^2t_3$ has columns of the heights $4,2,1$. Its rows have the lengths $3,2,1,1$. So $s_3s_2s_1^2$ has this leading term.

::live fld-ask/stairs

:::pause
Why does the product of the $s_k$ that one reads from the rows have the right leading term?
+++
The leading term of $s_k$ is $t_1t_2\cdots t_k$, with the coefficient $1$. If one multiplies terms, their exponents are added, and this respects the order. So in a product of several $s_k$ the earliest exponents arise only from the leading terms of all factors. Their product has the coefficient $1$. This is not $0$, for the polynomial to reduce is not $0$, so $1\ne0$ in the ring. A row of length $k$ covers the first $k$ columns, so it adds one to the exponents of $t_1,\dots,t_k$. All rows together give the heights of the columns.
:::

Multiply this product by the coefficient of the leading term that is there now, and subtract. If nothing is left, stop. (For sums of powers the formulas that arise are named after Girard and Waring. *Newton's identities* lead there step by step: with $p_k=t_1^k+t_2^k+t_3^k$ one has $p_3=s_1p_2-s_2p_1+3s_3$.) Otherwise what is left is symmetric again, and its leading term comes later in the dictionary. Its staircase is not higher than the first one, because the first exponent has not grown. There are only finitely many staircases with a bounded height and $n$ columns. So the game ends with $0$.

:::atom fld.equation.symmetric | Every symmetric polynomial is a polynomial in the elementary ones
Let $R$ be a commutative ring, and let $p\in R[t_1,\dots,t_n]$ be symmetric. Then there is exactly one polynomial $P$ with coefficients in $R$ such that $p=P(s_1,\dots,s_n)$.
:::

Note what did *not* happen: we never divided. If $p$ has whole coefficients, so has $P$. That there is only one $P$ is seen from the staircases too. [Different products][^unique] of the $s_k$ have different leading terms, so they cannot cancel each other.

[^unique]: The rows tell the exponents: how often $s_k$ occurs is the number of rows of length $k$. So one can go back from the staircase to the product. In a sum of such products with coefficients other than $0$ the earliest of all leading terms occurs only once.

::drills write

## What the equation knows

Let us now put the roots in the places of the letters.

:::atom fld.equation.values | Values that one knows without the roots
Let $f$ be a polynomial over a ring $R$ with leading coefficient $1$, and let $f=(x-\alpha_1)\cdots(x-\alpha_n)$ with $\alpha_i$ in a larger commutative ring.

(a) If $P\in R[t_1,\dots,t_n]$ is symmetric, then $P(\alpha_1,\dots,\alpha_n)$ lies in $R$.

(b) Let $P_1,\dots,P_k$ be polynomials over $R$ such that every permutation of the letters only changes the order of this list. Then the polynomial $\prod_j(y-P_j(\alpha_1,\dots,\alpha_n))$ has its coefficients in $R$.
:::

Part (b) follows from (a): each coefficient is a symmetric expression in the $P_j$, so it is one in the letters. It turns one equation into another. For instance, one can ask for the equation whose roots are the *squares* of the old ones.

:::pause
Find the polynomial with the roots $a^2,b^2,c^2$, where $a,b,c$ are the roots of $x^3-x-1$.
+++
The sum is $a^2+b^2+c^2=2$. The sum of the products of pairs is $a^2b^2+a^2c^2+b^2c^2=s_2^2-2s_1s_3=1$. The product is $s_3^2=1$. So it is $y^3-2y^2+y-1$. As a test: from $a(a^2-1)=1$ one gets $a^2(a^2-1)^2=1$, that is, $y(y-1)^2=1$ for $y=a^2$.
:::

:::pause no
"A polynomial in the roots of an equation over $\mathbb{Q}$ has a rational value only if it is symmetric." Look at $a^2b+b^2c+c^2a$ for the roots of $x^3-7x+7$. Its value is [$7$ or $14$][^seven], according to the order of the names. Is the sentence right?
+++
The sentence is wrong. The polynomial is not symmetric, and its value is rational for each order of the roots. (Which of the two values it is, the equation alone does not say, for it does not know the order.) What this says about the equation is the question of [the next page][^next]. The theorem gives only one direction: a symmetric *polynomial* in the roots has a known value, *for every equation* with leading coefficient $1$.
:::

[^seven]: Let $U=a^2b+b^2c+c^2a$ and $V=ab^2+bc^2+ca^2$. Here $s_1=0$, $s_2=-7$ and $s_3=-7$. So $U+V=s_1s_2-3s_3=21$. Multiplying out gives $UV=(ab)^3+(bc)^3+(ca)^3+3s_3^2+s_3(a^3+b^3+c^3)$. The formula for the cubes, used for $ab,bc,ca$ with the sums $s_2=-7$, $s_1s_3=0$ and $s_3^2=49$, gives $(-7)^3+3\cdot49=-196$ for the first three terms. And $a^3+b^3+c^3=3s_3=-21$. So $UV=-196+147+147=98$. So $U$ and $V$ are the roots $7$ and $14$ of $y^2-21y+98$. Exchanging $b$ and $c$ exchanges them.

[^next]: [If you know one root of a cubic equation, do you know the others?](/read/dev.fld.equation.other-roots.a-formula-for-two)

::drills values

## Why the primes divide

Back to the second riddle. There $P(p)$ was a sum of powers, and $p$ is now a prime and no longer a polynomial. For a prime $p$ one knows that $(a+b)^p$ and $a^p+b^p$ differ [only by multiples of $p$][^mixed]. For three letters it is the same:

$$(t_1+t_2+t_3)^p=t_1^p+t_2^p+t_3^p+p\cdot g(t_1,t_2,t_3) .$$

Here $g$ has whole coefficients. A mixed term has the coefficient $\frac{p!}{i!\,j!\,k!}$ with $i,j,k<p$, and the $p$ in the numerator does not cancel.

[^mixed]: [When is the power of a sum the sum of the powers?](/read/dev.ring.cancel.power-additive.a-lost-mark)

Put in the roots. The left side is $0^p=0$. So $P(p)=-p\cdot g(a,b,c)$.

:::pause
Is this the end of the proof? Which question is still open?
+++
$g(a,b,c)$ is a value at three numbers that are not rational. "$P(p)$ is $p$ times some complex number" says nothing at all, since every number is $p$ times some number. One must know that $g(a,b,c)$ is *whole*.
:::

And this is what the theorem gives. $g$ is symmetric, because all other terms of the equation are, and it has whole coefficients. So $g(a,b,c)$ is a whole number, although nobody has written $g$ down.

:::atom fld.equation.prime-powers | Sums of $p$th powers
Let $f$ be a polynomial with whole coefficients and leading coefficient $1$, and let $\alpha_1,\dots,\alpha_n$ be its complex roots, each written as often as it occurs. For every prime $p$ the numbers $\alpha_1^p+\dots+\alpha_n^p$ and $\alpha_1+\dots+\alpha_n$ are whole and leave the same remainder modulo $p$.
:::

In general the left side is $m^p$ with $m=\alpha_1+\dots+\alpha_n$, and $m^p$ and $m$ leave the same remainder, by Fermat's theorem. So a statement about unknown complex numbers has become one about coefficients that a prime divides.

:::pause no
The proof shows: if $n$ is a prime, $n$ divides $P(n)$. In the table the converse holds as well for $n>1$. Is it a theorem?
+++
No, and one can search for a long time before one notices it. The smallest exception with $n>1$ is $271441=521^2$. It divides $P(271441)$ and is not a prime. (This was found by a computer and is only reported here.) The proof goes in one direction, and nothing in it can be read backwards.
:::

## An equation of your own

Choose an equation $x^4+px^2+qx+r=0$ with whole coefficients. (Here $p$ need not be a prime.) It is kept in this browser, and the other pages about the group of an equation come back to it.

:::pause
Let $P(n)$ be the sum of the $n$th powers of its four roots. Find $P(2)$, $P(3)$ and $P(4)$ for your equation before you let the page show them.
+++
Here $s_1=0$, $s_2=p$, $s_3=-q$ and $s_4=r$. So $P(2)=s_1^2-2s_2=-2p$. In the formula for the cubes, $s_1^3-3s_1s_2+3s_3$, only the last summand is left, so $P(3)=-3q$. (With a fourth letter the formula stays the same.) And if one adds the four equations $\alpha^4=-p\alpha^2-q\alpha-r$, one gets $P(4)=-pP(2)-qP(1)-4r=2p^2-4r$.
:::

::live fld-ask/own show=sums

:::recall guess
These were your thoughts about the two riddles. Which of them needed the theorem?
:::

:::write whole-proof proof | The theorem on symmetric polynomials, with nothing in front of you
Let $R$ be a commutative ring and $p\in R[t_1,\dots,t_n]$ a symmetric polynomial. Prove that $p$ is a polynomial in $s_1,\dots,s_n$ with coefficients in $R$.
+++ hint
Order the exponents as in a dictionary. What can you say about the leading exponent of a symmetric polynomial?
+++ hint
Which product of the $s_k$ has the leading exponent $(a_1,\dots,a_n)$?
+++
For $n=0$ there is nothing to show. Let $n\ge1$. Order the exponents $(e_1,\dots,e_n)$ lexicographically, the larger ones first, and let $c\,t_1^{a_1}\cdots t_n^{a_n}$ be the leading term of $p\ne0$. If $a_i<a_{i+1}$ for some $i$, then the exchange of $t_i$ and $t_{i+1}$ would give a term of $p$ with an earlier exponent. So $a_1\ge a_2\ge\dots\ge a_n$.

The leading term of $s_k$ is $t_1\cdots t_k$ with the coefficient $1$. Exponents add up when terms are multiplied, and the order is respected by this. So the leading term of a product of the $s_k$ is the product of their leading terms. The polynomial
$$q=c\,s_1^{a_1-a_2}s_2^{a_2-a_3}\cdots s_{n-1}^{a_{n-1}-a_n}s_n^{a_n}$$
has the leading exponent $\bigl((a_1-a_2)+\dots+a_n,\ \dots,\ a_n\bigr)=(a_1,\dots,a_n)$ and the leading coefficient $c$. So $p-q$ is symmetric, and it is $0$ or its leading exponent comes later.

Repeat this. The leading exponents that occur have non-increasing entries, the first entry never grows, so all entries lie between $0$ and $a_1$. There are finitely many such exponents, and none occurs twice. So after finitely many steps the rest is $0$, and $p$ is the sum of all that was subtracted.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In $(x-\alpha_1)\cdots(x-\alpha_n)$ the coefficient of $x^{n-k}$ is $(-1)^ks_k(\alpha_1,\dots,\alpha_n)$.
- If the leading coefficient is $1$, every symmetric polynomial in the roots has a value that one can calculate from the coefficients, without any division.
- The proof is a game with leading terms: read the staircase by rows, subtract the product with the right coefficient, repeat.
- If the permutations of the letters only change the order of a list of polynomials, one knows an equation whose roots are their values, one for each entry of the list.
- "$p$ times a number" says something only if one knows that the number is whole.
:::

## Problems

::problem x.fld.equation.power-sums

:::write newton proof | The rule for the powers in general
Let $t_1,\dots,t_n$ be letters, $s_k$ their elementary symmetric polynomials and $p_k=t_1^k+\dots+t_n^k$, with $p_0=n$.

(a) Show for $k\ge n$ that $p_k-s_1p_{k-1}+s_2p_{k-2}-\dots+(-1)^ns_np_{k-n}=0$.

(b) Let $1\le k<n$. Show that $p_k-s_1p_{k-1}+\dots+(-1)^{k-1}s_{k-1}p_1+(-1)^kk\,s_k=0$.

(c) The four roots of $x^4-x+1$ are $\alpha_1,\dots,\alpha_4$. Find $\alpha_1^4+\dots+\alpha_4^4$ and $\alpha_1^7+\dots+\alpha_4^7$.
+++ hint
For (b), multiply the left side out, before anything cancels. Each term has the degree $k$, so it contains at most $k$ different letters. What happens if one puts $0$ for the other $n-k$ letters?
+++
(a) Each $t_i$ is a root of $\prod_j(x-t_j)=x^n-s_1x^{n-1}+\dots+(-1)^ns_n$. Multiply by $t_i^{k-n}$ and add over $i$.

(b) Let $h$ be the left side. Multiplied out, before anything cancels, it has only terms of the degree $k$, so each contains at most $k$ different letters. Take one of these products of letters, and look for its coefficient in $h$. Put $0$ for $n-k$ letters that do not occur in it. The $s_j$ and the $p_j$, $j\ge1$, become those of the $k$ letters that are left. So $h$ becomes the corresponding expression for $k$ letters. This is $0$ by (a) with $n=k$, where the last summand is $(-1)^ks_kp_0=(-1)^kk\,s_k$. Our product of letters is not touched by this. So its coefficient in $h$ is $0$. As it was arbitrary, $h=0$.

(c) Here $s_1=s_2=0$, $s_3=1$, $s_4=1$. By (b) $p_1=0$, $p_2=0$, $p_3=3s_3=3$. From $\alpha^4=\alpha-1$ one gets $p_{k+4}=p_{k+1}-p_k$. So $p_4=p_1-p_0=-4$ and $p_7=p_4-p_3=-7$. (And $7$ divides $p_7-p_1$, as it should.)
:::

:::write kronecker proof | All roots on the unit circle
Let $f$ be a polynomial with whole coefficients and leading coefficient $1$. Suppose that all its complex roots have the absolute value $1$. Show that each root is a root of unity, that is, that some power of it is $1$.
+++ hint
For $k\ge1$ let $f_k$ be the polynomial whose roots are the $k$th powers of the roots of $f$. What do you know about its coefficients?
+++ hint
How large can the coefficients of $f_k$ be? How many such polynomials are there?
+++
Let $f=\prod_{i=1}^n(x-\alpha_i)$ and $f_k=\prod_{i=1}^n(x-\alpha_i^k)$. A permutation of the letters only changes the order of $t_1^k,\dots,t_n^k$. So $f_k$ has whole coefficients.

The coefficient of $x^{n-j}$ in $f_k$ is, up to sign, the sum of $\binom nj$ products of absolute value $1$. So its absolute value is at most $\binom nj$. There are only finitely many polynomials with whole coefficients and these bounds. So all $f_k$ together have only finitely many roots.

Let $\alpha$ be a root of $f$. All powers $\alpha^k$ are among these finitely many numbers. So $\alpha^k=\alpha^m$ for some $k>m\ge1$. As $\alpha\ne0$, $\alpha^{k-m}=1$.
:::
