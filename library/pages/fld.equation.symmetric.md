---
id: fld.equation.symmetric
status: draft
reading:
  - id: dev.fld.equation.symmetric.whole-sums
    says: Sums of powers that are whole, and why the primes divide them.
  - id: dev.fld.equation.resolvent.three-out-of-four
    says: What one learns from an expression that is not symmetric.
  - id: dev.fld.equation.other-roots.a-formula-for-two
    says: The discriminant, the first symmetric expression that decides something.
says: |-
  Let $R$ be a commutative ring, and let

  $$s_k=\sum_{i_1<\dots<i_k}t_{i_1}\cdots t_{i_k}\qquad(k=1,\dots,n)$$

  be the elementary symmetric polynomials in $R[t_1,\dots,t_n]$. For every symmetric polynomial $p\in R[t_1,\dots,t_n]$ there is exactly one polynomial $P\in R[y_1,\dots,y_n]$ with

  $$p=P(s_1,\dots,s_n) .$$
needs: 'A polynomial is *symmetric* if it does not change when the variables are permuted in any way. $R$ need not be a field, and nothing is ever divided.'
techniques:
  - name: Remove the leading term
    atom: fld.symm.cancel-one-term
    says: 'Order the exponents as in a dictionary. For the leading term $c\,t_1^{a_1}\cdots t_n^{a_n}$ subtract $c\,s_1^{a_1-a_2}s_2^{a_2-a_3}\cdots s_n^{a_n}$, and repeat.'
  - name: Compare finitely many coefficients
    says: 'If the degree is small, one knows which products of the $s_k$ can occur. The coefficients follow from a few values, for example from $t=(1,0,\dots)$ and $t=(1,1,0,\dots)$.'
  - name: Turn the roots into a list
    atom: fld.equation.values
    says: 'If the permutations only exchange the expressions $P_1,\dots,P_k$, the polynomial with the roots $P_j(\alpha)$ has known coefficients.'
neighbours:
  weaker:
    items:
      - atom: fld.transcendental.symmetric
        name: Symmetric fractions
        says: 'Over a field the symmetric rational functions are the rational functions of the $s_k$. This follows from degrees alone. It does not show that a polynomial needs no denominators.'
  stronger:
    items:
      - atom: fld.equation.values
        name: Values at the roots
        says: 'If $f$ over $R$ has the leading coefficient $1$ and the roots $\alpha_i$, each symmetric polynomial over $R$ has a value in $R$ at the $\alpha_i$.'
      - atom: fld.equation.prime-powers
        name: Sums of $p$th powers
        says: 'For whole coefficients $\sum\alpha_i^p$ and $\sum\alpha_i$ leave the same remainder modulo the prime $p$.'
  confused:
    items:
      - name: Symmetric in some variables
        says: '$t_1t_2+t_3t_4$ is kept by eight permutations, but not by all. It is no polynomial in $s_1,\dots,s_4$. Together with its two relatives it satisfies a cubic over them.'
      - atom: fld.equation.false-rational-value
        name: Only symmetric expressions have known values
        says: 'The theorem says that symmetric expressions have known values for *every* equation. For a special equation others may have them too, and this says something about its group.'
  next:
    items:
      - atom: fld.inverse-galois.discriminant
        name: The discriminant
        says: '$\prod_{i<j}(t_i-t_j)^2$ is symmetric. If $2\ne0$ and the roots are different, its value is a square exactly if all symmetries of the equation are even.'
      - atom: fld.equation.resolvent
        name: Asking with expressions
        says: 'An expression with few images under the permutations is a question to the group of the equation.'
---

## The square and the cube

For two variables $t_1^2+t_2^2=s_1^2-2s_2$. For three the same formula holds, $t_1^2+t_2^2+t_3^2=s_1^2-2s_2$, and one sees why: in the square of the sum each mixed product occurs twice.

For the cubes three products have the right degree: $s_1^3$, $s_1s_2$ and $s_3$. So $t_1^3+t_2^3+t_3^3=us_1^3+vs_1s_2+ws_3$ with fixed numbers, once we know that such a formula exists. We find them by putting in numbers:

| $t$ | $\sum t_i^3$ | $s_1,s_2,s_3$ | What follows |
| --- | --- | --- | --- |
| $(1,0,0)$ | $1$ | $1,0,0$ | $u=1$ |
| $(1,1,0)$ | $2$ | $2,1,0$ | $2=8+2v$, so $v=-3$ |
| $(1,1,1)$ | $3$ | $3,3,1$ | $3=27-27+w$, so $w=3$ |

So $t_1^3+t_2^3+t_3^3=s_1^3-3s_1s_2+3s_3$. The theorem says that this always succeeds, and that whole coefficients give whole ones.

## The same thing in several places

| Symmetric polynomial | In the $s_k$ | Where one meets it |
| --- | --- | --- |
| $(t_1-t_2)^2$ | $s_1^2-4s_2$ | what stands under the root in the quadratic formula |
| $\prod_{i<j}(t_i-t_j)^2$ for $n=3$ | $s_1^2s_2^2-4s_2^3-4s_1^3s_3+18s_1s_2s_3-27s_3^2$ | the discriminant of a cubic |
| $\sum t_i^k$ | [Newton's rule][^newton] | the traces of the powers of a matrix, with its eigenvalues for $t_i$ |
| $\prod_i(1+t_i)$ | $1+s_1+s_2+\dots+s_n$ | the value of $\prod(x-t_i)$ at $-1$, up to sign |
| $\sum_{i\ne j}t_i^2t_j$ | $s_1s_2-3s_3$ | the sum of the two values of a question to a cubic |

[^newton]: With $p_k=\sum_it_i^k$ one has $p_k-s_1p_{k-1}+\dots+(-1)^{k-1}s_{k-1}p_1+(-1)^kk\,s_k=0$, where $s_k=0$ for $k>n$.

:::pause
Let $a$ and $b$ be the roots of $x^2-3x+1$. Find $a^3+b^3$ and $\frac ab+\frac ba$.
+++
$s_1=3$ and $s_2=1$. So $a^3+b^3=s_1^3-3s_1s_2=27-9=18$. And $\frac ab+\frac ba=\frac{a^2+b^2}{ab}=\frac{9-2}1=7$.
:::

::drills express

## What one can do with it

One can calculate with roots that nobody knows. The coefficients of $\prod(x-\alpha_i)$ are $\pm s_k(\alpha)$. So every symmetric expression in the roots is a polynomial in the coefficients.

:::claim integral | Sums and products of algebraic integers
A complex number is called an algebraic integer if it is a root of a polynomial with whole coefficients and leading coefficient $1$. If $\alpha$ and $\beta$ are algebraic integers, so are $\alpha+\beta$ and $\alpha\beta$.
+++
Let $\alpha=\alpha_1$ be a root of $f=\prod_{i=1}^m(x-\alpha_i)$ and $\beta=\beta_1$ a root of $g=\prod_{j=1}^n(x-\beta_j)$, both with whole coefficients. Consider $h=\prod_{i,j}(x-\alpha_i-\beta_j)$. A permutation of the $\alpha_i$ or of the $\beta_j$ only exchanges its factors. We use the theorem twice. For the letters $u_1,\dots,u_m$ and the ring $\mathbb{Z}[t_1,\dots,t_n]$ it says that the coefficients of $\prod_{i,j}(x-u_i-t_j)$ are polynomials in the elementary symmetric polynomials of the $u_i$, with coefficients in $\mathbb{Z}[t_1,\dots,t_n]$. There is only one such expression, so these coefficients are symmetric in the $t_j$. So they are polynomials in the elementary symmetric polynomials of the $t_j$ with whole coefficients. Put in $\alpha_i$ and $\beta_j$. So $h$ has whole coefficients, and $\alpha+\beta$ is a root. For $\alpha\beta$ take $\prod_{i,j}(x-\alpha_i\beta_j)$.
:::

Here one needs both halves of the theorem, that there is an expression and that there is only one. And one needs that it holds over a ring.

:::pause no
"$\frac12(t_1^2+t_2^2+t_3^2-s_1^2)$ has fractions as coefficients, so its expression in the $s_k$ needs fractions too." Is this so?
+++
No. It is $-s_2$. The fraction is there only in the way of writing. The polynomial itself has whole coefficients, and only this counts.
:::

::drills use

## How the proof goes

*The leading term.* Compare exponents as in a dictionary. In a symmetric polynomial the exponents of the leading term do not increase: $a_1\ge a_2\ge\dots\ge a_n$.

*A product with this leading term.* The leading term of $s_k$ is $t_1\cdots t_k$. So $s_1^{a_1-a_2}s_2^{a_2-a_3}\cdots s_n^{a_n}$ has the leading term $t_1^{a_1}\cdots t_n^{a_n}$. Subtract a multiple of it.

*It ends.* The leading exponents come later and later, and all their entries are at most $a_1$. There are only finitely many of this kind.

*Only one way.* Different products of the $s_k$ have different leading terms. So a sum of such products with coefficients other than $0$ is not $0$: the earliest of the leading terms occurs only once.

::proofs symmetric-two-halves

## Why these conditions?

| What if … | What happens |
| --- | --- |
| only the even permutations keep $p$ | For $n\ge2$ the product $\prod_{i<j}(t_i-t_j)$ is an example, if $2\ne0$ in $R$. It is no polynomial in the $s_k$. |
| $R$ is not commutative | Then already the coefficients of $\prod(x-\alpha_i)$ depend on the order. |
| one uses the sums of powers $p_1,\dots,p_n$ instead of the $s_k$ | Over $\mathbb{Q}$ this works too. Over $\mathbb{Z}$ it does not: $s_2=\frac12(p_1^2-p_2)$. |
| one wants fractions $\frac pq$ | A symmetric fraction is a quotient of two *symmetric* polynomials: multiply above and below by all other images of $q$. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write two-variables proof | Three questions to a cubic
Let $a,b,c$ be the roots of $x^3-s_1x^2+s_2x-s_3$ with whole $s_1,s_2,s_3$.

(a) Find the polynomial with the roots $a^2,b^2,c^2$.

(b) Find the polynomial with the roots $ab,ac,bc$. What do you notice for $s_3=1$, and why?

(c) Show that $(a+b)(a+c)(b+c)=s_1s_2-s_3$. When is one root the negative of another one?
+++ hint
For (c), write $a+b=s_1-c$.
+++
(a) $\sum a^2=s_1^2-2s_2$, $\sum a^2b^2=s_2^2-2s_1s_3$ and $a^2b^2c^2=s_3^2$. So it is $y^3-(s_1^2-2s_2)y^2+(s_2^2-2s_1s_3)y-s_3^2$.

(b) The sum is $s_2$, the sum of the products of pairs is $abc(a+b+c)=s_1s_3$, and the product is $s_3^2$. So it is $y^3-s_2y^2+s_1s_3y-s_3^2$. For $s_3=1$ it is $y^3-s_2y^2+s_1y-1$, the old polynomial with the coefficients in the reversed order up to signs. The reason: $ab=\frac1c$ in this case, so the new roots are the inverses of the old ones.

(c) $(s_1-c)(s_1-b)(s_1-a)$ is the value of the polynomial at $s_1$: $s_1^3-s_1^3+s_1s_2-s_3$. So two roots have the sum $0$ exactly if $s_3=s_1s_2$.
:::

:::write symmetric-in-part proof | Symmetric in all but one
Let $R$ be a commutative ring, and let $p\in R[t_1,\dots,t_n]$ be kept by all permutations that fix $t_1$. Show that $p$ is a polynomial in $t_1$ and $s_1,\dots,s_n$, and that one can choose it with a degree in $t_1$ smaller than $n$.
+++ hint
Use the theorem for $t_2,\dots,t_n$ over the ring $R[t_1]$. How are the elementary symmetric polynomials of $t_2,\dots,t_n$ expressed by $t_1$ and the $s_k$?
+++
Let $e_k$ be the elementary symmetric polynomials of $t_2,\dots,t_n$. By the theorem over the ring $R[t_1]$, $p$ is a polynomial in $e_1,\dots,e_{n-1}$ with coefficients in $R[t_1]$. A product of $k$ different variables contains $t_1$ or not, so $s_k=e_k+t_1e_{k-1}$, with $e_0=1$. So $e_1=s_1-t_1$, $e_2=s_2-t_1e_1$, and so on. Step by step each $e_k$ is a polynomial in $t_1$ and the $s_k$. So $p$ is one too.

As $t_1$ is a root of $\prod(x-t_i)$, we have $t_1^n=s_1t_1^{n-1}-s_2t_1^{n-2}+\dots\pm s_n$. With this rule one replaces all powers $t_1^m$ with $m\ge n$ by lower ones.
:::

::problem x.fld.equation.power-sums
