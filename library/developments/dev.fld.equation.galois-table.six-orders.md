---
id: dev.fld.equation.galois-table.six-orders
title: What is the group of an equation, if one has neither fields nor maps between them?
status: draft
commission: the reading "one-number-for-all-roots" of the inquiry "group-of-equation" in docs/proposals/levels
mathematics: dev.fld.equation.galois-table.six-orders/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.equation.resolvent, capability: apply}
  - {atom: fld.galois.correspondence, capability: apply}
---

Take any complex number $V$ with $V^6=-108$. Calculate from it

$$A_1=\frac{V^4}{18},\qquad A_2=\frac12\Bigl(V-\frac{V^4}{18}\Bigr),\qquad A_3=\frac12\Bigl(-V-\frac{V^4}{18}\Bigr) .$$

These are the three cube roots of $2$. Check the first one: $V^{12}=11664$ and $18^3=5832$.

There are six numbers $V$ to choose from. Put in one after the other. Each time the same three cube roots appear. But the order is a different one each time.

:::write guess line
Six numbers and six orders. For the roots of $x^3-7x+7$ there are three polynomials of this kind too, and again six numbers to put in. But these six are the roots of *two* irreducible equations over $\mathbb{Q}$, three of each. What do such lists of orders mean?
:::

## Where the three polynomials come from

The formulas look like magic. But $V$ is a simple thing: $V=A_2-A_3$. It is the difference of the second cube root and the third one. So to choose $V$ is to choose *two of the roots in order*. This can be done in six ways.

:::pause
Let $r_1,r_2,r_3$ be the three cube roots of $2$ in some order, and $V=r_2-r_3$. You know $r_1+r_2+r_3=0$ and $r_1r_2r_3=2$. Find $V^2$ and $V^4$ in terms of $r_1$.
+++
$r_2+r_3=-r_1$ and $r_2r_3=\frac2{r_1}=r_1^2$, since $r_1^3=2$. So $V^2=(r_2+r_3)^2-4r_2r_3=r_1^2-4r_1^2=-3r_1^2$, and $V^4=9r_1^4=18r_1$.
:::

So $r_1=\frac{V^4}{18}$. And the sum and the difference of $r_2$ and $r_3$ give the other two. Also $V^6=(-3r_1^2)^3=-27\cdot4=-108$. And no polynomial with rational coefficients of a degree smaller than $6$, except $0$, has the root $V$: the field $\mathbb{Q}(V)$ contains $r_1$, of degree $3$, and $\frac{V^3}6$, a square root of $-3$. So the degree of $V$ is a multiple of $3$ and of $2$. One number $V$ knows all three roots and their order.

## Choosing the number

Let $f\in K[x]$ have the degree $n$ and $n$ different roots $\alpha_1,\dots,\alpha_n$ in the field that they generate over $K$. We keep this condition from here on. Let us take an expression $c_1x_1+\dots+c_nx_n$ with coefficients $c_i$ in $K$. If one permutes the roots in it in all ways, one gets $n!$ numbers

$$V_\pi=c_1\alpha_{\pi(1)}+\dots+c_n\alpha_{\pi(n)} .$$

We want them to be all different. Not every choice does this.

:::pause
Go back to $x^3-2$ over $\mathbb{Q}$, and take the sum of two roots, $c=(1,1,0)$. Why is this a bad choice?
+++
The sum of two roots is the third one with the opposite sign. So there are only three different values instead of six. From $V=\alpha_1+\alpha_2$ one gets $\alpha_3=-V$, but the other two roots do not lie in $\mathbb{Q}(V)$, which is a field of degree $3$.
:::

Is there always a good choice? Over a finite field there may be none. For $x^3+x+1$ over $\mathbb{F}_2$, which has three different roots, two of the three coefficients $c_i$ are equal, and an exchange of these two places does not change the value. But if $K$ is infinite, almost every choice is good. Let $\pi\ne\rho$, and choose $i$ with $\pi(i)\ne\rho(i)$. $V_\pi=V_\rho$ is a linear equation for $(c_1,\dots,c_n)$. The vector with $1$ in the place $i$ and $0$ elsewhere does not satisfy it, because $\alpha_{\pi(i)}\ne\alpha_{\rho(i)}$. So the bad vectors lie in finitely many smaller subspaces of $K^n$, and [these do not fill the space][^cover].

[^cover]: [When is one element enough to generate an extension?](/read/dev.fld.galois.primitive.three-digits) There the same argument finds a generator of a field.

Now let $V=c_1\alpha_1+\dots+c_n\alpha_n$ be a good choice. Only the identity among the symmetries fixes $V$, since the others give another $V_\sigma$. So [$V$ generates the field][^generates] of all roots. In particular each root is a polynomial in $V$:

$$\alpha_i=A_i(V)\qquad\text{with }A_i\in K[y] .$$

[^generates]: In the correspondence between groups and fields the group of $K(V)$ is trivial, so $K(V)$ is the whole field. [Do the subgroups find every field in between?](/read/dev.fld.galois.correspondence.two-missing-fields)

## The table

Let $m$ be the irreducible polynomial over $K$ with the root $V$ and leading coefficient $1$. It is a factor of $\prod_\pi(X-V_\pi)$, whose coefficients are symmetric in the roots and lie in $K$. For $K=\mathbb{Q}$ one can find [the polynomials $m$ and $A_i$ and the group][^steps] in finitely many steps. Take the roots of $m$ one after the other. Put each root $V'$ into $A_1,\dots,A_n$, and write the results in a row.

[^steps]: Let $f$ have the leading coefficient $1$, and let $D$ be a common denominator of its coefficients. Then $D^nf(x/D)$ has integer coefficients, the leading coefficient $1$ and the roots $D\alpha_i$. If one has found $m_*$ and $A_{*,i}$ for it, with the same $c_i$, then $m(y)=D^{-k}m_*(Dy)$ with $k$ the degree of $m_*$, and $A_i(y)=\frac1DA_{*,i}(Dy)$. The group is the same. So let $f$ have integer coefficients from here on. Try vectors of integers until the $V_\pi$ are all different, that is, until $R=\prod_\pi(y-V_\pi)$ has no multiple root. The coefficients of $R$ are symmetric in the roots, so they are integers that one can calculate from $f$.
  *The factors.* By the lemma of Gauss each factor of $R$ over $\mathbb{Q}$ with leading coefficient $1$ has integer coefficients. Let $R=y^N+a_{N-1}y^{N-1}+\dots+a_0$ and $B=1+|a_0|+\dots+|a_{N-1}|$. No root of $R$ has an absolute value larger than $B$, since beyond it the first term is larger than all others together. A factor is a product of at most $N$ of the $y-V_\pi$, so its coefficients have absolute values of at most $(1+B)^N$. So only finitely many polynomials have to be tried, and a division tests each of them.
  *The polynomials for the roots.* Let $A_i$ be the polynomial of degree below $n!$ with $A_i(V_\pi)=\alpha_{\pi(i)}$ for *all* $\pi$. It is $A_i(y)=\sum_\pi\alpha_{\pi(i)}\prod_{\rho\ne\pi}\frac{y-V_\rho}{V_\pi-V_\rho}$, for at $y=V_\pi$ only one term is left. Let $\Delta$ be the product of all $(V_\pi-V_\rho)^2$, one factor for each pair. It is not $0$, and each denominator divides it. A permutation of the roots only permutes the terms of the sum. So $\Delta$ and the coefficients of $\Delta A_i$ are symmetric polynomials in the roots, and one can calculate them from $f$. Then divide by $\Delta$.
  *The group.* Choose any irreducible factor $m$ of $R$ and call one of its roots $V$. Number the roots of $f$ by $\alpha_i=A_i(V)$. Then $V_\pi=\sum_ic_iA_{\pi(i)}(V)$, and $\pi$ belongs to the group exactly if this is a root of $m$. So divide $m\bigl(\sum_ic_iA_{\pi(i)}(y)\bigr)$ by $m(y)$ for each $\pi$, and see whether the remainder is $0$. Another choice of the factor or of its root changes only the numbering.

::live fld-ask/table

:::atom fld.equation.galois-table | One number that knows all roots, and the table of the group
Let $K$ be an infinite field, and let $f\in K[x]$ have the degree $n$ and $n$ different roots $\alpha_1,\dots,\alpha_n$ in the field $L$ that they generate over $K$. Let the $n!$ numbers $V_\pi$ be different, and let $V$, $m$ and $A_1,\dots,A_n$ be as above. Then the rows
$$A_1(V'),\ A_2(V'),\ \dots,\ A_n(V'),$$
where $V'$ runs through the roots of $m$, are exactly the arrangements $\alpha_{\sigma(1)},\dots,\alpha_{\sigma(n)}$ of the roots with $\sigma$ in the group of $f$, each once. The degree of $m$ is the number of the elements of the group.
:::

The table itself uses no maps between fields, only polynomials over $K$ and their roots. It depends on $K$, because $m$ has to be irreducible over $K$. It is close to the way in which the group of an equation first appeared, in the writings of Galois. We prove that it gives the group that we know, the automorphisms over $K$ of the field of all roots. This group is called the *Galois group* of $f$, and the polynomial $m$, or the one with all values $V_\pi$ as roots, is called a *resolvent*.

:::pause
The roots of $m$ are the numbers $\sigma(V)$ with $\sigma$ in the group. Let $V'=\sigma(V)$. What is $A_i(V')$?
+++
$\sigma$ fixes the coefficients of $A_i$. So $A_i(\sigma(V))=\sigma(A_i(V))=\sigma(\alpha_i)=\alpha_{\sigma(i)}$.
:::

This is the whole proof. Since only the identity fixes $V$, the $\sigma(V)$ are all different, so each symmetry gives exactly one row.

::drills rows

## Why only the roots of an irreducible polynomial?

Let the choice be good. One can find the polynomial with *all* $n!$ values $V_\pi$ as its roots from the coefficients of $f$, since its coefficients are symmetric expressions in the roots. For $x^3-2$ and the difference it is $y^6+108$. If it is irreducible, there are [$n!$ rows][^table], and all permutations are symmetries. If not, each of its irreducible factors [has the same degree][^same], the number of the elements of the group. So to find *how many* symmetries there are, it is enough to factor this one polynomial.

[^table]: ![table]
  The six rows for $x^3-2$ over $\mathbb{Q}$. Over $\mathbb{Q}(\sqrt{-3})$ only the first three remain, or only the last three, depending on the choice of $V$.

[^same]: A symmetry that fixes some $V_\pi$ is the identity, because it moves the $n!$ different values as it moves the arrangements. So each orbit has as many elements as the group.

:::pause no
"Over $\mathbb{Q}(\sqrt{-3})$ the polynomial $y^6+108$ still has six roots, and each of them gives the three cube roots of $2$ in some order. So $x^3-2$ has six symmetries over this field too." Is that right?
+++
All six numbers give the three cube roots, this is true. But over $\mathbb{Q}(\sqrt{-3})$ the polynomial factors: $y^6+108=(y^3-6\sqrt{-3})(y^3+6\sqrt{-3})$. $V$ is a root of one factor, and only the roots of *this* factor belong to the table. They are $V$, $\omega V$ and $\omega^2V$ with $\omega=\frac{-1+\sqrt{-3}}2$. Three rows remain, and in them the roots go round.
:::

How does one see the difference without knowing the group? A relation between the roots with coefficients in the small field must hold in each row of the table. The number

$$\delta=(\alpha_1-\alpha_2)(\alpha_1-\alpha_3)(\alpha_2-\alpha_3)$$

is $\pm6\sqrt{-3}$ here. So over $\mathbb{Q}(\sqrt{-3})$ the sign of $\delta$ is a relation between the roots, and an exchange of two roots destroys it.

## How far does one get with it?

For the degree three the table is quickly written. For the degree four the polynomial of all values has the degree $24$, and for the degree five it has the degree $120$. The description says clearly *what* the group is, and over $\mathbb{Q}$ one can always find it in finitely many steps, as we have seen in the note above. But for calculating, [the prime numbers][^primes] and well-chosen questions are better tools.

[^primes]: [What does an equation modulo $2$ know about its complex roots?](/read/dev.fld.equation.prime-shows-element.two-discs)

It has another strength. It shows that there is nothing mysterious about the group. The symmetries are *the orders in which the roots may be listed*, so that every true relation between them, with coefficients in $K$, stays true.

:::pause
Let a relation $F(\alpha_1,\dots,\alpha_n)=0$ with $F$ over $K$ be given. Why does it hold in each row of the table?
+++
$F(A_1(y),\dots,A_n(y))$ is a polynomial over $K$ with the root $V$. So $m$ divides it. So it is $0$ for each root $V'$ of $m$.
:::

::drills use

## An equation of your own

Take [an equation of your own][^own] of degree four that is irreducible over $\mathbb{Q}$. Then its four roots are different, and there are $24$ orders of them. In the picture the roots have numbers. Each row below names the roots by their numbers.

[^own]: The equation $x^4+px^2+qx+r$ that you chose on another page about the group of an equation, if you did it in this browser. You can also choose one here.

:::pause
Take $x^4-2$ over $\mathbb{Q}$, so $p=q=0$ and $r=-2$. Number the roots so that $\alpha_2=-\alpha_1$. How many of the $24$ orders keep this equality? Why do they all belong to the group?
+++
The roots are $\pm\sqrt[4]2$ and $\pm i\sqrt[4]2$. The equality $\alpha_1+\alpha_2=0$ is a relation with rational coefficients, so each row of the table respects it: the second root of the row is the opposite of the first one. For the first place there are four choices. The second place is then settled, and for the other two places there are two choices. So $8$ orders keep the equality, and the group has at most $8$ elements. The field of all roots is $\mathbb{Q}(\sqrt[4]2,i)$, of degree $4\cdot2=8$. So the group has $8$ elements, and all these orders belong to it.
:::

::live fld-ask/own show=table

:::recall guess
This was your guess about the lists of orders. Compare it with the last sentences.
:::

:::write whole-proof proof | The table and the group, with nothing in front of you
Let $f\in K[x]$ have the degree $n$ and the $n$ different roots $\alpha_1,\dots,\alpha_n$, and let $L$ be the field that they generate over $K$. Let $V=c_1\alpha_1+\dots+c_n\alpha_n$ with $c_i\in K$, such that the numbers $V_\pi$ are all different. Prove that $L=K(V)$, and that the rows of the table are the arrangements of the roots by the elements of $G=\operatorname{Aut}(L/K)$, each once.
+++ hint
Which elements of $G$ fix $V$?
+++
$L$ is generated by all roots of a polynomial with different roots, so $L$ is Galois over $K$. Let $\sigma\in G$, $\sigma(\alpha_i)=\alpha_{\sigma(i)}$. Then $\sigma(V)=\sum c_i\alpha_{\sigma(i)}=V_\sigma$. As the $V_\pi$ are different, $\sigma(V)=V$ only for $\sigma=1$. So the group of $L$ over $K(V)$ is trivial, and by the correspondence $K(V)=L$. So there are $A_i\in K[y]$ with $\alpha_i=A_i(V)$.

The polynomial $\prod_{\sigma\in G}(y-\sigma(V))$ has coefficients that $G$ fixes, so they lie in $K$. Each polynomial over $K$ with the root $V$ has all $\sigma(V)$ as roots, and these are different. So this product is the minimal polynomial $m$ of $V$. Its roots are the $\sigma(V)$. As $\sigma$ fixes the coefficients of $A_i$, we get $A_i(\sigma(V))=\sigma(A_i(V))=\alpha_{\sigma(i)}$. So the root $\sigma(V)$ gives the row $\alpha_{\sigma(1)},\dots,\alpha_{\sigma(n)}$. Different $\sigma$ give different rows, because the roots are different.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If only the identity of the group fixes the number $V$, then each root is a polynomial in $V$. If all $n!$ values $V_\pi$ are different, then $V$ knows the order of the roots too.
- The group is a table: put all roots of the irreducible equation of $V$ into the polynomials that give the roots.
- The size of the group is the degree of this equation. It can be found by factoring one large polynomial.
- The allowed orders are those in which every true relation between the roots stays true.
:::

## Problems

::problem x.fld.equation.table

:::write rows-are-a-group proof | The rows form a group, by division alone
Let $f$, $V$, $m$ and the $A_i$ be as in the text. Now use *no* automorphisms, only that $m$ is irreducible over $K$ and has the root $V$.

(a) Let $V'$ be a root of $m$. Show that $A_1(V'),\dots,A_n(V')$ are the roots of $f$ in some order, and that $V'=c_1A_1(V')+\dots+c_nA_n(V')$.

So the row of $V'$ defines a permutation $\sigma$ by $A_i(V')=\alpha_{\sigma(i)}$, and $V'=V_\sigma$. Let $S$ be the set of these permutations.

(b) Let $\sigma,\tau\in S$. Show that $\sigma\tau\in S$. So $S$ is a group.
+++ hint
In (a), which polynomials over $K$ have the root $V$? All of them are divisible by $m$.
+++ hint
In (b), write $V_\tau$ as a polynomial in $V$, namely $B(V)$ with $B=\sum_ic_iA_{\tau(i)}$.
+++
(a) $f(A_i(y))$ is a polynomial over $K$ with the root $V$. So $m$ divides it, and $f(A_i(V'))=0$. For $i\ne j$ the polynomial $A_i-A_j$ does not have the root $V$. So $m$ does not divide it, and as $m$ is irreducible, $m$ and $A_i-A_j$ have no common root. So $A_i(V')\ne A_j(V')$. So we get $n$ different roots of $f$, and these are all. Finally $y-\sum_ic_iA_i(y)$ has the root $V$, so it is divisible by $m$, and it is $0$ for $V'$ too.

(b) Let $B=\sum_ic_iA_{\tau(i)}$. Then $B(V)=\sum_ic_i\alpha_{\tau(i)}=V_\tau$. This is a root of $m$, as $\tau\in S$. So $m(B(y))$ has the root $V$, and it is divisible by $m$. So it is $0$ for the root $V_\sigma$ of $m$: the number $B(V_\sigma)$ is a root of $m$. By definition $A_j(V_\sigma)=\alpha_{\sigma(j)}$ for all $j$, so
$$B(V_\sigma)=\sum_ic_iA_{\tau(i)}(V_\sigma)=\sum_ic_i\alpha_{\sigma(\tau(i))}=V_{\sigma\tau} .$$
So $V_{\sigma\tau}$ is a root of $m$. By (a) its row is an arrangement $\alpha_{\rho(1)},\dots,\alpha_{\rho(n)}$ with $V_\rho=V_{\sigma\tau}$. As the $V_\pi$ are different, $\rho=\sigma\tau$. So $\sigma\tau\in S$. A finite non-empty set of permutations that contains all products is a group.
:::

:::write relation-test proof | Orders that keep all relations
Let $K$ be an infinite field, let $f\in K[x]$ have the degree $n$ and the $n$ different roots $\alpha_1,\dots,\alpha_n$, and let $\pi$ be a permutation of $1,\dots,n$. Show that these two statements are equivalent.

(a) $\pi$ is a row of the table.

(b) Whenever $F(\alpha_1,\dots,\alpha_n)=0$ for a polynomial $F$ over $K$, then $F(\alpha_{\pi(1)},\dots,\alpha_{\pi(n)})=0$.

Conclude that the table does not depend on the choice of the numbers $c_i$.
+++ hint
For the way from (b) to (a), take the relation $m(c_1\alpha_1+\dots+c_n\alpha_n)=0$.
+++
From (a) to (b): let $\pi$ be the row of the root $V'$, so $A_i(V')=\alpha_{\pi(i)}$. The polynomial $F(A_1(y),\dots,A_n(y))$ has the root $V$, so $m$ divides it, and it is $0$ for $V'$. This is $F(\alpha_{\pi(1)},\dots,\alpha_{\pi(n)})=0$.

From (b) to (a): let $F=m(c_1x_1+\dots+c_nx_n)$. Then $F(\alpha_1,\dots,\alpha_n)=m(V)=0$. So $m(V_\pi)=0$. So $V_\pi$ is a root of $m$. Its row consists of the roots in some order $\rho$ in the table, and $V_\pi=\sum_ic_iA_i(V_\pi)=V_\rho$, because $y-\sum_ic_iA_i(y)$ is divisible by $m$. As the $V_\pi$ are different, $\rho=\pi$. So $\pi$ is a row.

The numbers $c_i$ do not occur in (b). So the set of the rows does not depend on them.
:::
