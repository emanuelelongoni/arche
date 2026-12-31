---
id: dev.fld.adjoin.reciprocity.three-and-three
title: Does a root of one equation help with another?
status: draft
commission: the reading "how-degrees-multiply" of the inquiry "adjoin" in docs/proposals/levels
mathematics: dev.fld.adjoin.reciprocity.three-and-three/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.extensions.one-element, capability: apply}
  - {atom: fld.extensions.product-basis, capability: apply}
  - {atom: ring.ideals.polynomial-pid, capability: apply}
---

The polynomial $X^6+108$ does not factor over the rational numbers. Now allow one more number, $c$ with $c^3=2$. At once there are three factors:

$$X^6+108=(X^2+3c^2)(X^2+3cX+3c^2)(X^2-3cX+3c^2) .$$

You can check it. The last two factors have the product $X^4-3c^2X^2+9c^4$. Multiply this by $X^2+3c^2$, and only $X^6+27c^6$ remains. And $27c^6=27\cdot4=108$.

But who would have looked for this? What has a cube root of $2$ to do with a sixth root of $-108$?

Try the opposite question. Give the rational numbers one root $a$ of $X^6+108$, no matter which. How many of the three complex cube roots of $2$ does the new field $\mathbb{Q}(a)$ contain?

:::write guess line
None, one, two or three? Guess, and say in half a line why.
:::

## A lucky calculation

The first factor gives a hint. If $a^2=-3c^2$, then $a^4=9c^4=18c$. So $c$ could be calculated from $a$, as $\frac{a^4}{18}$. This was only for a root of the first factor. But let us take *any* root $a$ of $X^6+108$ and put

$$c=\frac{a^4}{18}.\qquad\text{Then}\qquad c^3=\frac{a^{12}}{18^3}=\frac{108^2}{5832}=2 .$$

So $\mathbb{Q}(a)$ contains a cube root of $2$. And there is more. We have $c^2=\frac{a^8}{324}=\frac{a^6}{324}\,a^2=-\frac{a^2}3$, and so $\left(\frac ac\right)^2=-3$. The field contains a [square root of $-3$][^hexagon] too. Call it $s=\frac ac$.

[^hexagon]: ![hexagon]
  The six roots of $X^6+108$ and, inside, the three cube roots of $2$. The root $a$ is drawn dark, and $c=\frac{a^4}{18}$ as well. The angle from $c$ to $a$ is a right one, as $s$ is a square root of $-3$.

With $s$ we have $\omega=\frac{-1+s}2$, and $\omega^2+\omega+1=\frac{s^2+3}4=0$. So $\omega^3=1$ and $\omega\ne1$. The three numbers $c$, $\omega c$, $\omega^2c$ are different and have the cube $2$.

So the answer is: all three.

:::pause
We have not shown yet that $X^6+108$ is irreducible over $\mathbb{Q}$. What do $c$ and $s$ tell us about the degree of $\mathbb{Q}(a)$?
+++
$X^3-2$ has no rational root, so it is irreducible, and $c$ has degree $3$ over $\mathbb{Q}$. The number $s$ has degree $2$. [Both degrees divide][^divide] the degree of $\mathbb{Q}(a)$, and so $6$ divides it. But $a$ is a root of a polynomial of degree $6$. So $[\mathbb{Q}(a):\mathbb{Q}]=6$, and $X^6+108$ is the minimal polynomial of $a$.
:::

[^divide]: If $K\subseteq M\subseteq L$ and $[L:K]$ is finite, both steps are finite, and the products of their basis elements form a basis of $L$ over $K$. So $[L:K]=[L:M]\,[M:K]$. [What does a small field see in a larger one?](/read/dev.fld.extensions.finite-domain.room-to-divide)

Now compare the two sides. A root of $X^6+108$ breaks $X^3-2$ into *three* factors, of degrees $1,1,1$. A root of $X^3-2$ breaks $X^6+108$ into *three* factors, of degrees $2,2,2$.

Perhaps this is an accident. It came out of a calculation that nobody could have foreseen. So let us look for a reason that needs no luck.

:::pause no
"If $\mathbb{Q}(a)$ contains a root of the second polynomial, then $\mathbb{Q}(c)$ contains a root of the first." Is this the reason?
+++
It is not even true here. A root of $X^6+108$ has degree $6$, and $\mathbb{Q}(c)$ has degree $3$. There is no room for it. What agrees on the two sides is not who contains whom. It is the *number* of pieces.
:::

## A table of pairs

Let $f$ and $g$ be two irreducible polynomials over $\mathbb{Q}$, of degrees $m$ and $n$. In $\mathbb{C}$ they have $m$ and $n$ [different roots][^different]. Draw a table with a row for each root $a$ of $f$ and a column for each root $b$ of $g$. A cell is a pair $(a,b)$.

[^different]: An irreducible polynomial over a field of characteristic $0$ has no multiple root in any extension. [When can two roots of an irreducible polynomial coincide?](/read/dev.fld.embeddings.perfect.roots-coincide)

Two people who can write down only rational equations look at the table. They cannot tell the rows apart, since all roots of $f$ satisfy the same rational equations. Nor can they tell the columns apart. But they may be able to tell some *pairs* apart. For $X^6+108$ and $X^3-2$ the equation $18\,b=a^4$ is true for exactly one $b$ in each row, and false for the two others. Give two pairs [the same colour][^colours] if they satisfy the same equations $h(a,b)=0$, where $h$ is a polynomial in two letters with rational coefficients.

[^colours]: ![colours]
  Six rows for the roots of $X^6+108$, three columns for the cube roots of $2$. In each row each colour stands once, in each column twice.

What does one see along a row? There $a$ stays the same. An equation $h(a,b)=0$ is then an equation for $b$ alone, with coefficients in $\mathbb{Q}(a)$. So two cells $(a,b)$ and $(a,b')$ have the same colour exactly if $b$ and $b'$ satisfy the same equations over $\mathbb{Q}(a)$. This means that they are roots of the same irreducible factor of $g$ over $\mathbb{Q}(a)$. So

- the colours in the row of $a$ are the factors $g_1,\dots,g_r$ of $g$ over $\mathbb{Q}(a)$,
- and the colour that belongs to $g_i$ stands $\deg g_i$ times in this row.

:::pause
Take one colour. Does it occur in every row, and the same number of times in each? Let $a'$ be another root of $f$. How can one get from the row of $a$ to that of $a'$?
+++
There is an embedding of $\mathbb{Q}(a)$ into $\mathbb{C}$ with $a\mapsto a'$. It sends the coefficients of $g_i$ to those of a polynomial $g_i'$ over $\mathbb{Q}(a')$. The $g_i'$ are the irreducible factors of $g$ over $\mathbb{Q}(a')$, with the same degrees.

Let $b$ be a root of $g_i$ and $b'$ one of $g_i'$. Then the embedding extends to $\mathbb{Q}(a,b)$ with $b\mapsto b'$, [because $b'$ is a root of the carried minimal polynomial](/read/dev.fld.embeddings.splitting-unique.no-preferred-root). It keeps rational equations, and so does its inverse on the image. So $(a',b')$ has the colour of $(a,b)$. The colour of $g_i$ stands in the new row $\deg g_i'=\deg g_i$ times.
:::

So each row contains every colour, and as often as every other row does. Down a column everything is the same, with the roles exchanged. The colours in the column of $b$ are the factors of $f$ over $\mathbb{Q}(b)$. Now count the cells of one colour in the whole table, once by rows and once by columns.

:::atom fld.adjoin.reciprocity | Help is mutual
Let $f$ and $g$ be monic irreducible polynomials over $\mathbb{Q}$, of degrees $m$ and $n$. Let $a$ be a root of $f$ and $b$ a root of $g$.

Then $g$ has as many irreducible factors over $\mathbb{Q}(a)$ as $f$ has over $\mathbb{Q}(b)$. The factors $g_1,\dots,g_r$ of the one and $f_1,\dots,f_r$ of the other can be numbered so that for every $i$

$$m\cdot\deg g_i=n\cdot\deg f_i .$$
:::

This is known as Dedekind's reciprocity theorem. Both sides of the equation are the number of cells with the colour $i$. For $X^6+108$ and $X^3-2$ it says $6\cdot1=3\cdot2$, three times.

::live fld-adjoin/pairs

::drills degrees

## Pieces of the common divisor

Which numbers of pieces are possible at all? Let $d$ be the greatest common divisor of $m$ and $n$. From $m\deg g_i=n\deg f_i$ we get $\frac md\deg g_i=\frac nd\deg f_i$. The numbers $\frac md$ and $\frac nd$ have no common divisor except $1$. So $\frac nd$ divides $\deg g_i$. Write

$$\deg g_i=k_i\cdot\frac nd ,\qquad\text{and then}\qquad\deg f_i=k_i\cdot\frac md .$$

The degrees of all $g_i$ have the sum $n$. So

$$k_1+k_2+\dots+k_r=d .$$

This is all the help that there can be: *the greatest common divisor of the degrees is written as a sum.* For $6$ and $3$ it is $3=1+1+1$. If $d=1$, there is only one way to do it, with one summand. So we have proved, without looking at any coefficient:

:::atom fld.adjoin.reciprocity | Degrees without a common divisor
If $m$ and $n$ have no common divisor except $1$, then $g$ stays irreducible over $\mathbb{Q}(a)$, and $f$ stays irreducible over $\mathbb{Q}(b)$.
:::

A common divisor greater than $1$ does not exclude help, but it does not promise it either. For $X^2-2$ and $X^2-3$ we have $d=2$, but $\sqrt3$ is not in $\mathbb{Q}(\sqrt2)$. So here $2$ is written as the sum with the one summand $2$.

::drills divisor

## Ask the easier question

Is $X^{10}-6X+3$ irreducible over $\mathbb{Q}(i)$? Over $\mathbb{Q}$ it is, [by Eisenstein's criterion][^eisenstein] for the prime $3$. But over $\mathbb{Q}(i)$ there could be two factors of degree $5$, and one would have to look for them among polynomials with complex coefficients.

[^eisenstein]: A nonconstant monic polynomial with integer coefficients is irreducible over $\mathbb{Q}$ if a prime $p$ divides all its coefficients except the first, and $p^2$ does not divide the constant one. [The criterion](/atom/ring.reduction.eisenstein) excludes factors of smaller degree over $\mathbb{Z}$. Since the polynomial is monic, [the lemma of Gauss](/atom/ring.content.transfer) carries this over to $\mathbb{Q}$.

Exchange the roles. Over $\mathbb{Q}(i)$ the polynomial has as many factors as $X^2+1$ has over $\mathbb{Q}(a)$, where $a$ is a root of our polynomial, *any* root. Its value at $0$ is $3$ and at $1$ it is $-2$. So it has a real root, and we take this one for $a$. Then $\mathbb{Q}(a)$ consists of real numbers. No real number has the square $-1$, so $X^2+1$ has one factor there. Hence $X^{10}-6X+3$ has one factor over $\mathbb{Q}(i)$.

[A question about degree ten][^exchange] has become a question about degree two.

[^exchange]: *The habit.* Let $b$ be algebraic over $\mathbb{Q}$, and let $f$ be irreducible over $\mathbb{Q}$. If you are to factor $f$ over $\mathbb{Q}(b)$, look first how the minimal polynomial of $b$ over $\mathbb{Q}$ breaks over $\mathbb{Q}(a)$, where $a$ is a root of $f$. The number of pieces is the same. Often one of the two questions is easy.

It works in the other direction too. Let $z$ be a root of $X^4+1$, so $z^4=-1$. The field $\mathbb{Q}(z)$ contains $z^2$, whose square is $-1$. It contains $z+z^{-1}$ with the square $z^2+2+z^{-2}=2$, since $z^{-2}=-z^2$. And it contains $z-z^{-1}$ with the square $-2$. So $X^2+1$, $X^2-2$ and $X^2+2$ all fall into two pieces over $\mathbb{Q}(z)$. Now $X^4+1$ is irreducible over $\mathbb{Q}$, [as one sees after a shift][^shift]. Therefore it must fall into two pieces of degree $2$ over each of the three small fields. Knowing this, one finds them soon:

$$\begin{aligned}X^4+1&=(X^2+i)(X^2-i)\\&=(X^2+\sqrt2X+1)(X^2-\sqrt2X+1)\\&=(X^2+\sqrt{-2}X-1)(X^2-\sqrt{-2}X-1) .\end{aligned}$$

[^shift]: With $X+1$ in the place of $X$ it becomes $X^4+4X^3+6X^2+4X+2$, and Eisenstein's criterion applies with the prime $2$. A factorisation of $X^4+1$ would give one of the shifted polynomial.

::drills exchange

## One ring, read twice

The table has a weakness. It needs all roots of both polynomials in one large field, here $\mathbb{C}$, and it needs them to be different. The theorem speaks only of $\mathbb{Q}(a)$ and $\mathbb{Q}(b)$. Is there a place where a root of $f$ and a root of $g$ live together, and nothing is said about how they are related?

There is one, if we do not insist on a field. Let $K$ now be any field and $f,g$ irreducible over $K$. Take two letters and impose the two equations, and no third one:

$$R=K[X,Y]/(f(X),\,g(Y)) .$$

Two equations may be [imposed one after the other][^order], in any order. If $f(X)=0$ comes first, $K[X]$ becomes the field $K(a)$, with $a$ for the class of $X$, and then

$$R\cong K(a)[Y]/(g(Y)) .$$

If $g(Y)=0$ comes first, we get $R\cong K(b)[X]/(f(X))$. So [the same ring][^twice] can be read in two ways, and it does not know which root came first.

[^order]: Dividing by the ideal of two elements is the same as dividing by the first and then by the class of the second. [Which maps leave a quotient, and which ideals does it have?](/read/dev.ring.quotient.kill.maps-out)

[^twice]: ![twice]
  From the top, each step down imposes one equation. Left first $f$, right first $g$. Below them is the same ring, and below it the fields $R/M_i$, on which both ways agree.

What are the maximal ideals of $R$? In the first reading the ideals of $R$ are the ideals of $K(a)[Y]$ that contain $g$. Each of them is generated by a divisor of $g$, and the maximal ones by the irreducible divisors $g_1,\dots,g_r$. In the second reading they belong to the irreducible divisors $f_1,\dots,f_s$ of $f$ over $K(b)$. But it is one ring. So $r=s$. Number the factors so that $g_i$ and $f_i$ give the same maximal ideal $M_i$.

:::pause
Calculate the dimension of $R/M_i$ over $K$ in both readings.
+++
In the first reading $R/M_i\cong K(a)[Y]/(g_i)$. This has dimension $\deg g_i$ over $K(a)$, and $K(a)$ has dimension $m$ over $K$. So the dimension is $m\deg g_i$. In the second reading it is $n\deg f_i$. So $m\deg g_i=n\deg f_i$.
:::

In the opening, $R$ has dimension $18$, and it has three maximal ideals. Each $R/M_i$ is a field of dimension $6$.

This is the same argument as before. A colour was a list of all equations $h(a,b)=0$ that hold for a pair, and [such a list is a maximal ideal][^ideal]. But now nobody needs to have seen the roots.

[^ideal]: For the table we have $K=\mathbb{Q}$ again. Let $a,b$ be complex roots of $f$ and $g$. The map $R\to\mathbb{C}$ with $X\mapsto a$ and $Y\mapsto b$ has the image $\mathbb{Q}(a,b)$, a field. So its kernel, the set of all $h$ with $h(a,b)=0$, is maximal. Two pairs have the same colour exactly if they have the same kernel.

::proofs cells-or-dimensions

A ring can also see something that a table of different roots cannot. In characteristic $p$ a factor may occur several times. The full statement says that this, too, is mutual.

:::atom fld.adjoin.reciprocity | Over every field
Let $f,g$ be monic irreducible polynomials over a field $K$, of degrees $m$ and $n$, let $a$ be a root of $f$ and $b$ a root of $g$. Let

$$g=g_1^{e_1}\cdots g_r^{e_r}\ \text{ over }K(a),\qquad f=f_1^{d_1}\cdots f_s^{d_s}\ \text{ over }K(b)$$

with different monic irreducible factors. Then $r=s$, and with a suitable numbering $m\deg g_i=n\deg f_i$ and $e_i=d_i$ for every $i$.
:::

The exponents can be read off from the ring as well: compare the dimensions of [$R/M_i^N$ for a large $N$][^powers]. So the sum becomes $e_1k_1+\dots+e_rk_r=d$. And the statement on degrees without a common divisor remains true over every field.

[^powers]: In the first reading $M_i^N$ belongs to the ideal generated by $g_i^N$ and $g$ in $K(a)[Y]$, that is, by $g_i^{e_i}$ if $N\ge e_i$. So $R/M_i^N$ has dimension $m\,e_i\deg g_i$. In the second reading it is $n\,d_i\deg f_i$. As $m\deg g_i=n\deg f_i$, we get $e_i=d_i$.

::drills ring

:::recall guess
This was your guess about $\mathbb{Q}(a)$. Would you now find the answer without the lucky calculation, if you knew only the three factors at the very beginning?
:::

:::write whole-proof proof | One ring, read twice, with nothing in front of you
Let $K$ be a field, and let $f,g$ be irreducible polynomials over $K$ of degrees $m$ and $n$. Let $a$ be a root of $f$ and $b$ a root of $g$, each in some extension of $K$. Prove that $g$ has as many different monic irreducible factors over $K(a)$ as $f$ has over $K(b)$, and that they can be numbered so that $m\deg g_i=n\deg f_i$.
+++ hint
In which ring are there a root of $f$ and a root of $g$, and no further equation?
+++ hint
What are the maximal ideals of $F[Y]/(g)$, if $F$ is a field?
+++
Let $R=K[X,Y]/(f(X),g(Y))$. Since $K[X]/(f)\cong K(a)$ by $X\mapsto a$, dividing first by $f(X)$ and then by $g(Y)$ gives $R\cong K(a)[Y]/(g)$. In the other order one gets $R\cong K(b)[X]/(f)$.

The ideals of $K(a)[Y]/(g)$ correspond to the ideals of $K(a)[Y]$ that contain $g$. As $K(a)$ is a field, each of these is generated by one monic divisor of $g$, and larger ideals belong to smaller divisors. So the maximal ideals correspond to the monic irreducible factors $g_1,\dots,g_r$ of $g$. In the same way the maximal ideals of $K(b)[X]/(f)$ correspond to the monic irreducible factors $f_1,\dots,f_s$ of $f$. Both rings are $R$, so $r=s$, and we number the factors so that $g_i$ and $f_i$ belong to the same maximal ideal $M_i$ of $R$.

Then $R/M_i\cong K(a)[Y]/(g_i)$ has dimension $\deg g_i$ over $K(a)$, and so dimension $m\deg g_i$ over $K$. Also $R/M_i\cong K(b)[X]/(f_i)$ has dimension $n\deg f_i$ over $K$. So $m\deg g_i=n\deg f_i$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Let $f$ and $g$ be irreducible over the same field. To factor $f$ over the field of a root of $g$, ask first how $g$ factors over the field of a root of $f$. The number of different pieces is the same.
- The degrees exclude many patterns: their greatest common divisor is written as a sum. They do not say which of the other patterns occur. If the greatest common divisor is $1$, nothing falls apart.
- "Mutual" does not mean that each field contains a root of the other polynomial. A large field may hold what a small one has no room for.
- If two things are to be treated alike, look for a place that holds both and prefers neither. Then read it twice.
- Not every such place is a field. A ring that is no field can be the better home.
:::

## Problems

::problem x.fld.adjoin.easy-side

:::write quadratics-and-cubics proof | Small degrees do not help a prime
Let $p$ be a prime number, and let $f$ be an irreducible polynomial of degree $p$ over a field $K$. Let

$$K=K_0\subseteq K_1\subseteq\dots\subseteq K_t$$

be fields such that $K_j$ is generated over $K_{j-1}$ by a root of a nonconstant polynomial of degree less than $p$ over $K_{j-1}$.

(a) Show that $f$ is irreducible over $K_t$.

(b) Show that no cube root of $2$ can be written with rational numbers, the four operations and square roots, however many of them stand inside one another. The square roots may be complex.

(c) In (a), replace "prime number $p$" by "number $n$", and "less than $p$" by "less than $n$". Is the statement still true?
+++ hint
In one step, the root that is adjoined has a minimal polynomial. What is its degree at most? What has this degree in common with $p$?
+++
(a) By induction it is enough to go from $K_{j-1}$ to $K_j$. Let $f$ be irreducible over $K_{j-1}$, and let $K_j=K_{j-1}(b)$. The minimal polynomial of $b$ over $K_{j-1}$ has a degree $n$ with $1\le n<p$. As $p$ is prime, $p$ and $n$ have no common divisor except $1$. So $f$ stays irreducible over $K_{j-1}(b)=K_j$.

(b) A number that can be written in this way lies in the last field $K_t$ of such a chain with $K=\mathbb{Q}$, where in each step a root of some $X^2-u$ with $u\in K_{j-1}$ is adjoined. The polynomial $X^3-2$ has no rational root, so it is irreducible over $\mathbb{Q}$. By (a) with $p=3$ it is irreducible over $K_t$. As its degree is greater than $1$, it has no root in $K_t$.

(c) No. Take $n=4$ and $f=X^4+1$ over $\mathbb{Q}$, which is irreducible. After a root of $X^2+1$ has been adjoined, $f$ falls into two factors.
:::

:::write two-cubics proof | Two cubics
Let $f$ and $g$ be irreducible polynomials of degree $3$ over $\mathbb{Q}$, let $a$ be a root of $f$ and $b$ a root of $g$ in $\mathbb{C}$.

(a) Which possibilities does the theorem leave for the degrees of the factors of $g$ over $\mathbb{Q}(a)$? Show that the factors of $f$ over $\mathbb{Q}(b)$ have the same degrees.

(b) Give an example of each possibility. You may use that $X^3-3X+1$ is irreducible over $\mathbb{Q}$, and that with a root $x$ also $x^2-2$ is a root.

(c) Suppose that $g$ is not irreducible over $\mathbb{Q}(a)$. Show that $\mathbb{Q}(a)=\mathbb{Q}(b')$ for some root $b'$ of $g$.
+++ hint
For the possibility that nothing falls apart, compare $\mathbb{Q}(\sqrt[3]2)$ with the field of a root of $X^3-3X+1$. Which of the two polynomials $X^3-2$ and $X^3-3X+1$ has all its three roots in the field that one of its roots generates over $\mathbb{Q}$?
+++
(a) Here $m=n=d=3$, and $3$ is to be written as a sum: $3$, or $1+2$, or $1+1+1$. As $m=n$, the equation $m\deg g_i=n\deg f_i$ says $\deg g_i=\deg f_i$.

(b) *One, two.* Take $f=g=X^3-2$ and $a=\sqrt[3]2$. In $\mathbb{Q}(a)$, a field of real numbers, there is only one cube root of $2$, since the two others are not real. So the degrees are $1$ and $2$. If one wants different polynomials, $X^3-4$ will do for $g$, with the root $a^2$.

*One, one, one.* Take $f=g=X^3-3X+1$. With a root $x$ the field $\mathbb{Q}(x)$ contains the root $x^2-2$. It is not $x$, because $x^2-x-2=0$ has only the solutions $2$ and $-1$, and $x$ is not rational. With two linear factors there is a third.

*Three.* Take $f=X^3-2$ and $g=X^3-3X+1$. Suppose that $g$ had a factor of degree $1$ over $\mathbb{Q}(\sqrt[3]2)$, that is, a root $x$ in this field. As $x$ has degree $3$, $\mathbb{Q}(x)=\mathbb{Q}(\sqrt[3]2)$. Then $X^3-2$ would have as many factors over $\mathbb{Q}(x)$ as $g$ has over $\mathbb{Q}(\sqrt[3]2)=\mathbb{Q}(x)$, which are three. But we have just seen that it has only two. So $g$ has no factor of degree $1$, and hence it is irreducible over $\mathbb{Q}(\sqrt[3]2)$.

(c) If $g$ is not irreducible, one of the factors has degree $1$ by (a). So $\mathbb{Q}(a)$ contains a root $b'$ of $g$. Both $\mathbb{Q}(b')$ and $\mathbb{Q}(a)$ have degree $3$ over $\mathbb{Q}$, and the first lies in the second. So they are equal.
:::
