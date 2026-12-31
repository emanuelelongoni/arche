---
id: dev.fld.equation.other-roots.a-formula-for-two
title: If you know one root of a cubic equation, do you know the others?
status: draft
commission: the reading "what-cubic-show" of the inquiry "group-of-equation" in docs/proposals/levels
mathematics: dev.fld.equation.other-roots.a-formula-for-two/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.equation.values, capability: apply}
  - {atom: fld.galois.equivalent, capability: apply}
  - {atom: grp.permutations.sign, capability: apply}
---

Two equations that differ in one number:

$$x^3-7x+7=0\qquad\text{and}\qquad x^3-7x+5=0 .$$

Both have [three real roots, and none of the six is a fraction][^six]. For the first equation there is a formula. If $a$ is one root, then the other two are

$$3a^2+4a-14\qquad\text{and}\qquad-3a^2-5a+14 .$$

Try it with the approximation $a\approx1.35690$. For the second equation there is no formula of this kind: no root is a *polynomial* in another one with rational coefficients.

[^six]: At $-4,\,0,\,\frac32,\,3$ both polynomials have the signs $-,+,-,+$. So each has a root in each of the three gaps. A rational root would be a whole number that divides $7$ or $5$, and none of these numbers is a root.

:::write guess line
Somebody gives you another equation, $x^3-7x-6$ or $x^3-9x+9$, and asks whether there is such a formula. What would you calculate? Guess first, even if it is only a feeling.
:::

## What is left after one root

If one root $a$ of $x^3-7x+7$ is known, one can divide by $x-a$:

$$x^3-7x+7=(x-a)\bigl(x^2+ax+a^2-7\bigr) .$$

So the other two roots satisfy a quadratic equation. They are $\frac12\bigl(-a\pm\sqrt{28-3a^2}\bigr)$. This is a formula, but it contains a square root. Is $28-3a^2$ the square of a polynomial in $a$ with rational coefficients?

:::pause
In the formula of the opening the difference of the other two roots is $6a^2+9a-28$. Check that its square is $28-3a^2$. Use $a^3=7a-7$ to get rid of high powers.
+++
$a^4=7a^2-7a$. So $(6a^2+9a-28)^2=36a^4+108a^3+(81-336)a^2-504a+784$, and this is
$$\begin{aligned}(252a^2-252a)&+(756a-756)\\-255a^2-504a+784&=-3a^2+28 .\end{aligned}$$
:::

So the formula is right. But where does it come from? And how could one know in advance that such a square root exists? For the second equation $28-3a^2$ stands under the root as well, and there it is no square in $\mathbb{Q}(a)$. (In the real numbers it is one for both equations, namely that of $b-c$.) We need a question that does not begin with one root. *All three roots must be treated alike.*

## A product that can change only its sign

Let $a,b,c$ be the three roots, and let

$$\delta=(a-b)(a-c)(b-c) .$$

If one exchanges $a$ and $b$, the first factor changes its sign, and the other two change places. So $\delta$ becomes $-\delta$. Every permutation of the three roots turns $\delta$ into $\delta$ or $-\delta$, and [which of the two][^sign] is the sign of the permutation. So $\delta^2$ does not change at all. It is a symmetric expression, and [its value is known][^known]:

$$D=\delta^2=-4p^3-27q^2\qquad\text{for }x^3+px+q .$$

This number is called the *discriminant*. For our two equations it is

$$4\cdot343-27\cdot49=49\qquad\text{and}\qquad4\cdot343-27\cdot25=697 .$$

[^sign]: [What is the sign of a permutation?](/read/dev.grp.permutations.sign.twenty-five-exchanges) The identity and the two cycles of all three roots are even, and the three exchanges are odd.

[^known]: [What can one know about the roots of an equation without finding them?](/read/dev.fld.equation.symmetric.whole-sums) To find the formula, note that every term of $\delta^2$ has the degree $6$ in the roots, $p$ has the degree $2$ and $q$ the degree $3$. So $D=up^3+vq^2$ with fixed numbers $u,v$. The roots $1,-1,0$ give $4=-u$, and $1,1,-2$ give $0=-27u+4v$.

$49$ is a square, and $697=17\cdot41$ is not. For the first equation $\delta=\pm7$ is *rational*, although it is made of three numbers that are not.

:::pause
Let $a,b,c$ be the three different roots of $x^3+px+q$ with rational $p$ and $q$, and let $\delta$ be rational. Find the other two roots from $a$. You know $b+c=-a$, and you want $b-c$. What is $(a-b)(a-c)$?
+++
From $x^3+px+q=(x-a)(x-b)(x-c)$ one gets by taking the derivative at $a$ that $(a-b)(a-c)=3a^2+p$. This is not $0$, because the roots are different. So $b-c=\frac\delta{3a^2+p}$, and
$$b=\frac12\Bigl(-a+\frac\delta{3a^2+p}\Bigr),\qquad c=\frac12\Bigl(-a-\frac\delta{3a^2+p}\Bigr) .$$
For the first equation $\frac7{3a^2-7}=6a^2+9a-28$. The division can be carried out, because $3a^2-7$ has an inverse in $\mathbb{Q}(a)$.
:::

:::atom fld.equation.other-roots | What one root of a cubic knows about the others
Let $K$ be a field whose characteristic is not $2$. Let $f=x^3+px+q$ over $K$ have three different roots $a,b,c$, and let $\delta$ and $D$ be as above.

(a) Then $b$ and $c$ are $\frac12\Bigl(-a\pm\frac\delta{f'(a)}\Bigr)$.

(b) If $f$ is irreducible over $K$, then $b$ and $c$ lie in $K(a)$ if and only if $D$ is a square in $K$.
:::

One half of (b) we have just seen. For the other half suppose that $b$ and $c$ lie in $K(a)$. Then $\delta$ lies there as well. But $\delta$ satisfies $y^2=D$, so its degree is $1$ or $2$. In a field of degree $3$ [there is no room][^room] for an element of degree $2$. So $\delta$ lies in $K$.

[^room]: The degree of $K(\delta)$ divides the degree of $K(a)$, because degrees multiply in a tower.

::live fld-ask/cubic

::drills one-root

## The group behind it

Let $L$ be the field that all three roots generate over $K$. Each automorphism of $L$ over $K$ permutes the roots, and [it is known][^perm] when one knows this permutation. So the automorphisms form a group of permutations of the roots. It is called *the group of the equation*, or of the polynomial.

[^perm]: [Which permutations of the roots are symmetries?](/read/dev.fld.symmetry.relations.which-permutations) If the polynomial is irreducible, then for any two roots $u$ and $v$ there is a symmetry that carries $u$ to $v$.

What does it mean for the group that $\delta$ lies in $K$? The roots are different, so $\delta\ne0$, and as $2\ne0$, $\delta\ne-\delta$. A symmetry sends $\delta$ to $\delta$ if it permutes the roots evenly, and to $-\delta$ otherwise. And [an element that all symmetries fix][^fixed] lies in $K$. So:

[^fixed]: [When are there as many symmetries as the degree?](/read/dev.fld.symmetry.torsor.as-many-as-the-degree) The field of all roots of a polynomial with different roots is such an extension.

:::atom fld.inverse-galois.discriminant | The discriminant asks whether all symmetries are even
Let $f$ be a polynomial of degree $n\ge2$ over $K$ with $n$ different roots and leading coefficient $1$. Let $\delta$ be the product of all differences $\alpha_i-\alpha_j$ with $i<j$, and $D=\delta^2$. Then $D$ is a nonzero element of $K$. If the characteristic of $K$ is not $2$, then $D$ is a square in $K$ if and only if the group of $f$ contains only even permutations.
:::

One calculation, one square root, and all symmetries have been asked at once. For an irreducible polynomial of degree $3$ this settles everything.

:::atom fld.galois.cubic | The group of a cubic
Let $f$ be an irreducible cubic over $K$ with leading coefficient $1$ and three different roots, and let the characteristic of $K$ not be $2$. If $D$ is a square in $K$, the group of $f$ consists of the identity and the two cycles of all three roots. Otherwise it consists of all six permutations.
:::

:::pause
Prove this from the theorem before it. What does "irreducible" say about the group?
+++
Some symmetry carries $a$ to $b$, and some symmetry carries $a$ to $c$. So the number of elements of the group is divisible by $3$. A group of permutations of three things with this property has $3$ or $6$ elements. If it has $3$, it consists of the identity and the two cycles, which are even. If it has $6$, it contains odd permutations.
:::

In [the first case][^round] the formula of the opening is a machine. Put in $a$, and $b$ comes out. Put in $b$, and $c$ comes out. Put in $c$, and one is back at $a$. The symmetry that sends $a$ to $b$ explains this: applied to $b=3a^2+4a-14$ it gives $\sigma(b)=3b^2+4b-14$, and as a cyclic permutation it sends $b$ to $c$.

[^round]: ![round]
  Above the first equation: the arrow from each root leads to the value of $3x^2+4x-14$ there, and this is another root. Below the second one: the fields of the three roots are three different fields, and none contains another root.

## Not because the roots are real

:::pause no
"For $x^3-7x+7$ there is a formula, because all three roots are real. If one root is real and the other two are not, the real one cannot know the others." Is this the right reason?
+++
Half of it is right: if $b$ is not real, it does not lie in the real field $\mathbb{Q}(a)$. But three real roots are not enough. The roots of $x^3-7x+5$ are all real, and there is no formula.
:::

The theorem on the discriminant explains both. It needs no irreducible polynomial, and it holds over every field of characteristic other than $2$. Over the *real* numbers the question is whether $D$ is a square in $\mathbb{R}$, that is, whether $D>0$. For different roots it says that conjugation is an even permutation of them, so that it exchanges an even number of pairs. Three roots have no room for two pairs. So for a cubic it exchanges none, and all three roots are real. (Four roots have room: $x^4+1$ has $D=256$ and no real root.) Over $\mathbb{Q}$ the question is whether $D$ is the square of a fraction. This is a much stronger demand.

:::pause
Take the polynomials $x^3-7x+5$ and $x^3-2$ one at a time. For each find the smallest field $K$ between $\mathbb{Q}$ and $\mathbb{C}$ such that for *every* root $a$ the other two lie in $K(a)$.
+++
If $\sqrt D$ lies in $K$, the formula works for every root. Conversely let $K$ be such a field. If the polynomial is irreducible over $K$, the theorem says that $\sqrt D$ lies in $K$. If it is not, it has a root $r$ in $K$. Then the other roots lie in $K(r)=K$ too, and with them $\delta$. So in each case one needs exactly $\sqrt D$.

For $x^3-7x+5$ the field is $\mathbb{Q}(\sqrt{697})$. For $x^3-2$ we have $D=-108=-3\cdot6^2$, so it is $\mathbb{Q}(\sqrt{-3})$. Both polynomials stay irreducible there, since a root has the degree $3$ over $\mathbb{Q}$ and does not lie in a field of degree $2$. And indeed the cube roots of $2$ are $a,\omega a,\omega^2a$ with $\omega=\frac{-1+\sqrt{-3}}2$.
:::

::drills group

## With four roots it is not enough

Does a square discriminant tell the whole group in every degree? If the roots are different and the characteristic is not $2$, it says that all symmetries are even. For three roots, irreducible and even leaves only one possibility. For four roots it leaves [two][^two].

:::atom fld.inverse-galois.false-discriminant | A square discriminant gives all even permutations?
"If an irreducible polynomial of degree $n\ge2$ over $\mathbb{Q}$ with leading coefficient $1$ has a square as its discriminant, then its group consists of all even permutations of the roots." This is false.
:::

[^two]: Let $f$ be irreducible of degree $4$ with four different roots, all symmetries even, and the characteristic not $2$. The symmetries carry each root to each of the four roots, so their number is divisible by $4$. And it divides $12$, the number of all even permutations. So it is $4$ or $12$. If it is $4$, there is no element of order $3$, and the only even permutations left are the identity and the three double exchanges. Both cases occur, as the examples of this page show.

The polynomial $x^4+1$ has the discriminant $256=16^2$. It is irreducible over $\mathbb{Q}$, by Eisenstein's criterion for $(x+1)^4+1=x^4+4x^3+6x^2+4x+2$ and the prime $2$. Its roots are the four primitive $8$th roots of $1$. Each of them is a power of every other one. So a symmetry over $\mathbb{Q}$ is known if one knows the image of *one* root. As the polynomial is irreducible, all four images occur. So there are exactly four symmetries, not twelve. To find out more one must ask another question than $\delta$. [What can one ask?][^ask]

[^ask]: [What does an expression in the roots tell about the group?](/read/dev.fld.equation.resolvent.three-out-of-four)

## An equation of your own

Take the equation $x^4+px^2+qx+r$ that you chose [when we added powers of the roots][^own], or choose one now. Its discriminant is a symmetric polynomial in the roots too, so it can be written [with the coefficients][^quartic]:

$$D=16p^4r-4p^3q^2-128p^2r^2+144pq^2r-27q^4+256r^3 .$$

[^quartic]: The three numbers $\alpha_1\alpha_2+\alpha_3\alpha_4$, $\alpha_1\alpha_3+\alpha_2\alpha_4$, $\alpha_1\alpha_4+\alpha_2\alpha_3$ are the roots of $y^3-py^2-4ry+4pr-q^2$, as [the reading on such expressions](/read/dev.fld.equation.resolvent.three-out-of-four) shows. The difference of the first two is $(\alpha_1-\alpha_4)(\alpha_2-\alpha_3)$, and so on: the three differences use each of the six differences of roots once. So both polynomials have the same discriminant. With $y=z+\frac p3$ the cubic becomes $z^3+Pz+Q$ with $P=-4r-\frac{p^2}3$ and $Q=\frac{8pr}3-q^2-\frac{2p^3}{27}$. Put this into $-4P^3-27Q^2$ and multiply out.

[^twelve]: [What does a cubic know about an equation of degree four?](/read/dev.fld.inverse-galois.resolvent.three-colours)

[^own]: [What can one know about the roots of an equation without finding them?](/read/dev.fld.equation.symmetric.whole-sums) If you come from there in the same browser, your equation is still here.

:::pause
Do you expect a square? Look for whole coefficients from $-12$ to $12$ such that the polynomial is irreducible over $\mathbb{Q}$ and $D$ is a square. What do you then know about the symmetries over $\mathbb{Q}$, and what do you not know?
+++
Squares are rare. For $p$, $q$ and $r$ from $-12$ to $12$ there are $13572$ irreducible polynomials of this kind, and only $88$ of them have a square discriminant. (A computer counted them.) $x^4+8x+12$ and $x^4+1$ are two of them. For such an equation all symmetries are even. The first one has $12$ symmetries, as [the three pairings of its roots][^twelve] show, and the second one has $4$. So a square does not settle the number.
:::

::live fld-ask/own show=even

:::recall guess
This was your first idea. Try the discriminant on $x^3-9x+9$. (For $x^3-7x-6$ look for a whole root first.)
:::

:::write whole-proof proof | One root knows the others, with nothing in front of you
Let $K$ be a field of characteristic other than $2$, let $f=x^3+px+q$ be irreducible over $K$ with three different roots $a,b,c$ in a larger field, and let $D=\delta^2$ with $\delta=(a-b)(a-c)(b-c)$. Prove that $b\in K(a)$ if and only if $D$ is a square in $K$. You may use that $D\in K$.
+++ hint
Express $b-c$ by $\delta$ and $a$.
+++ hint
Which degrees can an element of $K(a)$ have over $K$?
+++
Since $f=(x-a)(x-b)(x-c)$, we have $a+b+c=0$ and $f'(a)=(a-b)(a-c)$, which is not $0$. So $b+c=-a$ and $b-c=\frac\delta{f'(a)}$. As $2\ne0$, $b=\frac12\bigl(-a+\frac\delta{f'(a)}\bigr)$.

Let $D=d^2$ with $d\in K$. Then $\delta=\pm d\in K$, so $b\in K(a)$.

Conversely let $b\in K(a)$. Then $c=-a-b\in K(a)$ and $\delta\in K(a)$. As $\delta^2=D\in K$, the degree $[K(\delta):K]$ is $1$ or $2$. It divides $[K(a):K]=3$. So it is $1$, and $\delta\in K$. So $D$ is a square in $K$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The product $\delta$ of all differences changes only its sign. So its square is known, and the sign is asked.
- Let the roots be different and the characteristic of $K$ not $2$. Then $D$ is a square in $K$ exactly if all symmetries of the equation over $K$ are even.
- Under these conditions this decides everything for an irreducible cubic: three symmetries and a formula, or six and none.
- The answer depends on the field $K$. For a real cubic with different roots the same question over $\mathbb{R}$ asks whether all roots are real.
- Already for four roots a square discriminant does not determine the group, not even for an irreducible polynomial.
:::

## Problems

::problem x.fld.equation.one-root

:::write infinitely-many proof | Infinitely many cubics with a formula
For an integer $m$, positive, negative or $0$, let $f_m=x^3-mx^2-(m+3)x-1$.

(a) Show that $f_m$ has no rational root.

(b) Let $r$ be a root of $f_m$. Show that $-\frac1{1+r}$ is a root too.

(c) Conclude that $\mathbb{Q}(r)$ contains all roots of $f_m$, and that the group of $f_m$ over $\mathbb{Q}$ has three elements.
+++ hint
In (b), calculate $(1+x)^3f_m\bigl(-\tfrac1{1+x}\bigr)$.
+++ hint
In (c), could $r=-\frac1{1+r}$ hold?
+++
(a) The leading coefficient is $1$ and the last one is $-1$, so a rational root is $1$ or $-1$. But $f_m(1)=1-m-m-3-1=-2m-3$ is odd, so it is not $0$. And $f_m(-1)=-1-m+m+3-1=1$. As the degree is $3$, $f_m$ is irreducible.

(b) By (a) $r\ne-1$. We calculate
$$\begin{aligned}(1+x)^3&f_m\bigl(-\tfrac1{1+x}\bigr)\\&=-1-m(1+x)+(m+3)(1+x)^2-(1+x)^3 .\end{aligned}$$
The coefficient of $x^3$ is $-1$. That of $x^2$ is $m+3-3=m$. That of $x$ is $-m+2(m+3)-3=m+3$. The constant one is $-1-m+m+3-1=1$. So this is $-f_m(x)$. For $x=r$ it is $0$.

(c) Let $\varphi(r)=-\frac1{1+r}$. If $\varphi(r)=r$, then $r^2+r+1=0$. This is impossible, since $r$ has the degree $3$. So $\varphi(r)$ is a second root in $\mathbb{Q}(r)$. As the sum of the roots is $m$, the third one lies there too. The roots are different, since $f_m$ is irreducible and the characteristic is $0$. So $\mathbb{Q}(r)$ is the field of all roots, and it has the degree $3$. So the group has three elements.
:::

:::write only-one-real proof | How many real roots?
Let $f$ be a polynomial of degree $n$ with real coefficients, leading coefficient $1$ and $n$ different complex roots. Let $2k$ be the number of roots that are not real.

(a) Show that the discriminant $D$ of $f$ is positive if $k$ is even, and negative if $k$ is odd.

(b) Let $f$ have rational coefficients, and let its group over $\mathbb{Q}$ have an *odd* number of elements. Show that all roots of $f$ are real.

(c) Find a cubic over $\mathbb{Q}$ with three real roots whose group has six elements.
+++ hint
How does the complex conjugation permute the roots?
+++
(a) The complex conjugation permutes the roots. It exchanges $k$ pairs, so its sign is $(-1)^k$. So the complex conjugate of $\delta$ is $(-1)^k\delta$. If $k$ is even, $\delta$ is a real number other than $0$, and $D=\delta^2>0$. If $k$ is odd, then $\delta$ is $i$ times a real number other than $0$, and $D<0$.

(b) The conjugation carries the field of all roots into itself and fixes $\mathbb{Q}$. So it is an element of the group. Applied twice it is the identity. In a group with an odd number of elements only the identity has this property. So the conjugation fixes every root.

(c) $x^3-7x+5$ of the text. It has no rational root, and $D=697$ is positive and not a square.
:::
