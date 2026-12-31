---
id: dev.fld.reach.quartic-test.two-ladders
title: Is a power of two enough?
status: draft
commission: the reading "is-power-two-enough" of the inquiry "constructible" in docs/proposals/levels
mathematics: dev.fld.reach.quartic-test.two-ladders/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.draw.criterion, capability: apply}
  - {atom: fld.draw.required, capability: apply}
  - {atom: fld.galois.correspondence, capability: apply}
---

Two ladders lean across an alley. One is $3$ metres long, the other $2$ metres. Each stands at the foot of one wall and touches the other wall. They cross $1$ metre above the ground. [How wide is the alley?][^alley]

[^alley]: ![ladders]
  The ladders have the lengths $3$ and $2$, and the crossing has the height $1$. The longer one touches the wall at the height $A$, the shorter one at the height $B$.

Let $w$ be the width. By Pythagoras $A^2+w^2=9$ and $B^2+w^2=4$, and [the crossing][^crossing] gives $\frac1A+\frac1B=1$. If one removes $B$ and $w$, one equation for $A$ is left:

$$A^4-2A^3-5A^2+10A-5=0 .$$

[^crossing]: If the crossing divides the width in the ratio $t:(1-t)$, seen from the foot of the long ladder, then its height is $tA$, and also $(1-t)B$. Both are $1$. So $t=\frac1A$ and $1-t=\frac1B$.

The height $A$ is greater than $1$, and there is [only one such solution][^only], $A=2.7357\ldots$ So the alley is $1.2311\ldots$ metres wide. Now take ruler and compass and *draw* the width, exactly. The equation has the degree $4$, and so has [the number $A$][^irreducible]. That is a power of $2$. So [the test with degrees][^test] has no objection.

[^only]: For $A>1$ we have $B=\frac A{A-1}$, and the equation says $A^2-\left(\frac A{A-1}\right)^2=5$. For $A>1$ the left side increases. At $2.735723$ it is below $5$, and at $2.735724$ it is above $5$.

[^test]: [Which lengths are out of reach?](/read/dev.fld.draw.required.out-of-reach)

[^irreducible]: A rational root would be one of $\pm1,\pm5$, and none of them fits. That the polynomial is not a product of two rational polynomials of degree $2$ either comes out in the next section: such a product would give a rational $\theta$, and there is none.

:::write guess line
Is there a drawing that gives the width exactly? Guess, and say what you would try first.
:::

## Looking for something half way

If one can draw $w$, one can also draw $A=\sqrt{9-w^2}$. So let us ask for $A$.

A number that can be drawn lies at the end of a tower of real fields with steps of degree $2$. The field $\mathbb{Q}(A)$ has degree $4$. The simplest tower would lead to it directly: $\mathbb{Q}\subset M\subset\mathbb{Q}(A)$, with a field $M=\mathbb{Q}(\sqrt d)$ half way. Is there such an $M$?

Over $M$ the number $A$ has degree $2$. So $A$ is a root of a quadratic polynomial with coefficients in $M$, and this divides our polynomial. So over $M$

$$X^4-2X^3-5X^2+10X-5=(X^2+pX+q)(X^2+rX+s)$$

with $p,q,r,s\in M$.

Compare the coefficients: $p+r=-2$, $q+s+pr=-5$, $ps+qr=10$, $qs=-5$. These are four equations with four unknowns. One combination of the unknowns behaves better than the others: the sum $\theta=q+s$.

:::pause
Express $pr$ and $qs$ by $\theta$ and numbers. Then multiply $(ps+qr)(p+r)$ out and find $p^2s+r^2q$ as well.
+++
$pr=-5-\theta$ and $qs=-5$. And $(ps+qr)(p+r)=p^2s+r^2q+pr(q+s)$, so $-20=p^2s+r^2q-(5+\theta)\theta$, that is, $p^2s+r^2q=\theta^2+5\theta-20$.
:::

There is one more relation. Multiply $p^2s+r^2q$ by $q+s$ [in two ways][^twoways]. It leads to an equation for $\theta$ alone:

$$\theta^3+5\theta^2+20=0 .$$

[^twoways]: $(p^2s+r^2q)(q+s)=qs(p^2+r^2)+p^2s^2+q^2r^2$. Here $p^2+r^2=(p+r)^2-2pr=14+2\theta$ and $p^2s^2+q^2r^2=(ps+qr)^2-2pr\,qs=100-10(5+\theta)=50-10\theta$. So $(\theta^2+5\theta-20)\theta=-5(14+2\theta)+50-10\theta=-20-20\theta$.

A rational solution would be a whole number that divides $20$, and negative. One tries $-1,-2,-4,-5,-10,-20$, and none of them works. So the cubic polynomial is irreducible, and $\theta$ has degree $3$ over $\mathbb{Q}$.

But $\theta$ lies in $M$, and $M$ has degree $2$. So there is no field half way. Between $\mathbb{Q}$ and $\mathbb{Q}(A)$ there is nothing.

:::pause no
"So $A$ cannot be drawn." Is the proof finished?
+++
Not yet. We have shown that there is no tower *inside* $\mathbb{Q}(A)$. But a drawing may make a detour. It may mark points whose coordinates do not lie in $\mathbb{Q}(A)$ at all, and arrive at $A$ in the end. So we have to look at every tower whose last field contains $A$.
:::

## The last moment before the number

Take any drawing that arrives at $A$, with all its detours, and its tower $\mathbb{Q}=F_0\subset F_1\subset\dots\subset F_r$. Look at the moment when $A$ appears: let $F_{i+1}$ be the first field that contains $A$. Let $F=F_i$ be the one before.

What do we know about $F$? Its degree is $2^i$, a power of $2$. And $A$ has degree $2$ over $F$, since $A$ lies in $F_{i+1}$ and not in $F$.

So the calculation from above works again, word for word, with $F$ in the place of $M$. The polynomial splits over $F$ into two quadratic factors. The sum $\theta$ of the constant terms lies in $F$, and $\theta^3+5\theta^2+20=0$. But $\theta$ has degree $3$, and $3$ does not divide $2^i$. So there is no such drawing.

The alley has a width, and everybody can measure it. But no ruler and compass can find it. The degree $4$ is *not* a guarantee.

:::atom fld.draw.shortcut | The false short cut
"Every real number whose degree over $\mathbb{Q}$ is a power of $2$ can be drawn." This is false. The height $A$ of the ladder has degree $4$ and cannot be drawn.
:::

The same calculation with letters gives a test for all equations of degree $4$ with rational coefficients. (One first divides by the leading coefficient.) There it also turns out what $\theta$ is. If $x_1,x_2$ are the roots of the first factor and $x_3,x_4$ those of the second, then $q=x_1x_2$ and $s=x_3x_4$. So $\theta=x_1x_2+x_3x_4$. There are three ways to put four roots into two pairs, and so [the equation for $\theta$ has degree $3$][^pairs].

[^pairs]: ![pairs]
  Four roots and the three ways to form pairs. Each of them belongs to a root of the cubic.

:::atom fld.reach.quartic-test | A cubic decides
Let $f=X^4+aX^3+bX^2+cX+d$ have rational coefficients, and let
$$g=Y^3-bY^2+(ac-4d)Y-(a^2d-4bd+c^2).$$

(a) If $g$ has a rational root, every real root of $f$ can be drawn.

(b) If $g$ has no rational root, no irrational real root of $f$ can be drawn.
:::

Part (b) we have just seen. In part (a) the rational number $\theta$ [comes from one of the three ways to form pairs][^every]. It helps to find everything: $q$ and $s$ are the roots of $T^2-\theta T+d$, and $p$ and $r$ are the roots of $T^2-aT+(b-\theta)$. There are two ways to match them, and one takes a way with $ps+qr=c$. Then two quadratic equations are left. These are square roots, but some of them may be roots of *negative* numbers. That real roots can nevertheless be drawn needs a word, and we come to it below.

[^every]: Take four letters for the roots. The calculation shows that each of the three sums $x_ix_j+x_kx_l$ is a root of $g$. With letters the three sums are different. So $g$ is the product of the three factors $Y-(x_ix_j+x_kx_l)$. This stays true if one inserts numbers for the letters, also if some of them are equal. So $g$ has no other roots than these sums.

::live fld-draw/quartic

:::pause yes
Try the test for $X^4-4X-1$. The cubic is $Y^3+4Y-16$. Find a root, and then the two quadratic factors. Can the real roots of $X^4-4X-1$ be drawn?
+++
$Y=2$ is a root. So $q+s=2$ and $qs=-1$, and one can take $q=1-\sqrt2$, $s=1+\sqrt2$. Further $p+r=0$ and $pr=-2$, so $p=-\sqrt2$ and $r=\sqrt2$, or the other way round. The coefficient of $X$ is $ps+qr=-4$, and it decides: $(X^2-\sqrt2X+1-\sqrt2)(X^2+\sqrt2X+1+\sqrt2)$. The first factor has the real roots $\frac{\sqrt2\pm\sqrt{4\sqrt2-2}}2$.
:::

::drills quartic

## All roots together

What distinguishes $A$ from a number like $\sqrt[4]2$, which also has degree $4$ and can be drawn? In $\mathbb{Q}(\sqrt[4]2)$ there is $\sqrt2$, half way. In $\mathbb{Q}(A)$ there is nothing. To see *why*, one needs a view in which the fields in between become visible.

That is what Galois theory offers. But it needs a field that contains, with one root of the polynomial, [all the others][^normal]. So let $N\subseteq\mathbb{C}$ be the field that all complex roots of the minimal polynomial of $z$ generate. Its symmetries form a group $G$ of order $[N:\mathbb{Q}]$. The symmetries that leave $z$ fixed form a subgroup $H$. And the fields between $\mathbb{Q}$ and $\mathbb{Q}(z)$ correspond [to the subgroups between $G$ and $H$][^correspondence].

[^normal]: [When are there as many symmetries as the degree?](/read/dev.fld.symmetry.torsor.as-many-as-the-degree)

[^correspondence]: The larger the field, the smaller the group that fixes it. [The correspondence of Galois](/atom/fld.galois.correspondence)

For $z=\sqrt[4]2$ the group $G$ has $8$ elements, and $H$ has $2$. One subgroup of order $4$ [lies between them][^ladder]. For $z=A$ the group $G$ has [$24$ elements][^all], all permutations of the four roots. $H$ has $6$ elements, all permutations of the other three. And between them there is nothing.

[^all]: We have $|G|=4\cdot|H|$, since $A$ has degree $4$. The field $N$ contains the roots of $Y^3+5Y^2+20$, for they are sums of products of roots. This polynomial is irreducible, so $3$ divides $|G|$ and therefore $|H|$. It has only one real root, since its values at the two points $-\frac{10}3$ and $0$ with derivative $0$ are both positive. So $N$ is not real, and complex conjugation is a symmetry of order $2$ that fixes $A$. So $2$ divides $|H|$ too. But $H$ permutes the other three roots, and only the identity leaves all of them in place. So $|H|=6$.

[^ladder]: ![lattice]
  From the group of a number down to the group that fixes the number. On the left there is a stop half way, on the right there is none. The numbers are the orders.

When can one go all the way from $\mathbb{Q}$ to $\mathbb{Q}(z)$ in steps of degree $2$? The answer lies in the *order of $G$*, not in the degree of $z$.

:::atom fld.reach.galois-criterion | All roots together decide
Let $z$ be a real algebraic number, and let $N\subseteq\mathbb{C}$ be the field that all complex roots of its minimal polynomial generate. Then $z$ can be drawn with ruler and compass if and only if $[N:\mathbb{Q}]$ is a power of $2$.

In this case there is a tower of steps of degree $2$ from $\mathbb{Q}$ to $\mathbb{Q}(z)$, inside $\mathbb{Q}(z)$.
:::

One direction resembles what we know. If $z$ can be drawn, it lies in a tower with square roots. One makes the tower larger, floor by floor, so that each floor $P$ contains with every number [all the other roots][^larger] of its minimal polynomial. If the old tower goes on with $\sqrt a$, one adjoins to $P$ the square roots of all the images of $a$ under the symmetries of $P$. These are square roots again, so the degree stays a power of $2$. And at the end the field contains with $z$ all other roots, so it contains $N$.

[^larger]: One begins with $P=\mathbb{Q}$. Let $P$ have this property, and let $P'$ be the field after one floor. Take a map of $P'$ into $\mathbb{C}$ that respects sums and products and keeps $1$. It sends $P$ to itself, so on $P$ it is a symmetry. So it permutes the images of $a$, and each of their square roots goes to a square root of an image. So it sends $P'$ to itself, and $P'$ has the property too. [The proof in full](/atom/fld.reach.galois-criterion.proof)

The other direction is the beautiful one. Let the order of $G$ be a power of $2$. We need a tower of *real* fields.

:::pause no
The first idea: choose a chain of subgroups from $G$ down to the trivial group, each of index $2$ in the one before. This gives a tower from $\mathbb{Q}$ to $N$. Is this already good enough?
+++
The field $N$ need not be real. For $\sqrt[4]2$ it contains $i$. In such a chain a field like $\mathbb{Q}(i)$ may be the first step. Then one has a tower to $z$ that is not a tower of real fields, and the criterion for drawings does not speak about it.
:::

The repair is as short as it is clever. One goes down only as far as $H$, and stops there. (If $z$ is rational, then $H=G$ and there is nothing to do. For $z=\sqrt2$ the group $H$ is itself the trivial one.) In a group whose order is a power of $2$, each subgroup $H\ne G$ lies [in a subgroup of index $2$][^pgroup]. Call it $G_1$. If $H\ne G_1$, then the same holds in $G_1$, and so on:

$$G\supset G_1\supset G_2\supset\dots\supset H .$$

[^pgroup]: In a finite group a proper subgroup lies in a maximal one, and in a finite group whose order is a power of a prime $p$ a maximal subgroup has index $p$. [Maximal subgroups of $p$-groups](/atom/grp.pgroups.maximal-subgroups)

To this belongs a chain of fields from $\mathbb{Q}$ to the field that $H$ fixes, and this is $\mathbb{Q}(z)$. All of them lie in $\mathbb{Q}(z)$, and $z$ is a real number. So they are all real, without any effort.

:::pause
Read this again, and answer: does a *tower* for $z$ ever need a field outside $\mathbb{Q}(z)$?
+++
No. If $z$ can be drawn in any way, then $[N:\mathbb{Q}]$ is a power of $2$. Then there is a tower inside $\mathbb{Q}(z)$. So all the square roots that one takes can be chosen in the field of the number itself. (This speaks about the numbers that one calculates. The points that one marks on the way, for example to halve a segment, may have other coordinates.)
:::

This also settles the open point in the test for degree $4$. If $\theta$ is rational, all four roots come from square roots, perhaps of negative numbers. So $N$ lies in a field whose degree is a power of $2$, and $[N:\mathbb{Q}]$ is a power of $2$ as well. And then each real root of $f$ can be drawn.

::drills criterion

:::recall guess
This was your guess about the alley. Where does the exact answer first differ from it?
:::

:::write whole-proof proof | One moment decides, with nothing in front of you
Let $f$ be a rational polynomial of degree $4$ with leading coefficient $1$. Suppose that there is an irreducible rational polynomial $g$ of degree $3$ with this property: if $f=(X^2+pX+q)(X^2+rX+s)$ over a field that contains $\mathbb{Q}$, then $g(q+s)=0$. Prove that no irrational real root of $f$ can be drawn.
+++ hint
Take the first field of the tower that contains the root, and the field before it.
+++
Suppose that the irrational real root $z$ can be drawn. Then it lies in the last field of a tower $\mathbb{Q}=F_0\subset\dots\subset F_r$ of real fields with steps of degree $2$. Let $F_{i+1}$ be the first field that contains $z$. It is not $F_0$, since $z$ is irrational. Let $F=F_i$. As $z\in F_{i+1}$ and $z\notin F$, the number $z$ has degree $2$ over $F$. Let $X^2+pX+q$ be its minimal polynomial over $F$. It divides $f$, because $f(z)=0$ and $f$ has coefficients in $F$. The other factor has degree $2$, leading coefficient $1$ and coefficients in $F$, say $X^2+rX+s$.

So $\theta=q+s\in F$ is a root of $g$. As $g$ is irreducible, $\theta$ has degree $3$ over $\mathbb{Q}$. Since $\mathbb{Q}(\theta)\subseteq F$, the number $3$ divides $[F:\mathbb{Q}]=2^i$. This is false.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- No: a number of degree $4$ need not be drawable. The two ladders are an example.
- To exclude all drawings, also the ones with detours, look at the last field before the number appears.
- For an equation of degree $4$ with rational coefficients and leading coefficient $1$ one looks for a rational root of a cubic. If there is one, all real solutions can be drawn, and if not, no irrational one. The roots of the cubic are the sums $x_1x_2+x_3x_4$.
- What decides is the field of *all* roots of the minimal polynomial. Its degree must be a power of $2$.
- Then the square roots can be found inside the field of the number, because one climbs from the subgroup that fixes it.
:::

## Problems

::problem x.fld.reach.two-quartics

:::write circle-lens proof | Alleys that can be drawn
Let the ladders have the lengths $a>b$, and let them cross at the height $1$. Put $k=a^2-b^2$ and suppose that $k$ is rational.

(a) Show that $A^4-2A^3-kA^2+2kA-k=0$, and that the cubic of the test is $Y^3+kY^2+4k$.

(b) Let $m>n$ be positive whole numbers. Show that $A=1+\frac mn$ and $B=1+\frac nm$ fit together, that is, $\frac1A+\frac1B=1$. Which $k$ belongs to them? Give one alley of this kind.

(c) Show that a rational number $y$ is a root of the cubic exactly if $k=-\frac{y^3}{y^2+4}$. Find a value $k>0$ for which $A$ is irrational and can be drawn.
+++ hint
For (c), try $y=-2$ and look whether the equation for $A$ has a rational root.
+++
(a) From $\frac1A+\frac1B=1$ we get $B=\frac A{A-1}$. Insert this into $A^2-B^2=k$ and multiply by $(A-1)^2$: $A^2(A-1)^2-A^2=k(A-1)^2$, that is, $A^4-2A^3-kA^2+2kA-k=0$. With $a'=-2$, $b'=-k$, $c'=2k$ and $d'=-k$ the cubic is $Y^3+kY^2+(-4k+4k)Y-(-4k-4k^2+4k^2)=Y^3+kY^2+4k$.

(b) We have $\frac1A+\frac1B=\frac n{n+m}+\frac m{m+n}=1$, so all such $A,B$ satisfy the equation, and $k=A^2-B^2=\left(\frac{m+n}n\right)^2-\left(\frac{m+n}m\right)^2$. For $m=4$, $n=2$ we get $A=3$, $B=\frac32$ and $k=\frac{27}4$. For example the ladders with $a=5$ and the height $A=3$ stand in an alley of the width $4$, and the shorter one has the length $b=\sqrt{16+\frac94}=\frac{\sqrt{73}}2$.

(c) $y^3+ky^2+4k=0$ says $k(y^2+4)=-y^3$, and $y^2+4\ne0$. For $y=-2$ we get $k=1$. The equation is $A^4-2A^3-A^2+2A-1=0$. Its only possible rational roots are $\pm1$, and the values there are $-1$ and $-1$. So $A$ is irrational. The cubic has the rational root $-2$, so $A$ can be drawn. Here $\theta=-2$: $q+s=-2$, $qs=-1$, $p+r=-2$, $pr=-1-\theta=1$, so $p=r=-1$ and $q,s=-1\pm\sqrt2$. The factor $A^2-A-1-\sqrt2$ gives $A=\frac{1+\sqrt{5+4\sqrt2}}2=2.13\ldots$
:::

:::write biquadratic proof | A square root under a square root
Let $u$ and $v$ be rational, $v>0$ not a square of a rational number, and $u+\sqrt v>0$. Let $z=\sqrt{u+\sqrt v}$.

(a) Show that $z$ can be drawn, and that $[N:\mathbb{Q}]$ divides $8$.

(b) Suppose that $z$ has degree $4$. Show that $[N:\mathbb{Q}]=4$ exactly if $\sqrt{u^2-v}$ lies in $\mathbb{Q}(z)$. Here $\sqrt{u^2-v}$ may be a complex number.

(c) Find $[N:\mathbb{Q}]$ for $z=\sqrt{2+\sqrt2}$ and for $z=\sqrt{1+\sqrt2}$.
+++ hint
The roots of $(X^2-u)^2-v$ are $\pm z$ and $\pm z'$ with $z'^2=u-\sqrt v$. (This need not be the minimal polynomial of $z$.) What is $zz'$?
+++
(a) $z$ comes from two real square roots, so it can be drawn. It is a root of $(X^2-u)^2-v$, and all roots of this polynomial are $\pm z$ and $\pm z'$ with $z'^2=u-\sqrt v$. So $N\subseteq\mathbb{Q}(\sqrt v)(z)(z')$, and each of these three steps has degree $1$ or $2$. So $[N:\mathbb{Q}]$ divides $8$.

(b) If $z$ has degree $4$, then $(X^2-u)^2-v$ is its minimal polynomial. So $N=\mathbb{Q}(z,z')$, and $[N:\mathbb{Q}]=4$ says that $z'\in\mathbb{Q}(z)$. We have $(zz')^2=u^2-v$. As $z\ne0$, $z'$ lies in $\mathbb{Q}(z)$ exactly if $zz'$ does, and $zz'$ is one of the two square roots of $u^2-v$.

(c) Both have degree $4$. For $z^2-u=\sqrt v$ lies in $\mathbb{Q}(z)$, so the degree is $2$ or $4$, and it is $2$ only if $z=x+y\sqrt2$ with rational $x,y$. Then $x^2+2y^2=u$ and $2xy=1$. For $u=1$ this gives $4x^4-4x^2+2=0$, and for $u=2$ it gives $4x^4-8x^2+2=0$. The first has no real solution. For the second $x^2=1\pm\frac{\sqrt2}2$, which is not rational. For $u=2$, $v=2$ we have $\sqrt{u^2-v}=\sqrt2\in\mathbb{Q}(z)$, so $[N:\mathbb{Q}]=4$. For $u=1$, $v=2$ it is $\sqrt{-1}$, which does not lie in the real field $\mathbb{Q}(z)$, so $[N:\mathbb{Q}]=8$.
:::
