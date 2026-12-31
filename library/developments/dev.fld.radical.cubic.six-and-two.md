---
id: dev.fld.radical.cubic.six-and-two
title: Where does the formula for the cubic come from?
status: draft
commission: the reading "where-does-formula-come-from" of the inquiry "radicals" in docs/proposals/levels/designs/radicals.yaml
mathematics: dev.fld.radical.cubic.six-and-two/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

Calculate

$$\sqrt[3]{9+4\sqrt5}+\sqrt[3]{9-4\sqrt5}$$

with a calculator. It shows $3$, as far as it can see. And $3$ solves the equation $x^3-3x=18$, since $27-9=18$.

This is no accident. For every equation $x^3+px+q=0$ with rational or real numbers $p$ and $q$ there is an old formula of this shape:

$$\begin{aligned}x=\;&\sqrt[3]{-\tfrac q2+\sqrt{\tfrac{q^2}4+\tfrac{p^3}{27}}}\\ &{}+\sqrt[3]{-\tfrac q2-\sqrt{\tfrac{q^2}4+\tfrac{p^3}{27}}} .\end{aligned}$$

For $p=-3$ and $q=-18$ it gives the first line. Among the complex numbers a cube root has up to three values. The formula gives a root if the two cube roots are chosen together, so that their product is $-\frac p3$. We shall see why. Nobody finds such a thing by trying.

:::write guess line
The equation has three roots, and one looks for them all at once. Why might a *square* root come first, and then *cube* roots? Write down any reason that you can think of.
:::

## Three sums that know everything

Let $x_1,x_2,x_3$ be the three roots, in some order. We do not know them. What do we know about them? By multiplying out $(x-x_1)(x-x_2)(x-x_3)=x^3+px+q$ we get

$$\begin{aligned}x_1+x_2+x_3&=0,\\ x_1x_2+x_1x_3+x_2x_3&=p,\\ x_1x_2x_3&=-q .\end{aligned}$$

[Each expression that stays the same][^symmetric] when the roots change places can be calculated from $p$ and $q$. For example $x_1^2+x_2^2+x_3^2=(x_1+x_2+x_3)^2-2(x_1x_2+x_1x_3+x_2x_3)=-2p$. The single root $x_1$ is not of this kind. It becomes $x_2$ or $x_3$.

[^symmetric]: [What can one know about the roots of an equation without finding them?](/read/dev.fld.equation.symmetric.whole-sums)

(That there is no term with $x^2$ is no loss. In $x^3+ax^2+bx+c$ put $x-\frac a3$ in the place of $x$, and it is gone. One only has to be able to [divide by $3$](/atom/fld.cubic.false-depress-always).)

Let $\omega=\frac{-1+\sqrt{-3}}2$. This is a cube root of $1$, and $1+\omega+\omega^2=0$. Look at the two sums

$$\begin{aligned}u&=x_1+\omega x_2+\omega^2x_3,\\ v&=x_1+\omega^2x_2+\omega x_3 .\end{aligned}$$

:::pause
Suppose that somebody tells you $u$ and $v$. Find $x_1$. Then find $x_2$.
+++
$u+v=2x_1+(\omega+\omega^2)(x_2+x_3)=2x_1-x_2-x_3=3x_1$, because $x_2+x_3=-x_1$.

For $x_2$ its factor has to become $1$ in both sums. So multiply $u$ by $\omega^2$ and $v$ by $\omega$:

$$\begin{aligned}\omega^2u+\omega v&=(\omega^2+\omega)x_1+2x_2\\ &\quad+(\omega^4+\omega^2)x_3=3x_2 .\end{aligned}$$
In the same way $\omega u+\omega^2v=3x_3$.
:::

So the two numbers $u$ and $v$, together with the sum $0$, know all three roots. These three sums are what the title of this section means.[^triangle]

[^triangle]: The same sums [take a triangle in the plane apart](/read/dev.geo.triangle.rounds.crooked-quadrilateral).

But are $u$ and $v$ easier to find than the roots?

## What six orders do to a sum

The names $x_1,x_2,x_3$ were given in some order. There are six orders, and each of them gives a value of $u$. If the $x_i$ are variables and not special numbers, the six values are different. This looks worse than before: three unknown roots have become six unknown sums.

Now let the roots move round by one place, so that $x_1,x_2,x_3$ become $x_2,x_3,x_1$.

:::pause
What becomes of $u$? And of $u^3$? What happens if only $x_2$ and $x_3$ change places?
+++
$x_2+\omega x_3+\omega^2x_1=\omega^2(x_1+\omega x_2+\omega^2x_3)=\omega^2u$. Here we used $\omega^3=1$. So $u$ is only multiplied by a cube root of $1$, and $u^3$ does not change at all.

If $x_2$ and $x_3$ change places, $u$ becomes $v$, and $v$ becomes $u$.
:::

So $u$ has the six values $u,\ \omega u,\ \omega^2u,\ v,\ \omega v,\ \omega^2v$. In general they form [two triangles][^triangles], and the third power folds each triangle into one point. For special roots some of these points coincide. If two roots are equal, the two triangles are the same. If $u$ or $v$ is $0$, its triangle is a single point.

[^triangles]: ![triangles]
  The six values of $u$ in the plane, for $x^3-3x-18$. Two triangles lie around $0$. With the third powers only two points would be left.

::live fld-radical/six

*Six orders, but at most two values of $u^3$.* And two unknown numbers are found from a quadratic equation, if one knows their sum and their product. The sum $u^3+v^3$ and the product $u^3v^3$ do not change when the roots change places. So they can be calculated from $p$ and $q$.

:::write two-invariants proof | The sum and the product
Show that $uv=-3p$ and $u^3+v^3=-27q$.
+++ hint
For the second one split $u^3+v^3=(u+v)(u+\omega v)(u+\omega^2v)$. You know $u+v=3x_1$.
+++
$uv=x_1^2+x_2^2+x_3^2+(\omega+\omega^2)(x_1x_2+x_1x_3+x_2x_3)$. The squares add up to $(x_1+x_2+x_3)^2-2p=-2p$. So $uv=-2p-p=-3p$.

We have $\omega u+\omega^2v=3x_3$. Multiply by $\omega^2$: $u+\omega v=3\omega^2x_3$. And $\omega^2u+\omega v=3x_2$ multiplied by $\omega$ gives $u+\omega^2v=3\omega x_2$. So $u^3+v^3=3x_1\cdot3\omega^2x_3\cdot3\omega x_2=27x_1x_2x_3=-27q$.
:::

So $u^3$ and $v^3$ are the two roots of $y^2+27qy-27p^3=0$. A square root gives $u^3$, a cube root gives $u$, and $\frac13(u+v)$ is a root of the cubic.

:::atom fld.radical.cardano | The formula and where it comes from
Let $K$ be a field whose characteristic is not $3$ and which contains $\omega$ with $\omega^2+\omega+1=0$. Let $x^3+px+q$ with $p,q\in K$ have the roots $x_1,x_2,x_3$ in $K$ or in a larger field.

(a) With $u$ and $v$ as above, $u^3$ and $v^3$ are the roots of $y^2+27qy-27p^3$, and
$$\begin{aligned}x_1&=\tfrac13(u+v),\\ x_2&=\tfrac13(\omega^2u+\omega v),\\ x_3&=\tfrac13(\omega u+\omega^2v) .\end{aligned}$$

(b) If $u'$ and $v'$ are *any* two numbers with $u'v'=-3p$ and $u'^3+v'^3=-27q$, the same three expressions with $u'$ and $v'$ give the three roots in some order.
:::

If one puts $U=\frac u3$ and $V=\frac v3$, one gets the old formula: $x=U+V$, where $U^3$ and $V^3$ are the two expressions under the cube roots. That (b) holds for any such pair, and not only for the $u$ and $v$ that we began with, is what makes the formula useful. We shall see the reason in the next section. The usual formula for the quadratic equation, which the opening uses, divides by $2$. So there the characteristic must not be $2$ either. But (a) and (b) hold in characteristic $2$ as well.

## Which cube roots?

Let $p\ne0$, and calculate with complex numbers. Then there are three cube roots $U$ and three cube roots $V$. That makes nine pairs, each with a sum $U+V$. The equation has three roots. Something is left over.

:::pause no
"Take any cube root of the first number and any cube root of the second one. Their sum is a root." For $x^3-3x-18$ we have $U^3=9+4\sqrt5=\left(\frac{3+\sqrt5}2\right)^3$ and $V^3=9-4\sqrt5$. Try it there. Is the sentence right?
+++
The real cube roots are $U=\frac{3+\sqrt5}2$ and $V=\frac{3-\sqrt5}2$. Their sum is $3$, and this is right. This also explains the calculator. Now take $\omega U$ and leave $V$. The sum $\omega U+V$ has the third power

$$(\omega U)^3+V^3+3\,\omega UV(\omega U+V)=18+3\omega(\omega U+V),$$

since $UV=\frac{9-5}4=1$. For a root of the equation it should be $18+3(\omega U+V)$. As $\omega\ne1$ and $\omega U+V\ne0$, this is not so.
:::

*The product decides.* We found $uv=-3p$, so $UV=-\frac p3$. If $p\ne0$, each $U$ has exactly one partner $V=-\frac p{3U}$. So exactly three of the nine pairs have the right product, and their sums are the three roots, each as often as it occurs. ([Another pair can give a root only by accident][^accident], namely $0$ if $q=0$.) If $p=0$ and $q\ne0$, exactly one of $U$ and $V$ is $0$, and there are only three pairs, whose sums are the three roots. If $p=q=0$, there is only the pair $U=V=0$, and $0$ is the root three times. The formula with its two cube root signs does not say this. One has to know it.

[^accident]: Put $f(x)=x^3+px+q$. As $U^3+V^3=-q$, we get $f(U+V)=(3UV+p)(U+V)$. If $3UV\ne-p$, this is $0$ only if $U+V=0$, and then $q=0$.

With this rule one can even begin at the end. Put $x=U+V$. Then

$$x^3=3UV\,x+U^3+V^3 .$$

:::pause
Compare with $x^3=-px-q$. Which two conditions on $U$ and $V$ are enough? Finish the solution without any permutation.
+++
It is enough that $3UV=-p$ and $U^3+V^3=-q$. Then $U^3$ and $V^3$ have the sum $-q$ and the product $-\frac{p^3}{27}$, so they are the roots of $y^2+qy-\frac{p^3}{27}$. With $U,V$ also $\omega U,\omega^2V$ and $\omega^2U,\omega V$ satisfy the two conditions. So each of the three sums is a root. That they are all the roots, each as often as it occurs, one sees by multiplying out:

$$\begin{aligned}&(t-U-V)(t-\omega U-\omega^2V)(t-\omega^2U-\omega V)\\ &\quad=t^3-3UV\,t-(U^3+V^3)=t^3+pt+q .\end{aligned}$$
:::

Rules for some kinds of these equations were found in Italy in the early sixteenth century, by Scipione del Ferro and again by Niccolò Tartaglia. Gerolamo Cardano printed the rule in 1545. What you have just read is a modern derivation. It is short, but it does not say why one should put $x=U+V$, why just two cube roots, and what to put for four roots or five. Joseph-Louis Lagrange asked this around 1770. His answer is the sum $u$.

::drills pairs

## What the square root says

The formula first takes a square root. What is this number? It is, up to a factor, the difference $u^3-v^3$. If one takes $v$, $\omega v$ or $\omega^2v$ from $u$, only two roots are left:

$$\begin{aligned}u-v&=(\omega-\omega^2)(x_2-x_3),\\ u-\omega v&=(1-\omega)(x_1-x_2),\\ u-\omega^2v&=(1-\omega^2)(x_1-x_3) .\end{aligned}$$

:::pause
Multiply the three lines. On the left use $(u-v)(u-\omega v)(u-\omega^2v)=u^3-v^3$, and on the right $(1-\omega)(1-\omega^2)=3$ and $\omega-\omega^2=\sqrt{-3}$.
+++
$$\begin{aligned}&u^3-v^3=\\ &\;3\sqrt{-3}\,(x_1-x_2)(x_1-x_3)(x_2-x_3) .\end{aligned}$$
:::

So the square root in the formula is the product of the three differences, times a fixed number. Let us call this product $\delta$. [It only sees whether an order of the roots is even or odd](/read/dev.grp.renaming.values.three-values). So this is the answer to the question at the beginning. *The square root belongs to the exchange of two roots, and the cube root to the round of three.* If the three roots are different, the square root tells $u^3$ from $v^3$, and these change places if two roots do. If $u\ne0$, the cube root tells $u$ from $\omega u$ and $\omega^2u$, and these change places if the roots move round.

And there is a surprise. Let $p$ and $q$ be real.

:::pause
Suppose that the three roots are real and different. Is $u^3$ real?
+++
No. $\delta$ is real and not $0$, so $u^3-v^3=3\sqrt{-3}\,\delta$ is not real. But $u^3+v^3=-27q$ is real. So $u^3$ is not real.
:::

[Exactly when all three roots are real and different][^casus], the number $\frac{q^2}4+\frac{p^3}{27}$ under the square root is negative, and one has to take a cube root of a number that is not real. In 1572 Rafael Bombelli was not frightened by this and calculated with $\sqrt{-1}$ until the result was real again. [Whether the detour can be avoided](/read/dev.fld.radical.real.no-shortcut) is a question of its own.

[^casus]: The number is $-\frac{\delta^2}{108}$. If all roots are real and different, $\delta^2>0$. If two roots are $a\pm bi$ with $b\ne0$, then $\delta$ is $i$ times a real number, and $\delta^2<0$. If two roots coincide, $\delta=0$.

::drills reading

## Four roots, and five

For $n$ roots there is a sum of the same kind, with a number $\zeta$ whose powers $1,\zeta,\ldots,\zeta^{n-1}$ are all the $n$th roots of $1$:

$$x_1+\zeta x_2+\zeta^2x_3+\cdots+\zeta^{n-1}x_n .$$

If the letters move round, it is only multiplied by a power of $\zeta$. So its $n$th power has fewer values than the sum itself.

:::atom fld.radical.resolvent-values | How many values are left
Let $n\ge2$, and let $\zeta$ in the field $K$ have the order $n$. The polynomial $(x_1+\zeta x_2+\cdots+\zeta^{n-1}x_n)^n$ takes exactly $(n-1)!$ different values if the $n$ variables are permuted in all ways.
:::

:::pause
How many are there for $n=3$, $4$ and $5$? Why is the number $n!$ divided by $n$?
+++
$2$, $6$ and $24$. The $n$ permutations that move the letters round keep the power the same. No others do: if a permutation makes $L'$ from the sum $L$ and $L'^n=L^n$, then $L'=\zeta^kL$ for some $k$. Compare the factors of each letter. Then all letters have moved by the same number of places. So the $n!$ orders fall into groups of $n$ with the same value.
:::

For three roots the number has fallen from three to two. For four roots it has grown from four to six. There one is lucky in another way: $x_1x_2+x_3x_4$ has [three values](/read/dev.grp.renaming.values.three-values), and an equation of degree four comes down to one of degree three.

For five letters the sum has $120$ values and its fifth power has $24$. So this way leads to an equation of degree $24$. Is there a better expression? Take complex coefficients again. The product of the differences has two values, which differ in the sign, so a square root can be the first step here too. When the sign is fixed, exactly the even permutations are left. But [these are stubborn](/atom/grp.permutations.small-index-in-an): if they give a polynomial in five independent letters more than one value, they give it at least five. (For special numbers in the place of the letters some values can coincide.)

:::pause
So after the first step no polynomial in five letters leads to an equation of degree $2$, $3$ or $4$. Have we proved that there is no formula?
+++
No. We have seen that *this method* stops. Somebody could still find a root by another way, perhaps with strange root signs that do not come from such expressions. To exclude this one has to look at [what a root sign can do at all](/read/dev.fld.radical.step.more-symmetries).
:::

::drills values

:::recall guess
This was your reason for the square root and the cube roots. Compare it with two and three values: first one finds $u^3$, one of *two* numbers, then $u$, one of *three*. (For special roots some of them coincide.)
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Look for an expression in the roots that changes little when the roots change places. If it has few values as a polynomial in letters, it is a root of an equation of small degree.
- $x_1+\omega x_2+\omega^2x_3$ is multiplied by a cube root of $1$ if the roots move round. So its cube has at most two values.
- The cube roots $U$ and $V$ belong together by $UV=-\frac p3$. If $p\ne0$, exactly three of the nine pairs have this product.
- The square root in the formula is the product of the differences of the roots, up to a factor.
- For five roots the method stops. This alone does not prove that there is no formula.
:::

## Problems

::problem x.fld.radical.cube-formula

:::write equal-roots proof | When two roots coincide
Let $p$ and $q$ be complex numbers, not both $0$, with $\frac{q^2}4+\frac{p^3}{27}=0$.

(a) Show with the formula that $x^3+px+q$ has the roots $2U$, $-U$, $-U$, where $U^3=-\frac q2$ and $U$ is chosen suitably. What does "suitably" mean here?

(b) Give all roots as rational expressions in $p$ and $q$, without any root sign.
+++ hint
In (a) both numbers under the cube roots are equal. Which $V$ belongs to $U$?
+++ hint
In (b) calculate $\frac qp$.
+++
If $p=0$, then $q=0$, and the other way round. So neither is $0$.

(a) Both $U^3$ and $V^3$ are $-\frac q2$, so $V=\omega^kU$ for some $k$. The product must be $UV=-\frac p3$. The number $\left(-\frac p3\right)^3=-\frac{p^3}{27}=\frac{q^2}4=(U^2)^3$. So $-\frac p3$ is $U^2$ times a cube root of $1$. If one replaces $U$ by $\omega U$, then $U^2$ is multiplied by $\omega^2$. So for exactly one of the three cube roots $U$ we have $U^2=-\frac p3$. This is the suitable one, and for it $V=U$. The roots are $U+V=2U$, and $\omega^2U+\omega U=-U$ twice.

(b) $q=-2U^3$ and $p=-3U^2$. So $\frac qp=\frac23U$ and $U=\frac{3q}{2p}$. The roots are $\frac{3q}p$ and twice $-\frac{3q}{2p}$.
:::

:::write quartic-by-lagrange proof | Four roots with three signs
Let $x_1,x_2,x_3,x_4$ be four numbers with $x_1+x_2+x_3+x_4=0$. Put

$$\begin{aligned}w_1&=x_1+x_2-x_3-x_4,\\ w_2&=x_1-x_2+x_3-x_4,\\ w_3&=x_1-x_2-x_3+x_4 .\end{aligned}$$

(a) Write $x_1,\ldots,x_4$ in terms of $w_1,w_2,w_3$.

(b) Show that $w_1^2,w_2^2,w_3^2$ only change places if the $x_i$ are permuted, and that $w_1w_2w_3$ does not change at all.

(c) Explain how one solves an equation $x^4+px^2+qx+r=0$ if one can solve cubic equations. How many signs may one choose freely?
+++ hint
In (b) it is enough to look at the exchanges of $x_1$ with each of the others, since these generate all permutations.
+++
(a) Add up: $w_1+w_2+w_3=3x_1-x_2-x_3-x_4=4x_1$. In the same way $4x_2=w_1-w_2-w_3$, $4x_3=-w_1+w_2-w_3$ and $4x_4=-w_1-w_2+w_3$.

(b) If $x_1$ and $x_2$ change places, $w_1$ stays, $w_2$ becomes $-x_1+x_2+x_3-x_4=-w_3$, and $w_3$ becomes $-w_2$. So the squares change places, and the product stays $w_1w_2w_3$. The exchanges of $x_1$ with $x_3$ and with $x_4$ do the same with other indices: one of the $w$ stays, and the other two change places and both change their sign. The three exchanges generate all permutations.

(c) The sum, the sum of the products in pairs and the product of $w_1^2,w_2^2,w_3^2$ do not change under any permutation, so they can be calculated from $p,q,r$. So the squares are the roots of a known cubic. Solve it, and take square roots. The product $w_1w_2w_3$ is known too. So if no $w_i$ is $0$, two signs can be chosen freely, and the third is then settled. Any of the four choices gives the same four numbers $x_i$ in some order, since to change two signs only permutes the four lines in (a). If some $w_i=0$, its sign does not matter, and the signs of the two others may be chosen freely.
:::
