---
title: Five roots
question: Why is there no formula for the fifth degree?
subject: Fields
treatise: correspondence
needs: >-
  You need complex numbers, and that to multiply two of them is to multiply their lengths and to add their angles. That one adds and turns is all that is used of them. It helps to know [which permutations of the roots an equation admits](R:dev.fld.symmetry.relations.which-permutations).
---

Five points in a plane. Take one and *drag it about*. Behind it a thread is spun, for the time that has passed.

[[swap|Let two change places]] [[turn|Let three go round]] [[random|Mix them all]]

The points are the solutions of an equation of the fifth degree,
$$x^5+a_1x^4+a_2x^3+a_3x^2+a_4x+a_5=0,$$
and the five small clocks below show its coefficients. If a point moves, they all move. But look at them when two points have changed places. *Every coefficient is home again, and two roots are not.*

For degree $2$ there is a formula that makes the solutions out of the coefficients, with a square root. In the sixteenth century such formulas were found in Italy for the degrees $3$ and $4$, with roots inside roots. For degree $5$ there is none, however many roots one puts into one another. **The dance of the points shows why**, and it also shows how one finds the formulas that there are.

## Two points
@ What does the sign of a square root do?

The equation $x^2+bx+c=0$ has the solutions $x_1,x_2$ with $x_1+x_2=-b$ and $x_1x_2=c$. A sum and a product do not care about the order. So when the points change places, $b$ and $c$ go round and come home.

[[two|Change places]] [[twice|Twice]]

[[#two]]Suppose now that a formula used only $+,-,\cdot,:$ and gave $x_1$. While the points dance, let it calculate all the time. At the beginning it says $x_1$, and it must go on saying the number that has come from $x_1$. In the end $b$ and $c$ are what they were, so it says what it said at first. But the point that was $x_1$ is now at $x_2$. So there is no such formula.

A square root helps, and here one sees how. Take
$$D=b^2-4c=(x_1-x_2)^2 .$$
While the points change places, the arrow from one to the other makes half a turn, and its square makes a whole one. *So $D$ goes once round zero, and $\sqrt D$ comes back as $-\sqrt D$.* It is not single-valued, and precisely therefore it can follow the points: $x_1=\frac12(-b+\sqrt D)$.

In general, let a number $e$ go for a walk that avoids zero and ends where it began. If it has gone $k$ times round zero, an $n$th root of $e$ that one follows has gone $k/n$ of a turn. It comes back multiplied by
$$\zeta^k,\qquad \zeta=\text{one }n\text{th of a turn}.$$

## There and back
@ What does no root notice?

Three points now, and two dances: in $a$ the points on the places $1$ and $2$ are exchanged, in $b$ those on the places $2$ and $3$.

[[a|a]] [[b|b]] [[ab|a, then b, then a back, then b back]]

[[#commutator]]Do $a$, then $b$, then $a$ backwards, then $b$ backwards. This is called the *commutator* of $a$ and $b$. If one does $a$ and then $a$ backwards, nothing has happened. But here $b$ lies in between, and *in the end the three points have gone round by one place.*

And what does a root say? Let $e$ be calculated from the coefficients with $+,-,\cdot,:$. After each of the four parts $e$ is home. In $a$ it goes $k$ times round zero, in $b$ it goes $l$ times, then $-k$ times and $-l$ times. Together that is
$$k+l-k-l=0 .$$
So every root of $e$ is home after a commutator: square roots, cube roots, and all others. The clocks below show four of them.

**So a formula for the degree $3$ needs a root inside a root.** For without that, everything in it is home after the dance, and the points are not.

## Three points
@ How does one find the formula?

The same dances tell us how to find it. We look for a quantity that hardly changes when the points are permuted. Let $\omega$ be a third of a turn, so that $1+\omega+\omega^2=0$, and take
$$\begin{aligned}u&=x_1+\omega x_2+\omega^2x_3,\\[2pt] v&=x_1+\omega^2x_2+\omega x_3 .\end{aligned}$$

[[third|Go round]] [[mirror|Exchange the last two]]

[[#cubic]]If the points go round by one place, $u$ and $v$ are only turned by a third, in opposite senses. *So $u^3$ and $v^3$ stay.* If the second and the third are exchanged, $u$ and $v$ change places. So $u^3+v^3$ and $uv$ do not notice any permutation, and such a quantity can be calculated from the coefficients. For $x^3+px+q=0$, where $x_1+x_2+x_3=0$, one finds
$$u^3+v^3=-27q,\qquad uv=-3p .$$
So $u^3$ and $v^3$ have a known sum and a known product. They are the solutions of a quadratic equation:
$$u^3=-\tfrac{27}2q+\sqrt{\tfrac{729}4q^2+27p^3}.$$
This is a square root, then comes a cube root, and with $v=-3p/u$ (if $u=0$, one takes the other sign of the square root; if that gives $0$ too, all three solutions are $0$) one has
$$x_1=\tfrac13(u+v).$$
Indeed $u+v=2x_1-x_2-x_3=3x_1$. This is the formula that Cardano printed in 1545. A cube root has three values, and they give the three solutions. {cubic}

The order of the roots is the order of the dances. The square root belongs to the exchange, and the cube root to the going round.

## Four points
@ How deep must a formula be?

Let us count. A formula has *depth* $0$ if it uses only $+,-,\cdot,:$, the coefficients and fixed numbers. If one also takes roots of things of depth $n$, and calculates with them, the depth is $n+1$. And a dance has depth $0$ if it is any dance after which the points stand on the old places in some order. Commutators of dances of depth $n$, one after another, have depth $n+1$.

*What has depth $n$ is home after each dance of depth $n$.*

*Proof.* For $n=0$ this holds, because the coefficients are home. Let it hold for $n$, and take a root of $e$, where $e$ has the depth $n$. After each dance of depth $n$, $e$ is home. So the root is multiplied by a fixed $\zeta^k$ in the one, by $\zeta^l$ in the other, and backwards by $\zeta^{-k}$ and $\zeta^{-l}$. After the commutator it is home. And with such roots everything that is calculated from them is home.

[[four1|Depth 1]] [[four2|Depth 2]] [[four3|Depth 3]]

[[#four]]For four points there are $24$ permutations. Dances of depth $1$ still give $12$ of them, the even ones. Those of depth $2$ give $4$: nothing, and the three in which the points change places in two pairs. *Those of depth $3$ give nothing any more*, for it does not matter in which order one does two such double exchanges. {four}

So a formula for the degree $4$ has at least the depth $3$. And there is one. It begins with $t=x_1x_2+x_3x_4$, which has only three values under all $24$ permutations. They are the solutions of a cubic equation, with $s_1,s_2,s_3,s_4$ for the sum of the roots and the sums of the products of two, three and four of them:
$$\begin{aligned}t^3-s_2t^2&+(s_1s_3-4s_4)\,t\\[2pt]&-(s_3^2+s_1^2s_4-4s_2s_4)=0 .\end{aligned}$$
That needs the depth $2$. One more square root for each of the three values, $w=\sqrt{s_1^2-4s_2+4t}$, gives
$$\begin{aligned}w_1&=x_1+x_2-x_3-x_4,\\[2pt] w_2&=x_1-x_2+x_3-x_4,\\[2pt] w_3&=x_1-x_2-x_3+x_4,\end{aligned}$$
and $x_1=\frac14(s_1+w_1+w_2+w_3)$. Of the signs one may choose two, and the third follows from $w_1w_2w_3=s_1^3-4s_1s_2+8s_3$. {quartic} (If one of the $w$ is $0$, its sign does not matter, and the others are free.)

## Five points
@ And why does it never end for five?

Degree $2$: depth $1$. Degree $3$: depth $2$. Degree $4$: depth $3$. For five points there is room for a trick.

[[five1|Depth 1]] [[five2|Depth 2]] [[five3|Depth 3]]

[[#five]]The numbers now stand for the places. Let three points go round: $1\to2\to4\to1$. Then three others: $2\to5\to3\to2$. Then the first backwards, then the second backwards. *What comes out is again a going round of three:* $1\to2\to3\to1$. The place $2$ is in both dances, and each of the others in one.

So the going round of three places is a commutator of two dances of the same kind. {three} The two are commutators of such dances themselves, and so on. **For each depth there is a dance after which three of the five points stand elsewhere.** The dance of depth $n$ consists of $4^n$ single ones. After it, everything of depth $n$ is home. The clocks show it: at depth $3$ a square root, a cube root of what contains it, and a square root of what contains that, all of them back in their places.

[[#none]]Now suppose that somebody has a formula of depth $n$ that gives a solution of every equation of the fifth degree. We let it calculate during the dance of depth $n$, beginning with the point that it gives, and we choose the places so that this point is one of the three that are moved. All the time it follows this point. In the end it says what it said at the beginning. But the point stands somewhere else. *So there is no such formula, of any depth.* {none} The same holds for each higher degree, for the other points may simply stand still.

Two things need care. A root may be followed only as long as what is under it is not zero, and one must not divide by zero. For five moving points this happens only if some polynomial in $x_1,\dots,x_5$, which is not zero everywhere, becomes zero. In the space of five complex numbers such a place has two real dimensions less than the whole. So it does not separate anything, and a dance can go around it with a detour as small as one likes. (Something that is zero everywhere we strike out of the formula beforehand.) And why does the formula go on giving a solution? A formula with roots has finitely many values, and for each equation at least one of them solves it. If we follow all of them on a small piece, the product of what one gets by putting them into the equation is zero there. Then one of the factors is zero on the whole piece, and hence, as it is a power series, all the way. We begin with this value.

## One single equation
@ What has been proved, and what not?

That *one* formula cannot do for all equations of the fifth degree. It may still be that every single equation has a formula of its own. For $x^5=2$ one can write down the solutions at once.

[[#one]]The points here are the solutions of $x^5-x-1=0$. One is real, about $1.1673$.

{T: None of them can be made from the whole numbers with $+,-,\cdot,:$ and roots, however one puts them into one another.}

The dance does not show this, for here nothing moves. But something remains of it. In a single equation, the permutations that count are those that [keep every relation between the roots](R:dev.fld.symmetry.relations.which-permutations). They form a group. {T0: The solutions can be written with roots exactly if taking commutators in this group, again and again, ends with nothing.} This is what Évariste Galois found, about 1830. For $x^5-x-1$, {T: all $120$ permutations keep all relations with rational coefficients}, and we have seen that with five points it does not end.

On the other hand the dance shows more than Galois' theory. In the proof a root was only something that comes back after a commutator. A logarithm does so too: after a dance it has grown by $2\pi i\,k$, and the commutator takes this back. And whoever builds $e^x$ or $\sin x$ into the formula has gained nothing, for they have only one value. {T0: So no formula from roots, logarithms, exponentials and sines solves all equations of the fifth degree.}

Vladimir Arnold taught this proof to pupils in Moscow in the 1960s. That there is no formula was proved by Niels Henrik Abel in 1824, after Paolo Ruffini, whose proof had a gap.

::inquiries
