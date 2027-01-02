---
id: dev.geo.constructions.seventeen.which-corners-belong-together
title: Which polygons can be drawn?
status: draft
commission: the reading "which-polygons-can-drawn" of the inquiry "constructible" in docs/proposals/levels
mathematics: dev.geo.constructions.seventeen.which-corners-belong-together/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.reach.galois-criterion, capability: apply}
  - {atom: geo.constructions.carlyle, capability: apply}
  - {atom: fld.draw.arithmetic, capability: recall}
---

Put a regular polygon with $17$ corners on the unit circle, and give the corners the numbers $0,1,\dots,16$. The corner $0$ is the point $(1,0)$. Now take the corners $1,2,4,8$, double their first coordinates and add:

$$1.86494\ldots+1.47801\ldots+0.18453\ldots-1.96594\ldots=1.56155\ldots$$

This number is an old acquaintance: it is $\frac{\sqrt{17}-1}2$.

Now take the corners $1,2,3,4$ instead. Their sum is $4.4189\ldots$, and whatever one tries, no formula with rational numbers, the four operations and a single square root gives this number.

:::write guess line
What do the corners $1,2,4,8$ have in common that the corners $1,2,3,4$ do not? Guess.
:::

## The symmetry that one sees, and another one

Everybody sees the symmetry of a regular polygon: it can be turned by one corner. But this does not help here. The sum of $1,2,4,8$ becomes the sum of $2,3,5,9$, and that is a different number.

We look for a symmetry of *numbers*. Let $\zeta$ be the corner $1$ as a complex number, so $\zeta=\cos\frac{360°}{17}+i\sin\frac{360°}{17}$. The corner $k$ is $\zeta^k$. A symmetry of the field $\mathbb{Q}(\zeta)$ respects sums and products. In particular it keeps the number $1$, and this is the corner $0$. So a rotation that moves the corners cannot be such a symmetry.

:::pause
Where can a symmetry $\sigma$ of the field $\mathbb{Q}(\zeta)$ send $\zeta$? And where does it then send the corner $k$?
+++
From $\zeta^{17}=1$ we get $\sigma(\zeta)^{17}=1$, so $\sigma(\zeta)$ is a corner again. It is not the corner $0$, since $\sigma$ sends only $1$ to $1$. So $\sigma(\zeta)=\zeta^m$ with $1\le m\le16$. The corner $k$ goes to $\sigma(\zeta^k)=\zeta^{mk}$, the corner $mk$, counted modulo $17$.
:::

So the symmetries *multiply the numbers of the corners*. They tear neighbours apart, except when $m=1$ or $m=-1$. [The multiplication by $3$][^jump], for example, carries the corners $1,2,3$ to $3,6,9$. No motion of the plane does this.

[^jump]: ![jump]
  The multiplication by $3$. The path from corner to corner runs through $1,3,9,10,13,5,\dots$ and meets all corners except the corner $0$.

Do all $16$ values of $m$ give a symmetry? Yes, because the number $\zeta$ has the degree $16$ over $\mathbb{Q}$. The corners other than $0$ are the roots of

$$X^{16}+X^{15}+\dots+X+1 ,$$

and this polynomial [is irreducible][^eisenstein]. So $\mathbb{Q}(\zeta)$ has as many symmetries as its degree says, and they are the $16$ maps $\zeta\mapsto\zeta^m$.

[^eisenstein]: Insert $X+1$ for $X$. The polynomial becomes $\frac{(X+1)^{17}-1}X$. All its coefficients except the first are divisible by $17$, and the last one is $17$ itself. Then Eisenstein's criterion applies. [Cyclotomic polynomials of prime powers](/atom/ring.roots.cyclotomic-prime-power)

## Corners that belong together

Now watch $1,2,4,8$ while one *doubles* the numbers. The corner $1$ goes to $2$, then to $4$, to $8$, and to $16$. But $16=-1$ is the mirror image of $1$, and it has the same first coordinate! So for the first coordinates the four corners go round in a circle:

$$1\to2\to4\to8\to1 .$$

Their sum does not change at all. The other corners behave in the same way: $3\to6\to5\to7\to3$, up to mirror images, since $12=-5$ and $10=-7$.

::live fld-draw/corners

We write $c_k=2\cos\frac{k\cdot360°}{17}=\zeta^k+\zeta^{-k}$. So $c_k=c_{-k}$. Let

$$A=c_1+c_2+c_4+c_8,\qquad B=c_3+c_6+c_5+c_7 .$$

:::pause yes
Before we go on: is it important that $1,2,4,8$ are powers of $2$? Do the powers of $2$ belong together in a polygon with $13$ corners as well?
+++
There, doubling gives $1,2,4,8,16=3,6,12$, and only $12$ is the mirror image of $1$. So the six corners $1,2,4,5,3,6$ (as $8=-5$) belong together, and these are all, up to mirror images. Their sum is just $-1$. For one square root the doubling must visit exactly *half* of the mirror pairs. For $17$ it visits four of the eight, because $2^4=16=-1$. To come back early is not enough: with $31$ corners it visits $1,2,4,8,16=-15$ and is back, five of fifteen pairs, and this sum has degree $3$.
:::

The sum $A+B$ is easy. All $17$ corners together have the sum $0$, so $1+A+B=0$ and $A+B=-1$. What is the product? It consists of $16$ products, and for each of them

$$c_jc_k=c_{j+k}+c_{j-k}.$$

One can multiply all this out. But one can also see the result without calculating.

:::pause
The product $AB$ is a sum of $32$ numbers $c_n$. None of them is $c_0$. Say $c_1$ occurs $m$ times among them and $c_3$ occurs $n$ times. Use the doubling and the tripling of the numbers to find $m$ and $n$.
+++
Doubling the numbers permutes the four terms of $A$ and the four terms of $B$. So it permutes the $32$ terms of the product. Therefore $c_1,c_2,c_4,c_8$ all occur $m$ times, and $c_3,c_6,c_5,c_7$ all occur $n$ times. So $AB=mA+nB$ and $4m+4n=32$.

Tripling sends $1,2,4,8$ to $3,6,12,24$, that is, to $3,6,5,7$, up to mirror images. So it exchanges $A$ and $B$, and the product stays the same. Therefore $m=n$. So $m=n=4$, and $AB=4(A+B)=-4$.
:::

[None of the terms is $c_0$][^noone], because no number $j$ from the first family is equal to $\pm k$ with $k$ from the second.

[^noone]: The two families together contain each of the numbers $1,\dots,8$ exactly once.

So $A$ and $B$ are the solutions of $x^2+x-4=0$. One of them is positive and one is negative. Now $c_1>c_2>\sqrt2$, because the angles are smaller than $45°$, further $c_4>0$ and $c_8\ge-2$. So $A>0$, and this gives $A=\frac{-1+\sqrt{17}}2$, as promised. The square root of $17$ comes from the symmetry and not from a lucky calculation.

And $1,2,3,4$? Their sum also has images under the symmetries. But no multiplication, except by $\pm1$, sends this family to itself. So [the sum has eight different images][^eight], and its degree is $8$. A number that comes from rational numbers with one square root has a degree of at most $2$.

[^eight]: The numbers $c_1,\dots,c_8$ are linearly independent over $\mathbb{Q}$. A relation between them would be a polynomial equation for $\zeta$ of degree at most $16$ without a constant term. Divided by $\zeta$ it would have degree at most $15$. So different families have different sums.

How large is the degree in general? In this paragraph let $p$ be an odd prime, $\zeta_p=\cos\frac{360°}p+i\sin\frac{360°}p$, $c_k=\zeta_p^k+\zeta_p^{-k}=2\cos\frac{k\cdot360°}p$ and $j\ne0$ one of the $p$ corners. Multiply $j$ again and again by a number $m$ that is not a multiple of $p$, until you are back at $j$ or at its mirror image. Say that you have visited $d$ mirror pairs. Their $2d$ numbers are the products $jh$, where $h$ runs through the group $H$ that $m$ and $-1$ generate among the $p-1$ numbers other than $0$. A symmetry multiplies all numbers by some $u$ and makes the family $ujH$ out of $jH$. These families are the cosets of $H$. Two different ones have no number in common, and there are $\frac{p-1}{2d}$ of them. As for $17$, [different families have different sums][^any-prime]. So the sum has $\frac{p-1}{2d}$ different images, and this is its degree.

[^any-prime]: The polynomial $X^{p-1}+\dots+X+1$ is irreducible for each prime $p$, by the same proof. So $\zeta_p$ has degree $p-1$, and a relation between $c_1,\dots,c_{(p-1)/2}$ would again give an equation for $\zeta_p$ of a degree that is at most $p-2$.

::drills families

## Halve again

One has split the $8$ numbers $c_k$ into two families of four. Split each family into two pairs, by doubling *twice*: $1\to4\to1$ and $2\to8\to2$. And $3\to5\to3$ and $6\to7\to6$. Let

$$a=c_1+c_4,\quad a'=c_2+c_8,\quad b=c_3+c_5,\quad b'=c_6+c_7 .$$

Then $a+a'=A$, and the product is $aa'=c_3+c_1+c_7+c_8+c_6+c_2+c_5+c_4=-1$. In the same way $b+b'=B$ and $bb'=-1$. So these numbers come from quadratic equations with the coefficients $A$ and $B$. And at last $c_1+c_4=a$ and $c_1c_4=c_5+c_3=b$. Each equation is solved by [a circle][^carlyle]. And which solution is which? As $c_1$ and $c_4$ are positive, so are $a$ and $b$, and $c_1>c_4$.

[^carlyle]: The circle with the diameter from $(0,1)$ to $(s,q)$ marks the solutions of $x^2-sx+q=0$ on the axis. [What does each stroke of the pencil solve?](/read/dev.fld.draw.criterion.what-a-stroke-solves)

:::atom geo.constructions.seventeen | Seventeen corners with four circles
Draw four circles, each with a diameter that begins at $(0,1)$, and mark where they meet the horizontal axis.

(1) The diameter to $(-1,-4)$ gives $A>0$ and $B<0$.

(2) The diameter to $(A,-1)$ gives $a>0$.

(3) The diameter to $(B,-1)$ gives $b>0$.

(4) The diameter to $(a,b)$ gives $2\cos\frac{360°}{17}$ as the larger number.
:::

The tower behind this drawing is $\mathbb{Q}\subset\mathbb{Q}(A)\subset\mathbb{Q}(a)\subset\mathbb{Q}(c_1)$, and it belongs to [the chain of subgroups][^chain] of the multiplications: all, those by powers of $2$, those by powers of $4$, those by $\pm1$. They have $16$, $8$, $4$ and $2$ elements. These are three steps, but the drawing has four circles. The second step takes two of them, one for $a$ and one for $b$, although $b$ [already lies in $\mathbb{Q}(a)$][^both]. Gauss found this at the age of eighteen.

[^both]: From $c_k^2=c_{2k}+2$ we get $a^2=c_2+c_8+4+2c_1c_4=a'+4+2b$, and $a'=-\frac1a$.

[^chain]: ![halving]
  The eight pairs of corners, halved three times. Each halving costs one square root.

## Which numbers of corners?

What have we used of $17$? That it is a prime $p$ for which $p-1=16$ is a power of $2$. From now on let $\zeta$ be the corner $1$ of the polygon with $n$ corners that we are looking at, so $\zeta=\cos\frac{360°}n+i\sin\frac{360°}n$, and again $c_k=\zeta^k+\zeta^{-k}$. The polygon can be drawn exactly if [the number $c_1$][^polygon] can be drawn.

First let $n=p$ be an odd prime. The field $\mathbb{Q}(\zeta)$ has the degree $p-1$. It contains all roots of the polynomial of $\zeta$. The number $c=2\cos\frac{360°}p$ is real, and $\zeta$ is a root of $X^2-cX+1$ but not real. So $c$ has the degree $\frac{p-1}2$.

All roots of the minimal polynomial of $c$ are images $\zeta^m+\zeta^{-m}$ of $c$. So they lie in $\mathbb{Q}(\zeta)$ too, and the field that they generate has a degree that divides $p-1$. If $p-1$ is a power of $2$, [the criterion with all roots][^criterion] says that $c$ and the polygon can be drawn. If not, the degree $\frac{p-1}2$ is not a power of $2$, and it cannot. For $p=7$ the degree is $3$, and for $p=11$ it is $5$.

[^polygon]: If $c_1$ can be drawn, so can the corner $\left(\frac{c_1}2,\sqrt{1-\frac{c_1^2}4}\right)$ of the unit circle, and one lays off its distance from $(1,0)$ again and again. Conversely let any regular polygon with $n$ corners be drawn, of any size and in any place. Then one finds its centre, its radius $R$ and its side $s$. We have $s^2=R^2(2-c_1)$, so $c_1=2-\frac{s^2}{R^2}$.

[^criterion]: [Is a power of two enough?](/read/dev.fld.reach.quartic-test.two-ladders)

:::pause
Which primes have the form $2^m+1$? Show that $m$ must itself be a power of $2$, if $m\ge1$. Use that $x+1$ divides $x^u+1$ for odd $u$.
+++
Suppose that $m=uv$ with an odd number $u>1$. Insert $x=2^v$: the number $2^v+1$ divides $2^{uv}+1=p$. It is greater than $1$ and smaller than $p$. So $p$ would not be a prime.
:::

Now the other numbers. If the polygon with $n$ corners can be drawn, so can the one with $2n$ corners, by halving angles. The powers of $2$ begin with the square. If the ones with $k$ and $l$ corners can be drawn and $k,l$ are coprime, then so can the one with $kl$ corners. For there are integers $u,v$ with $ul+vk=1$, so $\frac1{kl}=u\cdot\frac1k+v\cdot\frac1l$. One goes $u$ steps along the first polygon and $v$ steps along the second, backwards if the number is negative. For $15$ for example, $\frac1{15}=2\cdot\frac15-\frac13$: two steps along the pentagon and one step back along the triangle.

:::pause no
"Then the polygon with $9$ corners can be drawn as well, since $9=3\cdot3$." Is this right?
+++
No. $3$ and $3$ are not coprime, and with steps of the size $\frac13$ one never leaves the triangle. For $p^2$ corners the degree of $\zeta$ is $p(p-1)$, so that of the cosine is $\frac{p(p-1)}2$. It contains the odd factor $p$. For $9$ corners it is $3$. So no square of an odd prime may divide $n$.
:::

:::atom geo.constructions.gauss-wantzel | The polygons for ruler and compass
Let $n\ge3$. The regular polygon with $n$ corners can be drawn with ruler and compass if and only if
$$n=2^ap_1p_2\cdots p_r$$
with $a\ge0$, $r\ge0$ and different primes $p_i$ of the form $2^{2^k}+1$.
:::

Such primes are $3$, $5$, $17$, $257$ and $65537$. For $2^{32}+1$ Fermat believed that it is a prime. But Euler found the factor $641$. Nobody has found a sixth prime of this form, and nobody has proved that there is none. So we know exactly *what* decides, but we do not know whether the list of polygons with an odd number of corners is longer than the $31$ [that come from these five][^thirtyone].

[^thirtyone]: Each of the five primes may be taken or left out, and one must take at least one. This gives $2^5-1=31$ products. The largest is $2^{32}-1=4294967295$.

::drills polygons

:::recall guess
This was your guess about $1,2,4,8$. Say it now with one word from the arithmetic of remainders.
:::

:::write whole-proof proof | One square root in every polygon of this kind
Let $p$ be a prime with $p=4h+1$, and let $c_k=2\cos\frac{k\cdot360°}p$. Let $g$ be a generator of the units modulo $p$, that is, its powers are all remainders except $0$. Let $A$ be the sum of the $c_k$ over the *even* powers $k=g^0,g^2,g^4,\dots$, where each mirror pair $\{k,-k\}$ is taken once, and let $B$ be the same sum over the odd powers. Prove that $A+B=-1$ and $AB=-h$, and find $A$ and $B$ up to their order.
+++ hint
Why does the mirror image $-k$ belong to the same family as $k$?
+++ hint
Count the terms $c_n$ in $AB$, and use the multiplication by $g$.
+++
There are $4h$ units. The number $g^{2h}$ has the square $1$ and is not $1$, so it is $-1$. As $2h$ is even, $k$ and $-k$ belong to the same family. So each family consists of $2h$ numbers, that is, of $h$ mirror pairs.

All $p$ corners have the sum $0$, so $1+A+B=0$.

The product $AB$ is the sum of $c_{j+k}+c_{j-k}$ over the $h$ pairs $\pm j$ of the first family and the $h$ pairs $\pm k$ of the second. These are $2h^2$ terms. None is $c_0$, since $j\ne\pm k$. The multiplication by $g$ sends the first family to the second and the second to the first. So it permutes the $2h^2$ terms, up to mirror images. By repeating it one can get from each unit to every other one. So each of the $2h$ different numbers $c_n$ occurs equally often, namely $\frac{2h^2}{2h}=h$ times. Therefore $AB=h(A+B)=-h$.

So $A$ and $B$ are the roots of $x^2+x-h$, that is, $\frac{-1\pm\sqrt{1+4h}}2=\frac{-1\pm\sqrt p}2$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The symmetries that decide are not the rotations. They multiply the numbers of the corners.
- Corners belong together if a multiplication leads round among them. Let $p$ be an odd prime, and multiply again and again by a number that is not a multiple of $p$. If the way from a corner other than $0$ leads through $d$ mirror pairs until it is back at the first pair, the sum of their numbers $c_k$ has the degree $\frac{p-1}{2d}$. The longer the way, the smaller the degree.
- For $17$ corners one halves the $16$ symmetries three times. Each time costs one square root. The drawing has four circles, because the second step takes two.
- For $n\ge3$ the regular polygon with $n$ corners can be drawn exactly if $n$ is a power of $2$ times different primes of the form $2^{2^k}+1$. There may be no such prime, and the power may be $1$.
- To find a product of two such sums, do not multiply. Count, and use the symmetry.
:::

## Problems

::problem x.fld.reach.thirteen

:::write pentagon-again proof | The pentagon in two strokes
(a) Use the whole proof with $p=5$ to find $2\cos72°$ and $2\cos144°$.

(b) Which circle gives both numbers on the axis?

(c) Show that a diagonal of the regular pentagon is $\frac{1+\sqrt5}2$ times as long as a side.
+++ hint
The distance of the corners $j$ and $k$ is $|\zeta^j-\zeta^k|=|\zeta^{j-k}-1|$, and its square is $2-c_{j-k}$.
+++
(a) Here $h=1$, and the families are the pairs $\{1,4\}$ and $\{2,3\}$. So $A=c_1=2\cos72°$ and $B=c_2=2\cos144°$ are the roots of $x^2+x-1$. As $c_1>0>c_2$, we get $c_1=\frac{-1+\sqrt5}2$ and $c_2=\frac{-1-\sqrt5}2$.

(b) The circle with the diameter from $(0,1)$ to $(-1,-1)$.

(c) The square of the side is $|\zeta-1|^2=2-c_1$, and that of a diagonal is $|\zeta^2-1|^2=2-c_2$. We have $c_1^2=c_2+2$ and $c_2^2=c_4+2=c_1+2$. The quotient of the diagonal and the side is therefore the root of $\frac{2-c_2}{2-c_1}$. Now $(2-c_1)(2+c_1)=4-c_1^2=2-c_2$. So the quotient is $\sqrt{2+c_1}=\sqrt{c_2^2}=-c_2=\frac{1+\sqrt5}2$.
:::

:::write no-rotation proof | Which angles come with a polygon?
Let $n\ge3$, and suppose that the regular polygon with $n$ corners can be drawn.

(a) Show that for every divisor $d\ge3$ of $n$ the polygon with $d$ corners can be drawn.

(b) Show that the angle of $1°$ belongs to a polygon that cannot be drawn. For which whole numbers $k$ with $1\le k\le360$ can the angle of $k°$ be drawn?

(c) Let $m$ and $n$ be numbers for which the polygons can be drawn. For which pairs can the polygon with $\operatorname{lcm}(m,n)$ corners be drawn?
+++ hint
In (b), write $\frac k{360}$ in lowest terms.
+++
(a) Join every $\frac nd$-th corner.

(b) $1°$ belongs to $360=2^3\cdot3^2\cdot5$ corners. As $9$ divides $360$, it cannot be drawn. Let $\frac k{360}=\frac uv$ in lowest terms. If the angle of $k°$ can be drawn, then so can all its multiples, and among them there is $\frac{360°}v$, since $u$ has an inverse modulo $v$. Conversely, $k°$ is a multiple of $\frac{360°}v$. So the condition is that the polygon with $v$ corners can be drawn, or that $v\le2$. As $v$ divides $360$, this fails exactly if $9$ divides $v$. This happens exactly if $3$ does not divide $k$. So the angles are those with $3\mid k$.

(c) For all pairs. Write $m=2^a\prod_{p\in S}p$ and $n=2^b\prod_{p\in T}p$ with sets $S,T$ of primes of the form $2^{2^k}+1$. Then the least common multiple is $2^{\max(a,b)}\prod_{p\in S\cup T}p$, and this has the same form.
:::
