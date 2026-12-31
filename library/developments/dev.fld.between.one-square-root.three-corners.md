---
id: dev.fld.between.one-square-root.three-corners
title: Which square roots hide in a regular polygon?
status: draft
commission: the reading "what-all-eighth-roots-unity" of the inquiry "galois" in docs/proposals/levels
mathematics: dev.fld.between.one-square-root.three-corners/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.galois.correspondence, capability: apply}
  - {atom: grp.foundations.primitive-root-mod-p, capability: recall}
  - {atom: grp.foundations.subgroups-of-cyclic, capability: recall}
---

Draw a regular heptagon in the unit circle, with one corner at the number $1$. Number the corners $0,1,\dots,6$, beginning at $1$. As complex numbers they are the powers $\zeta^k$ of $\zeta=e^{2\pi i/7}$.

Add the corners $1$, $2$ and $4$. The sum is

$$\zeta+\zeta^2+\zeta^4=\frac{-1+\sqrt{-7}}2 .$$

Seven equal steps round a circle, and out comes a square root. Try the corners $1$, $2$ and $3$ instead: you find nothing of the kind.

:::write guess line
What is special about $1,2,4$? Does the heptagon perhaps also hide $\sqrt2$, or $\sqrt7$, or $\sqrt{-3}$? Guess.
:::

## The heptagon by hand

Look at $1,2,4$ and double each number modulo $7$: you get $2,4,1$. So doubling keeps the set. If one multiplies by $3$, one gets $3,6,5$, the *other* three corners. Let

$$\eta=\zeta+\zeta^2+\zeta^4,\qquad\eta'=\zeta^3+\zeta^5+\zeta^6 .$$

[Two triangles][^triangles] share the heptagon, except the corner $0$.

[^triangles]: ![triangles]
  The corners $1,2,4$ and the corners $3,5,6$. Each triangle is the mirror image of the other.

:::pause
What is $\eta+\eta'$? And how many terms does the product $\eta\eta'$ have? Sort them.
+++
All seven corners together give $0$, so $\eta+\eta'=-1$. The product has nine terms $\zeta^{a+b}$. Three of them are $1$, for $1+6$, $2+5$ and $4+3$. The other six are $\zeta^{1+3},\zeta^{1+5},\zeta^{2+3},\zeta^{2+6},\zeta^{4+5},\zeta^{4+6}$, so $\zeta^4,\zeta^6,\zeta^5,\zeta,\zeta^2,\zeta^3$, each once. Together $\eta\eta'=3-1=2$.
:::

So $\eta$ and $\eta'$ are the roots of $X^2+X+2$, and this gives $\frac{-1\pm\sqrt{-7}}2$. Which of the two is $\eta$? Its imaginary part is $\sin\frac{2\pi}7+\sin\frac{3\pi}7-\sin\frac\pi7$, and this is positive, since $\sin\frac{2\pi}7>\sin\frac\pi7$. So $\eta$ has the plus sign, if $\sqrt{-7}$ means $i\sqrt7$. The calculation is done. But why did it come out so well? And is there another square root somewhere?

## What the symmetries say

The field $\mathbb{Q}(\zeta)$ has the degree $6$, and it is Galois over $\mathbb{Q}$. Its symmetries send $\zeta$ to $\zeta^k$ with $k=1,\dots,6$. In general:

:::atom fld.galois.cyclotomic | The symmetries of a regular polygon as a field
Let $\zeta=e^{2\pi i/n}$. The field $\mathbb{Q}(\zeta)$ is Galois over $\mathbb{Q}$. For each unit $k$ modulo $n$ there is exactly one automorphism with $\zeta\mapsto\zeta^k$, and there are no others. So the group is isomorphic to the group of the units modulo $n$.
:::

[We quote this.][^quoted] The corners are not turned here. They are *multiplied*: corner $a$ goes to the corner $ka$ modulo $n$. For $k=-1$ this is the reflection in the real axis. For the other $k\ne1$ it usually looks wild as a movement of the polygon.

[^quoted]: For a prime number $n$ it follows from Eisenstein's criterion. In the polynomial $1+X+\dots+X^{n-1}=\frac{X^n-1}{X-1}$ one puts $X+1$ in the place of $X$ and gets $\frac{(X+1)^n-1}X$. Its leading coefficient is $1$, all others are divisible by $n$, and the last one is $n$. So it is irreducible, and the polynomial with $X$ is irreducible too.

:::pause
A set $S$ of corners other than $0$ of a polygon with a prime number $p$ of corners has the sum $\sum_{a\in S}\zeta^a$. What are the images of this number, and how does one read off its degree? (The numbers $\zeta,\dots,\zeta^{p-1}$ are linearly independent over $\mathbb{Q}$.)
+++
The images are the sums for the sets $kS$. Different sets have different sums, because of the independence. The degree of a number is the number of its images. So the degree is the number of different sets among $S,2S,\dots,(p-1)S$.
:::

For $\{1,2,4\}$ there are only two sets. For $\{1,2,3\}$ there are six: $123$, $246$, $362$, $415$, $531$, $654$. So $\zeta+\zeta^2+\zeta^3$ has the degree $6$, and it generates the whole field.

::live fld-between/corners

::drills degree

## One square root, up to rational factors

Now we want *all* square roots of rational numbers in $\mathbb{Q}(\zeta)$ for a prime number $p$ of corners. The rational ones, such as $\sqrt4$, do not interest us. A square root that is not rational generates a field of degree $2$. Two of them generate the same field [exactly if one is a rational multiple of the other][^class]. So we count them up to rational factors, and then we count fields of degree $2$. By [the correspondence][^galois] fields of degree $2$ belong to subgroups of index $2$. So let us count these.

[^class]: By the formula for quadratic equations each field of degree $2$ over $\mathbb{Q}$ is $\mathbb{Q}(\sqrt d)$ with a rational $d$. Let the square of $a+b\sqrt d$ be rational, with rational $a$ and $b\ne0$. The square is $a^2+b^2d+2ab\sqrt d$, so $2ab=0$ and $a=0$. So the only square roots of rational numbers in this field that are not rational are the multiples $b\sqrt d$.

[^galois]: [Do the subgroups find every field in between?](/read/dev.fld.galois.correspondence.two-missing-fields)

:::pause
The units modulo a prime number $p$ [form a cyclic group][^cyclic] of order $p-1$. How many subgroups of index $2$ does it have, for odd $p$? Which numbers does such a subgroup contain?
+++
A cyclic group has exactly one subgroup for each divisor of its order. As $p-1$ is even, there is exactly one of index $2$. If $g$ generates the units, it consists of the even powers of $g$. These are the *squares* modulo $p$.
:::

[^cyclic]: [Why are the units modulo a prime cyclic?](/read/dev.grp.foundations.primitive-root-mod-p.units-of-a-prime)

So for odd $p$ there is exactly one field of degree $2$. For $p=7$ the squares among the units are $1,4,9=2$. That is what is special about $1,2,4$! The heptagon hides $\sqrt{-7}$ and its rational multiples. Apart from rational numbers it hides no other square root of a rational number: not $\sqrt2$, not $\sqrt7$ and not $\sqrt{-3}$. *The group says that there is only one up to rational factors, before anybody calculates. Which one it is, the calculation says.*

Which square root is it for other odd prime numbers? One leaves out the corner $0$. Among the other corners one adds those whose numbers are squares modulo $p$, and subtracts those whose numbers are not. Let $\left(\frac tp\right)$ be $1$ if $t$ is a square modulo $p$ and not divisible by $p$, and $-1$ if $t$ is no square, and $0$ if $p$ divides $t$. The number

$$g=\sum_{t=1}^{p-1}\left(\frac tp\right)\zeta^t$$

is called the *Gauss sum*. An automorphism $\zeta\mapsto\zeta^k$ leaves it as it is if $k$ is a square, and turns it into $-g$ if not. So $g^2$ is fixed by all automorphisms, and it is a rational number. For $p=7$ we have $g=\eta-\eta'$ and $g^2=(\eta+\eta')^2-4\eta\eta'=1-8=-7$.

:::pause
Do the same for the pentagon. Which corners other than $0$ have squares as their numbers, and what is $g^2$?
+++
The squares modulo $5$ other than $0$ are $1$ and $4$. With $\eta=\zeta+\zeta^4$ and $\eta'=\zeta^2+\zeta^3$ we have $\eta+\eta'=-1$ and $\eta\eta'=\zeta^3+\zeta^4+\zeta^6+\zeta^7=-1$. So $g^2=1+4=5$. The pentagon hides $\sqrt5$, without a minus sign.
:::

:::atom fld.between.one-square-root | One field of degree 2 for an odd prime number of corners
Let $p$ be an odd prime number and $\zeta=e^{2\pi i/p}$. The field $\mathbb{Q}(\zeta)$ contains exactly one field of degree $2$ over $\mathbb{Q}$. It is $\mathbb{Q}(\sqrt p)$ if $p$ leaves the remainder $1$ on division by $4$, and $\mathbb{Q}(\sqrt{-p})$ if it leaves the remainder $3$.
:::

What remains is to calculate $g^2$ for all $p$ at once. It is the same sorting as for $7$. Multiply out:

$$g^2=\sum_{s,t}\left(\frac{st}p\right)\zeta^{s+t} .$$

Put $t=su$. This is allowed, since $s$ is a unit. Then $\left(\frac{st}p\right)=\left(\frac{s^2u}p\right)=\left(\frac up\right)$, and $\zeta^{s+t}=\zeta^{s(1+u)}$. So for a fixed $u$ one adds $\zeta^{s(1+u)}$ over all $s=1,\dots,p-1$.

:::pause
How large is this inner sum for $u=-1$? How large for all other $u$? Finish the calculation. There are as many squares as other units.
+++
For $u=-1$ all $p-1$ terms are $1$. For the others $s(1+u)$ runs through all units, and the sum is $-1$. This is the same as $-1$ for *every* $u$, and $p$ more for $u=-1$. The symbols add up to $0$. So $g^2=-\sum_u\left(\frac up\right)+p\left(\frac{-1}p\right)=p\left(\frac{-1}p\right)$.
:::

And $-1$ is a square modulo $p$ exactly if the cyclic group of $p-1$ units contains an element of order $4$, so if $4$ divides $p-1$. This gives the two cases.

## Eight corners

If the number of corners is not a prime number, there may be more. For the octagon the units are $1,3,5,7$, and the square of each is $1$ modulo $8$. So there are *three* subgroups with two elements, $\{1,3\}$, $\{1,5\}$ and $\{1,7\}$, and three fields of degree $2$.

:::pause
Let $\zeta=e^{2\pi i/8}=\frac{1+i}{\sqrt2}$. Find a number for each of the three subgroups. Begin with the orbit sums $\zeta+\zeta^3$, $\zeta+\zeta^5$ and $\zeta+\zeta^7$. One of them says nothing.
+++
$\zeta+\zeta^7=\sqrt2$ and $\zeta+\zeta^3=i\sqrt2=\sqrt{-2}$. But $\zeta^5=-\zeta$, so $\zeta+\zeta^5=0$. For $\{1,5\}$ take $\zeta^2=i$ instead, since $\zeta^{10}=\zeta^2$. So the octagon hides $\sqrt2$, $\sqrt{-2}$ and $\sqrt{-1}$.
:::

[Three ways][^pairings] to pair the four corners $1,3,5,7$ belong to the three square roots $\sqrt2$, $\sqrt{-2}$ and $\sqrt{-1}$, which stand for the three fields. The numbers $1,3,5,7$ are the exponents of the roots of $X^4+1$. If one knows how this polynomial falls apart over the three fields, one meets [an old acquaintance][^old].

[^pairings]: ![pairings]
  The corners $1,3,5,7$ of an octagon, paired in three ways. In the middle picture the two corners of a pair are opposite, and their sum is $0$.

[^old]: $X^4+1=(X^2-\sqrt2X+1)(X^2+\sqrt2X+1)=(X^2-\sqrt{-2}X-1)(X^2+\sqrt{-2}X-1)=(X^2-i)(X^2+i)$. Each factor has one pair as its roots.

So from the octagon and the polygons with $p$ corners one gets each square root of an integer. For $0$ there is nothing to show. Every other integer is $\pm$ a product of prime numbers, perhaps of none. Take a number $n$ that is divisible by $8$ and by each odd prime number in the product. If $d$ divides $n$, then $e^{2\pi i/d}$ is a power of $e^{2\pi i/n}$. So the field of the polygon with $n$ corners contains $\sqrt2$, $i$ and one of $\sqrt p$ and $\sqrt{-p}$ for each odd $p$ in the product, and with $i$ both. The product of the roots, if necessary with the factor $i$, is the root that we want. Sometimes a smaller polygon is enough. For example $\sqrt{15}$ lies in the field of the polygon with $60$ corners, since $\sqrt5$, $\sqrt{-3}$ and $i$ do.

::drills hidden

:::recall guess
This was your guess about $1,2,4$ and about other square roots. What does the word "squares" explain?
:::

:::write whole-proof proof | Only one field of degree 2, with nothing in front of you
Let $p$ be an odd prime number and $\zeta=e^{2\pi i/p}$. Prove that $\mathbb{Q}(\zeta)$ contains exactly one field of degree $2$ over $\mathbb{Q}$, and that this field contains the number $g=\sum_t\left(\frac tp\right)\zeta^t$. You may use: $\mathbb{Q}(\zeta)$ is Galois with the automorphisms $\zeta\mapsto\zeta^k$ for the units $k$ modulo $p$, these units form a cyclic group, $\zeta,\dots,\zeta^{p-1}$ are linearly independent, and the symbol is multiplicative.
+++ hint
Translate "degree $2$" into the group. Then find out how the automorphisms move $g$.
+++
By the correspondence of Galois the fields of degree $2$ over $\mathbb{Q}$ in $\mathbb{Q}(\zeta)$ belong to the subgroups of index $2$ of the group $G$ of the units modulo $p$. This group is cyclic of the even order $p-1$, so it has exactly one subgroup of order $\frac{p-1}2$. So there is exactly one such field.

Let $\sigma_k$ be the automorphism with $\zeta\mapsto\zeta^k$. Then
$$\sigma_k(g)=\sum_t\left(\frac tp\right)\zeta^{kt}=\left(\frac kp\right)\sum_t\left(\frac{kt}p\right)\zeta^{kt}=\left(\frac kp\right)g,$$
because $\left(\frac tp\right)=\left(\frac kp\right)\left(\frac{kt}p\right)$ and $kt$ runs through all units with $t$. Not every unit is a square, so $g$ has the images $g$ and $-g$. As the powers of $\zeta$ are linearly independent, $g\ne0$. So these are two different images, and $g$ has the degree $2$. So $g$ generates the only field of degree $2$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The symmetries of the field of a regular polygon multiply the numbers of the corners.
- A sum of corners has a small degree if many multiplications keep the set.
- For an odd prime number $p$ of corners there is exactly one field of degree $2$ over $\mathbb{Q}$, that of $\sqrt p$ or $\sqrt{-p}$. One finds it with the squares modulo $p$.
- For eight corners there are three such fields, because there are four units and each has the square $1$.
- Counting subgroups of index $2$ tells how many square roots of rational numbers there are, if one leaves out the rational ones and counts up to rational factors. Which ones they are, one has to calculate.
:::

## Problems

::problem x.fld.between.corners

:::write cubic-period proof | A cube instead of a square
Let $\zeta=e^{2\pi i/7}$.

(a) How many fields of degree $3$ over $\mathbb{Q}$ does $\mathbb{Q}(\zeta)$ contain? Find a generator that is a real number.

(b) Calculate its minimal polynomial.

(c) For which prime numbers $p$ does the field of the polygon with $p$ corners contain a field of degree $3$?
+++ hint
For (a): the group of the heptagon has the order $6$. So how many elements has a subgroup of index $3$? For (c), use the order $p-1$.
+++
(a) The group is cyclic of order $6$, so it has exactly one subgroup of index $3$, namely $\{1,6\}$. So there is one field of degree $3$. The number $u=\zeta+\zeta^6=2\cos\frac{2\pi}7$ is fixed by $\{1,6\}$, and it has the three images $\zeta+\zeta^6$, $\zeta^2+\zeta^5$ and $\zeta^3+\zeta^4$, which are different. So it generates the field.

(b) Call the images $u_1,u_2,u_3$. Their sum is $-1$. The sum of the products of pairs has $3\cdot4=12$ terms $\zeta^k$ with $k\ne0$, since no exponent of one pair is the opposite of one in another pair. The sum is fixed by all automorphisms, so each of the six powers occurs equally often, twice. So it is $-2$. The product: $u_1u_2=\zeta^3+\zeta^6+\zeta+\zeta^4=u_3+u_1$. So $u_1u_2u_3=u_3^2+u_1u_3$. We have $u_3^2=\zeta^6+\zeta+2=u_1+2$ and $u_1u_3=\zeta^4+\zeta^5+\zeta^2+\zeta^3=u_3+u_2$. So the product is $2+u_1+u_2+u_3=1$. The polynomial is $X^3+X^2-2X-1$. It has the degree $3$ and the root $u$ of degree $3$, so it is the minimal polynomial.

(c) A cyclic group of order $p-1$ has a subgroup of index $3$ exactly if $3$ divides $p-1$. So exactly for the $p$ with the remainder $1$ modulo $3$: $7,13,19,31,\dots$
:::

:::write reciprocity-start proof | What the sign knows
Let $p$ and $q$ be different odd prime numbers, $\zeta=e^{2\pi i/p}$, and $p^*=\left(\frac{-1}p\right)p$, so that $g^2=p^*$.

(a) Show that the automorphism $\zeta\mapsto\zeta^q$ fixes $g$ exactly if $q$ is a square modulo $p$.

(b) Let $R$ be the ring of all sums $\sum n_k\zeta^k$ with whole numbers $n_k$. Show that $g^q-\left(\frac qp\right)g$ is $q$ times an element of $R$.

(c) Conclude that $(p^*)^{(q-1)/2}\equiv\left(\frac qp\right)$ modulo $q$. You may use that a rational number in $R$ is a whole number.
+++ hint
For (b), modulo $q$ one may take the $q$th power term by term.
+++ hint
For (c), multiply by $g$.
+++
(a) The automorphism sends $g$ to $\left(\frac qp\right)g$, and $g\ne0$.

(b) In a commutative ring $(a+b)^q-a^q-b^q$ is $q$ times an element, since the binomial coefficients in between are divisible by $q$. So $g^q$ and $\sum_t\left(\frac tp\right)^q\zeta^{qt}$ differ by $q$ times an element of $R$. As $q$ is odd, $\left(\frac tp\right)^q=\left(\frac tp\right)$, and the sum is $\left(\frac qp\right)g$.

(c) Multiply the difference by $g$: $g^{q+1}-\left(\frac qp\right)g^2=p^*\left((p^*)^{(q-1)/2}-\left(\frac qp\right)\right)$ is $q$ times an element $r$ of $R$. The left side is a whole number, so $r$ is rational, and so a whole number. So $q$ divides $p^*\left((p^*)^{(q-1)/2}-\left(\frac qp\right)\right)$. As $q$ does not divide $p$, it divides the bracket.
:::
