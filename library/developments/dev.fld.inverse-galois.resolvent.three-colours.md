---
id: dev.fld.inverse-galois.resolvent.three-colours
title: What does a cubic know about an equation of degree four?
status: draft
commission: the reading "what-cubic-knows-quartic" of the inquiry "group-of-equation" in docs/proposals/levels
mathematics: dev.fld.inverse-galois.resolvent.three-colours/mathematics.yaml
raised: 2026-12-29
mathematics-changed: yes
assumes:
  - {atom: fld.equation.resolvent, capability: apply}
  - {atom: fld.galois.cubic, capability: apply}
  - {atom: fld.galois.correspondence, capability: apply}
---

Two equations that differ in one sign:

$$x^4+8x+12=0\qquad\text{and}\qquad x^4+8x-12=0 .$$

Over $\mathbb{Q}$ the first one has $12$ symmetries, and the second one $24$. To see this nobody has to find a root. Neither polynomial factors over $\mathbb{Q}$, as we shall check. If one knows this, it is enough to look at two cubics:

$$y^3-48y-64\qquad\text{and}\qquad y^3+48y-64 .$$

:::write guess line
What could a cubic know about four roots, and what could it *not* know? Is there a second equation of degree four that has the same cubic?
:::

## Three pairings, three colours

Four roots can be divided into two pairs in three ways. For each way we multiply in the pairs and add:

$$\begin{aligned}\beta_1&=\alpha_1\alpha_2+\alpha_3\alpha_4,\\\beta_2&=\alpha_1\alpha_3+\alpha_2\alpha_4,\\\beta_3&=\alpha_1\alpha_4+\alpha_2\alpha_3 .\end{aligned}$$

These three numbers are [the roots of a cubic][^before] whose coefficients one finds from the quartic. It is called the *cubic resolvent*. For $f=x^4+ax^3+bx^2+cx+d$ it is

$$r=y^3-by^2+(ac-4d)\,y-(a^2d-4bd+c^2) .$$

[^before]: [What does an expression in the roots tell about the group?](/read/dev.fld.equation.resolvent.three-out-of-four) There the three numbers are found for the first of our equations.

If the four roots are different, the three numbers are different too, since $\beta_1-\beta_2=(\alpha_1-\alpha_4)(\alpha_2-\alpha_3)$, and so on.

Now forget the numbers for a moment, and give [the three pairings][^colours] three colours. A permutation of the four points carries pairings to pairings. So it permutes the three colours.

[^colours]: ![colours]
  Four points as the corners of a square. The two diagonals are one pairing. The other two consist of opposite sides.

:::pause
What does the exchange of the points $1$ and $2$ do to the three pairings? And what does the double exchange $1\leftrightarrow2$, $3\leftrightarrow4$ do?
+++
The first one keeps the pairing $\{12|34\}$ and exchanges the other two. The second one keeps *all three*: $\{13|24\}$ becomes $\{24|13\}$, which is the same.
:::

So we have a homomorphism from the $24$ permutations of four points to the $6$ permutations of three colours. Every permutation of the colours occurs, since the exchanges of two points give all exchanges of two colours. So [each occurs equally often][^kernel], namely four times. Exactly four permutations keep all colours: the identity and the three double exchanges. We call this group $V$.

[^kernel]: The permutations with the same effect on the colours form a coset of those that keep all colours.

::live fld-ask/colours

Up to the numbering of the roots, the picture shows all possible groups of an irreducible equation of degree four with four different roots. Why there are no others is the question of the next part.

## The group in the picture

Let $f$ be irreducible over a field $K$, with four different roots, and let $G$ be its group. Let $M=K(\beta_1,\beta_2,\beta_3)$ be the field of the roots of the cubic. A symmetry fixes $M$ exactly if it keeps all three colours, because the $\beta_i$ are different. So $M$ belongs to the subgroup $G\cap V$. And the degree $m=[M:K]$ is the number of the boxes in the picture that $G$ reaches.

So $|G|=m\cdot|G\cap V|$. The number $m$ can be found from the cubic. What about $G\cap V$? Here we use that $f$ is irreducible. So $G$ carries each root to every other one, and the number of its elements is divisible by $4$.

:::pause
Let $m=1$. Which group is $G$?
+++
$G$ lies in $V$, and its number of elements is divisible by $4$. So $G=V$.
:::

Let $m=3$ or $m=6$. Then $G$ contains an element $g$ that moves the three colours in a cycle.

:::pause
Let $h\in G\cap V$ not be the identity. What is $ghg^{-1}$? Conclude that $G\cap V$ is all of $V$.
+++
$h$ is a double exchange, and it belongs to one of the pairings: it exchanges the two points in each pair. Then $ghg^{-1}$ belongs to the pairing to which $g$ carries this one. So with $h$ all three double exchanges lie in $G$, and $G\cap V=V$. It remains to see that $G\cap V$ is not trivial. For $m=3$ or $6$ and a trivial $G\cap V$ the group $G$ would have $3$ or $6$ elements, which are not divisible by $4$.
:::

So for $m=6$ the group has $24$ elements, and for $m=3$ it has $12$. In the second case it consists of the boxes of the three cyclic permutations of the colours, and these are [the even permutations][^even].

[^even]: Every exchange of two points gives an exchange of two colours. So a permutation of the points is even exactly if its effect on the colours is even.

:::pause
Now treat the two equations of the opening over $\mathbb{Q}$. First show that the polynomials are irreducible. The discriminants of the two cubics are $4\cdot48^3-27\cdot64^2=331776=576^2$ and $-4\cdot48^3-27\cdot64^2=-552960$.
+++
The first cubic modulo $5$ is $y^3+2y+1$ with the values $1,4,3,4,3$ at $0,\dots,4$, so it is irreducible. For the second one put $y=4z$: $64(z^3+3z-1)$ has no rational root, since $\pm1$ are none. So it is irreducible too.

Now the quartics. A rational root would be a whole number. But for a whole $x$ the numbers $x^4+8x\pm12$ leave the remainder $4$ or $5$ on division by $8$, so they are not $0$. If a quartic were a product of two quadratic polynomials over $\mathbb{Q}$ with leading coefficient $1$, the sum of their constant terms would be one of the $\beta_i$. So the cubic would have a rational root, and it has none.

The discriminant of the first cubic is a square. So its group has three elements, $m=3$, and $G$ consists of the $12$ even permutations. For the second one the discriminant is negative, so it is no square in $\mathbb{Q}$, $m=6$, and $G$ consists of all $24$ permutations.
:::

::drills resolve

## The case that the cubic cannot decide

What remains is $m=2$. Then exactly one of the three numbers $\beta_i$ lies in $K$. So $G$ keeps one pairing. Draw the four roots as the corners of a square, so that this pairing consists of the two diagonals. The permutations that keep it are the eight symmetries of the square. So $G$ is a group of symmetries of the square, and the number of its elements is divisible by $4$.

If it has $8$ elements, it is the whole group of the square. If it has $4$, then each root is moved to each other root by exactly one symmetry. There are only two such groups: $V$, but then $m$ would be $1$, and the four quarter turns.

:::pause
Why are there only these two? Let a group of four symmetries of the square move each corner to every other one. Can it contain a reflection in a diagonal?
+++
No. With four elements and four images of a corner, only the identity fixes a corner. A reflection in a diagonal fixes two corners. So the group consists of four of the six other symmetries: the identity, the three turns and the two reflections that fix no corner. If it contains a quarter turn, it consists of the turns. If not, it consists of the identity, the half turn and these two reflections, and this is $V$.
:::

Eight or four? This one does not see from the number of roots that the cubic has in $K$.

:::pause no
"The number of rational roots of the cubic tells the group of an irreducible quartic over $\mathbb{Q}$, at least if there is a rational root." Compare $x^4-2$ and $x^4-5x^2+5$. Their cubics are $y(y^2+8)$ and $(y+5)(y^2-20)$. Is the sentence right?
+++
Both cubics have exactly one rational root, so $m=2$ in both cases. For $x^4-2$ the group has $8$ elements: the field contains the real number $\sqrt[4]2$ of degree $4$ and also $i$. For $x^4-5x^2+5$ it has $4$. The roots satisfy $x^2=\frac{5\pm\sqrt5}2$, so with $u=\sqrt{\frac{5+\sqrt5}2}$ and $v=\sqrt{\frac{5-\sqrt5}2}$ one has $uv=\sqrt{\frac{25-5}4}=\sqrt5=2u^2-5$. So $v=\frac{2u^2-5}u$, and one root generates all. As the polynomial is irreducible, by Eisenstein's criterion for the prime $5$, this root has the degree $4$.
:::

These two cubics are different. But even if one knows the whole cubic, one does not always know the group. The polynomials $(x+1)^4+5$ and $x^4+6x^3+6x^2-4x-4$ have [the same cubic][^samecubic] $(y-2)(y^2-4y-16)$. The first one has $8$ symmetries over $\mathbb{Q}$, and the second one $4$.

[^samecubic]: The formula gives $y^3-6y^2-8y+32$ for both. So $M=\mathbb{Q}(\sqrt5)$. For the first polynomial put $t=x+1$. By Eisenstein's criterion $t^4+5$ is irreducible over $\mathbb{Q}$. It has no real root, so none in $M$. Suppose that it is $(t^2+at+b)(t^2-at+c)$ over $M$. Then $a(c-b)=0$. For $a=0$ we would have $c=-b$ and $-b^2=5$, and this is impossible for real numbers. For $c=b$ we would have $b=\pm\sqrt5$ and $a^2=2b=\pm2\sqrt5$. One of the two embeddings of $M$ into the real numbers makes the right side negative. So $t^4+5$ stays irreducible over $M$, and the group has $8$ elements, as the theorem below says. The second polynomial is $(x^2+3x+1)^2-5(x+1)^2$, so it has the factors $x^2+(3\pm\sqrt5)x+1\pm\sqrt5$ over $M$. Their discriminants are $10\pm2\sqrt5$. The product of these two numbers is $80$, which is no square in $\mathbb{Q}$, so neither is a square in $M$. So each root has the degree $2$ over $M$. And $\sqrt5=\pm\frac{x^2+3x+1}{x+1}$ lies in the field of each root $x$. So each root has the degree $4$ over $\mathbb{Q}$, the polynomial is irreducible, and it factors over $M$.

One more factorisation decides. The group $G\cap V$ is the group of $f$ over the larger field $M$. In the case of eight elements it is all of $V$, and it still carries every root to every other. So $f$ stays irreducible over $M$. In the case of the quarter turns $G\cap V$ has only two elements, and $f$ falls into two factors over $M$.

:::atom fld.inverse-galois.resolvent | The group of a quartic
Let $f=x^4+ax^3+bx^2+cx+d$ be irreducible over a field $K$, with four different roots. Let $r=y^3-by^2+(ac-4d)y-(a^2d-4bd+c^2)$, let $M$ be the field of all roots of $r$, and $m=[M:K]$. The group of $f$ consists of
- all $24$ permutations for $m=6$,
- the $12$ even permutations for $m=3$,
- the identity and the three double exchanges for $m=1$,
- for $m=2$: the eight symmetries of a square if $f$ is irreducible over $M$, and otherwise the four powers of a cycle of length four.
:::

| $f$ over $\mathbb{Q}$ | $r$ | $m$ | Elements of the group |
| --- | --- | --- | --- |
| $x^4+8x-12$ | $y^3+48y-64$ | $6$ | $24$ |
| $x^4+8x+12$ | $y^3-48y-64$ | $3$ | $12$ |
| $x^4+1$ | $y(y-2)(y+2)$ | $1$ | $4$, all of $V$ |
| $x^4-2$ | $y(y^2+8)$ | $2$ | $8$ |
| $x^4-5x^2+5$ | $(y+5)(y^2-20)$ | $2$ | $4$, the quarter turns |

::drills decide

## What this group is good for

The size of the group is the degree of the field of all roots. But the picture says more. For example, a real root of an irreducible quartic over $\mathbb{Q}$ can be [drawn with ruler and compass][^draw] exactly if the cubic has a rational root. For then $G$ has $4$ or $8$ elements, and one can go down in steps of index two. If the cubic has no rational root, the $3$ in the number of elements forbids it.

[^draw]: [Is a power of two enough?](/read/dev.fld.reach.quartic-test.two-ladders)

And why does it end with the degree four? One can put questions for five roots too. But [a subgroup of the permutations of five things][^index] that does not contain all even ones has at least the index $5$. So if some even permutation changes an expression in five letters, at least five different expressions arise from it. The polynomial with one factor for each of them has at least the degree $5$, even if some of the values are equal. So it is as large as the equation, or larger. For the degree five one needs [a cheaper way][^next].

[^index]: The subgroup that fixes one letter has index $5$. There is also one of index $6$. This is a known theorem, and only quoted here.

[^next]: [What does an equation modulo $2$ know about its complex roots?](/read/dev.fld.equation.prime-shows-element.two-discs)

## An equation of your own

Now the group of [your equation][^own] can be found. There are only five possibilities if it is irreducible.

[^own]: The equation $x^4+px^2+qx+r$ that you chose on another page about the group of an equation, if you did it in this browser. You can also choose one here.

:::pause
Find the group of your equation. Then hunt: change the coefficients until you have found an equation with $12$ symmetries, one with $8$ and one with $4$.
+++
Begin with the cubic $y^3-py^2-4ry+(4pr-q^2)$ and look for rational roots. For the hunt it helps to take $q=0$. Then $p$ is a rational root of the cubic, so an irreducible polynomial of this kind has $8$ or $4$ symmetries. For $12$ the cubic must have no rational root and $D$ must be a square, and this is hard to meet by chance. Among the $13572$ irreducible polynomials $x^4+px^2+qx+r$ with $p$, $q$ and $r$ from $-12$ to $12$, a computer finds $12724$ with $24$ symmetries, $28$ with $12$, $748$ with $8$ and $72$ with $4$. In $12$ of these $72$ the symmetries are the quarter turns.
:::

::live fld-ask/own show=group

:::recall guess
This was your guess about what the cubic knows. Where was it too hopeful, and where too careful?
:::

:::write whole-proof proof | Twelve or twenty-four, with nothing in front of you
Let $f$ be an irreducible quartic over a field $K$ with four different roots, and let its cubic resolvent $r$ be irreducible over $K$. Prove that the group $G$ of $f$ contains all even permutations of the roots.
+++ hint
What does "irreducible" say about the action of $G$ on the four roots, and on the three pairings?
+++ hint
First show that $G$ contains a double exchange.
+++
The roots $\beta_1,\beta_2,\beta_3$ of $r$ belong to the three pairings, and they are different, since $\beta_1-\beta_2=(\alpha_1-\alpha_4)(\alpha_2-\alpha_3)\ne0$ and likewise for the others. So $G$ permutes the $\beta_i$ as it permutes the pairings. As $r$ is irreducible, $G$ carries each pairing to every other one. So its image in the permutations of the three pairings has at least $3$ elements. It has $3$ or $6$, and it contains the two cycles.

Let $V$ be the group of the permutations that keep each pairing. It consists of the identity and the three double exchanges. Then $|G|=m\,|G\cap V|$ with $m\in\{3,6\}$. As $f$ is irreducible, $G$ carries each root to every other one, so $4$ divides $|G|$. So $G\cap V$ contains a double exchange $h$. It exchanges the points in the pairs of one pairing. Let $g\in G$ move the three pairings in a cycle. Then $ghg^{-1}$ and $g^2hg^{-2}$ are the other two double exchanges. So $V\subseteq G$.

So $G$ contains every permutation whose effect on the pairings is one of those of $G$, and in particular of the identity and the two cycles. These are $4\cdot3=12$ permutations. An exchange of two points exchanges two pairings. So an even permutation of the points has an even effect on the pairings, that is, the identity or a cycle. There are $12$ even permutations. So the $12$ permutations are exactly these, and $G$ contains them.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Four points have three pairings. So the permutations of four points act on three colours, and four of them keep all colours.
- If the four roots are different, the cubic resolvent shows what the group of the quartic does to the colours.
- Let the quartic be irreducible over $\mathbb{Q}$. If the cubic has no rational root, there are $12$ or $24$ symmetries, and the discriminant decides. If it has three, the group consists of the identity and the three double exchanges.
- If it has exactly one, there are $8$ or $4$ symmetries. The cubic does not always decide this, but one more factorisation does.
:::

## Problems

::problem x.fld.equation.biquadratic

:::write same-discriminant proof | The same discriminant
Let $f$ be a polynomial of degree four with leading coefficient $1$, and let $r$ be its cubic resolvent.

(a) Show that $f$ and $r$ have the same discriminant.

(b) Find the discriminant of $x^4+qx+s$.

(c) Let $s$ be a positive rational number. For which $q\in\mathbb{Q}$ has $x^4+qx+s$ a multiple root in $\mathbb{C}$?
+++ hint
Write each difference of two $\beta_i$ as a product.
+++
(a) $\beta_1-\beta_2=(\alpha_1-\alpha_4)(\alpha_2-\alpha_3)$, $\beta_1-\beta_3=(\alpha_1-\alpha_3)(\alpha_2-\alpha_4)$ and $\beta_2-\beta_3=(\alpha_1-\alpha_2)(\alpha_3-\alpha_4)$. In the product of the three each of the six differences of roots occurs once. So the squares of the two products of differences agree.

(b) $r=y^3-4sy-q^2$. Its discriminant is $-4(-4s)^3-27q^4=256s^3-27q^4$.

(c) If $q^4=\frac{256s^3}{27}$. For a positive $s$ and a rational $q$ this means that $\frac{256s^3}{27}=\bigl(\frac43\bigr)^4\cdot3s^3$ is a fourth power of a fraction, so $3s^3$ is one. This holds for $s=3t^4$ with a rational $t\ne0$: then $3s^3=(3t^3)^4$ and $q=\pm4t^3$. There are no others: if $3s^3=w^4$, then $s^4=s\cdot\frac{w^4}3$, so $s=3\bigl(\frac sw\bigr)^4$. An example is $x^4+4x+3=(x+1)^2(x^2-2x+3)$.
:::

:::write palindrome proof | Equations that read the same from both ends
Let $f=x^4+ax^3+bx^2+ax+1$ be irreducible over $\mathbb{Q}$.

(a) Show that $2$ is a root of the cubic resolvent. How can one see this without the formula?

(b) Show that the group of $f$ is $V$ if and only if $(b+2)^2-4a^2$ is a square in $\mathbb{Q}$.

(c) Find the groups of $x^4+1$ and of $x^4+x^3+x^2+x+1$.
+++ hint
If $\alpha$ is a root, which other number is one?
+++
(a) With $\alpha$ also $\frac1\alpha$ is a root, and $\frac1\alpha\ne\alpha$, since $\pm1$ are no roots of an irreducible quartic. So the four roots are $\alpha,\frac1\alpha,\gamma,\frac1\gamma$, and the pairing into inverse pairs has the value $1+1=2$.

(b) Here $c=a$ and $d=1$, so $r=y^3-by^2+(a^2-4)y-(2a^2-4b)$. Dividing by $y-2$ gives
$$r=(y-2)\bigl(y^2+(2-b)y+a^2-2b\bigr) .$$
The group is $V$ exactly if $m=1$, that is, if the quadratic factor has rational roots. Its discriminant is $(b-2)^2-4a^2+8b=(b+2)^2-4a^2$.

(c) Both polynomials are irreducible over $\mathbb{Q}$. For if one puts $x+1$ for $x$, one gets $x^4+4x^3+6x^2+4x+2$ and $x^4+5x^3+10x^2+10x+5$, and Eisenstein's criterion applies with the primes $2$ and $5$. So (b) may be used. For $x^4+1$ we get $4$, a square, so the group is $V$. For $x^4+x^3+x^2+x+1$ we get $9-4=5$, so $m=2$ and $M=\mathbb{Q}(\sqrt5)$. The roots are the powers $\zeta,\zeta^2,\zeta^3,\zeta^4$ of a fifth root of $1$. So one root generates all. It has the degree $4$, so the group has $4$ elements. As it is not $V$, it consists of the powers of a cycle of length four.
:::
