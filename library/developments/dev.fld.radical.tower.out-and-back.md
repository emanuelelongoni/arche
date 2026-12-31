---
id: dev.fld.radical.tower.out-and-back
title: When do root signs, one inside the other, reach the roots of an equation?
status: draft
commission: the reading "when-does-a-tower-reach" of the inquiry "radicals" in docs/proposals/levels/designs/radicals.yaml
mathematics: dev.fld.radical.tower.out-and-back/mathematics.yaml
assumes: []
raised: 2026-12-30
mathematics-changed: yes
---

The three roots of $x^3-3x+1$ are $2\cos40°$, $2\cos80°$ and $2\cos160°$. They are real, and so is the field $L$ that they generate over $\mathbb Q$. It has degree $3$: the polynomial has no rational root, since $1$ and $-1$ are none, so it is irreducible. And if $x$ is one of the three numbers, $x^2-2$ is another one, so one root generates them all.

[The formula for the cubic](/read/dev.fld.radical.cubic.six-and-two) gives each of them as

$$\sqrt[3]\omega+\frac1{\sqrt[3]\omega},\qquad\omega=\frac{-1+\sqrt{-3}}2 .$$

One goes from $\mathbb Q$ to $\sqrt{-3}$ and from there to $\sqrt[3]\omega$. Neither of the two numbers lies in $L$. *The formula leaves the field of the roots, wanders through a larger one, and comes back only at the end.*

The *group of the equation* consists of the symmetries of $L$, that is, of the automorphisms of $L$ that fix every rational number. It cannot see what happens outside of $L$.

:::write guess line
Let somebody write a formula with a hundred root signs inside each other, through fields that have nothing to do with $L$. Could such a detour reach roots that no formula inside $L$ reaches? What would you guess, and why?
:::

## Towers

Let $K$ be a field of characteristic $0$. A *tower* over $K$ is a chain of fields

$$\begin{aligned}&K=K_0\subseteq K_1\subseteq\cdots\subseteq K_m,\\ &K_i=K_{i-1}(a_i),\end{aligned}$$

in which for each $i$ some power $a_i^{n_i}$ with $n_i\ge1$ lies in $K_{i-1}$. So one adjoins one root sign after the other, and under a root sign everything may stand that one has already reached. We say that an equation over $K$ is *solvable by radicals* if some tower contains all its roots.

:::pause
Write the number $\sqrt{1+\sqrt2}$ as the end of a tower over $\mathbb Q$. Which equation of degree four has it as a root? What are the other roots?
+++
$\mathbb Q\subset\mathbb Q(\sqrt2)\subset\mathbb Q(\sqrt{1+\sqrt2})$. For $x=\sqrt{1+\sqrt2}$ we have $(x^2-1)^2=2$, so $x^4-2x^2-1=0$. The roots are $\pm\sqrt{1+\sqrt2}$ and $\pm\sqrt{1-\sqrt2}$.
:::

We know [what one root sign does](/read/dev.fld.radical.step.more-symmetries): if the roots of $1$ are in the base, it gives a commutative group. So a tower should give a chain of groups. Let us try to read it.

## Two things are missing

Take the tower $\mathbb Q\subset\mathbb Q(\sqrt[3]2)$. Its last field has only one symmetry, the identity. One learns nothing.

Take the other tower $\mathbb Q\subset\mathbb Q(\sqrt2)\subset\mathbb Q(\sqrt{1+\sqrt2})$. Its last field is real, and two of the four roots are not. So again the field lacks symmetries. The symmetry of $\mathbb Q(\sqrt2)$ that sends $\sqrt2$ to $-\sqrt2$ cannot be continued.

:::pause
What does one have to add in each case, so that the last field has as many symmetries as its degree?
+++
In the first case the roots of $1$, here $\omega$. In the second case the *image* of the last root sign: with $\sqrt{1+\sqrt2}$ also $\sqrt{1-\sqrt2}$. Then all roots are there.
:::

This can be done for every tower. Let $n\ge1$ be a common multiple of all $n_i$ (and $n=1$ if there is no step), and let $E$ be the field that all roots of $x^n-1$ and of the minimal polynomials of all $a_i$ over $K$ generate. It is Galois over $K$, and it contains the tower and a root of unity $\zeta$ of order $n$. Is $E$ itself a tower of root signs? One does not see it at once. So let $\sigma$ run through all symmetries of $E$ over $K$, and build again from the ground, with root signs only:

1. Adjoin $\zeta$.
2. Adjoin all images $\sigma(a_1)$, one after the other.
3. Adjoin all images $\sigma(a_2)$. And so on, up to all $\sigma(a_m)$. Call the last field $N$.

:::write repaired proof | It is a tower again
Show that each of these steps adjoins a number of which a power lies in the field before. Show that $N=E$.
+++ hint
What is $\sigma(a_i)^{n_i}$? In which field does it lie? And what are the roots of the minimal polynomial of $a_i$?
+++
$\zeta^n=1\in K$. For $\sigma(a_i)$ we have $\sigma(a_i)^{n_i}=\sigma(a_i^{n_i})$, and $a_i^{n_i}$ lies in $K_{i-1}=K(a_1,\ldots,a_{i-1})$. So $\sigma(a_i^{n_i})$ lies in $K(\sigma(a_1),\ldots,\sigma(a_{i-1}))$, and all these generators have been adjoined before.

The roots of the minimal polynomial of $a_i$ over $K$ are exactly the images $\sigma(a_i)$, [since the symmetries carry one root of an irreducible polynomial to every other one](/read/dev.fld.symmetry.relations.which-permutations). And the roots of $x^n-1$ are the powers of $\zeta$. So $N$ contains everything that generates $E$.
:::

So $N$ is Galois over $K$, and it contains the old tower. *Every tower lies in one that has all symmetries that it should have.*

## One root is as hard as all

The repair gives something more, for free.

:::pause
Let $f$ be irreducible over $K$, and let the old tower contain *one* root $\alpha$ of $f$. Why does $N$ contain them all?
+++
[The symmetries of $E$ carry $\alpha$ to every other root of $f$](/read/dev.fld.symmetry.relations.which-permutations). They map $N$ to itself, and $\alpha$ lies in $N$. So all roots lie in $N$.
:::

:::atom fld.radical.one-root-is-enough | A formula for one root is a formula for all
Let $K$ have characteristic $0$, and let $f$ be irreducible over $K$. If some tower over $K$ contains a root of $f$, then $f$ is solvable by radicals.
:::

If $f$ is not irreducible, this is wrong. One factor may be easy and the other one not, as in $(x-1)(x^5-5x+1)$. That $x^5-5x+1$ [has no formula](/read/dev.fld.radical.fifth.three-neighbours) is still to be shown.

## Reading the group

Now read the repaired tower from below. To each field belongs the group of the symmetries of $N$ that fix it. As the fields grow, the groups shrink:

$$\operatorname{Aut}(N/K)\supseteq\operatorname{Aut}(N/K(\zeta))\supseteq\cdots\supseteq1 .$$

:::pause
Consider one step after the first, from a field $F$ to $F(a)$. What do you know about the two groups $\operatorname{Aut}(N/F)$ and $\operatorname{Aut}(N/F(a))$?
+++
$F$ contains $\zeta$ and so all roots of $1$ that this root sign needs. So $F(a)$ is Galois over $F$, and its group is cyclic, because each symmetry multiplies $a$ by a root of $1$. [If a field between is itself Galois over the base](/read/dev.fld.between.middle-symmetries.twins), then the symmetries that fix it form a normal subgroup, and the quotient is its own group. So $\operatorname{Aut}(N/F(a))$ is normal in $\operatorname{Aut}(N/F)$, and the quotient is cyclic.
:::

The first step is of another kind, since the roots of $1$ are only just coming. A symmetry sends $\zeta$ to some power $\zeta^k$. If two symmetries give the powers $k$ and $l$, then both together give $\zeta^{kl}$, in either order. So here too the quotient is commutative.

So the group of $N$ over $K$ has [a chain with commutative quotients](/read/dev.grp.solvable.rounds.four-books). Such a group is called *solvable*, and now one sees where the word comes from. Now suppose that the old tower contains *all* roots of $f$. Then the field $L$ of the roots lies in $N$. It is Galois over $K$, so its group is a quotient of the group of $N$. [Quotients of solvable groups are solvable.](/atom/grp.solvable.closure-properties)

*So a detour may be necessary, but it does not get round the group.* For $x^3-3x+1$ no tower inside $L$ reaches the roots: $L$ has degree three, so it would have to be made by one root sign of a real number, and [real root signs never reach these roots](/read/dev.fld.radical.real.no-shortcut). One has to leave the real numbers. The formula does this with $\sqrt{-3}$, which gives $\omega$. But whatever a tower does outside of $L$, the group of $L$ notices: it must be solvable.

::live fld-radical/ladders

In the last case [the $60$ even permutations stay for ever][^stay].

[^stay]: *Why.* Let $\delta$ be the product of the ten differences of the roots of $f=x^5-5x+1$. For a root $r$ the product of the four numbers $r-s$, with the other roots $s$, is $f'(r)$. Multiply over all five $r$. Each difference occurs twice, with opposite signs, and as there are ten pairs, this gives $\delta^2$. From $r^5=5r-1$ one gets $f'(r)=5r^4-5=5\,(4-\frac1r)$. The product of the roots is $-1$, and the product of the five numbers $4r-1$ is $-4^5f(\frac14)$. So $\delta^2=5^5\cdot4^5f(\frac14)=5^5(1-4^4)=-51\cdot125^2$, and $\delta=\pm125\sqrt{-51}$. An odd permutation changes the sign of $\delta$, and an even one does not. So over $F=\mathbb Q(\sqrt{-51})$ exactly the even permutations are left. Now take any tower over $F$, and let $N$ be its repaired tower. The group of $L\cap N$ over $F$ is a quotient of the group of $N$, so it is solvable. It is also a quotient of the group of the $60$ even permutations. This one [has only itself and the trivial group as quotients](/atom/grp.permutations.an-simple), and it is not solvable. So $L\cap N=F$, and over $N$ all $60$ are still there.

::drills repair

## From the group to a formula

Now let the group $G$ of $f$ be solvable. We look for a tower.

Let $n$ be the number of elements of $G$. Again begin with a root of unity $\zeta$ of order $n$. Over the new base $K(\zeta)$ the group of $f$ is perhaps smaller. Each symmetry of $L(\zeta)$ that fixes $K(\zeta)$ permutes the roots, and it is known from this. So the new group is [a subgroup of $G$](/read/dev.fld.symmetry.larger-base.what-is-left), and it is still solvable. So it has a chain from the whole group to $1$ in which each group is normal in the one before, with commutative quotients. Between two groups of the chain one can put others, until [each quotient has a prime number of elements][^prime].

[^prime]: Let $A\ne1$ be a finite commutative group, and let $B$ be a largest subgroup among those different from $A$. Then $A/B$ has more than one element and no subgroups except itself and the trivial one. So each of its elements except the neutral one generates it, and the number of its elements is a prime. The group between that belongs to it is normal, since everything commutes in the quotient. Go on until nothing fits in any more.

:::pause
Go over to the fields. What is each step, and why is it made by one root sign? Remember: if the base contains a root of $1$ of order $p$, then [each Galois step with a cyclic group of order $p$ adjoins one $p$th root](/read/dev.fld.radical.step.more-symmetries).
+++
To each subgroup belongs a field between $K(\zeta)$ and $L(\zeta)$. Each step is Galois, and its group has a prime number $p$ of elements, so it is cyclic. $p$ divides $n$, so $\zeta^{n/p}$ is a root of unity of order $p$ in the base. So the step is made by one $p$th root.
:::

:::atom fld.galois.radicals | Galois's theorem on radicals
Let $K$ be a field of characteristic $0$, let $f$ be a nonconstant polynomial over $K$, and let $L$ be the field that its roots generate. Then $f$ is solvable by radicals if and only if the group of $L$ over $K$ is solvable.
:::

That the characteristic is $0$ has been used for the root of unity of order $n$. In a field with $p\cdot1=0$ there is none if $p$ divides $n$.

The two directions fit like [two ladders][^ladders]. One climbs up the fields and down the groups.

[^ladders]: ![ladders]
  $x^4-2x^2-1$ over $\mathbb Q$. On the left what is adjoined, on the right the numbers of the symmetries that are left. At the bottom there are $8$, as many as a square has. Each step up is one square root, and each doubles the degree. The number $1+\sqrt2$ is no square in $\mathbb Q(\sqrt2)$, since $(1+\sqrt2)(1-\sqrt2)=-1$ is no square in $\mathbb Q$. And $\sqrt{1-\sqrt2}$ is not real, while the field before it is.

:::pause
The group of $x^5-2$ over $\mathbb Q$ has $20$ elements. The field of the roots is $\mathbb Q(\zeta,\sqrt[5]2)$ with a fifth root of unity $\zeta$. Draw the two ladders, with the degrees of the fields and the numbers of the symmetries.
+++
Let $\zeta\ne1$. Fields: $\mathbb Q$, $\mathbb Q(\zeta)$, $\mathbb Q(\zeta,\sqrt[5]2)$, with the degrees $1$, $4$, $20$. ($\sqrt[5]2$ has degree $5$ over $\mathbb Q$, for $x^5-2$ is irreducible by Eisenstein's criterion for the prime $2$. And [$\zeta$ has degree $4$](/atom/fld.galois.cyclotomic). Both numbers divide the degree of the field, and it is at most $20$.) Groups: $20$, $5$, $1$ elements. The first quotient has four elements, $\zeta\mapsto\zeta^k$ with $k=1,2,3,4$. The second has five, $\sqrt[5]2\mapsto\zeta^j\sqrt[5]2$.
:::

::drills chain

## Which root signs does one need?

If the roots of $1$ are at hand, a layer with $p$ elements means a $p$th root. So one can read from the chain which root signs occur. But look at the roots of $1$.

:::pause no
"The group of an irreducible cubic has a number of elements that is divisible by three. So each tower that contains a root must contain a cube root somewhere, a step whose exponent is divisible by three." The number $2\cos\frac{360°}7$ has degree $3$ over $\mathbb Q$. Is the sentence right for it?
+++
No. $2\cos\frac{360°}7=\zeta+\zeta^{-1}$ with $\zeta^7=1$ and $\zeta\ne1$. One step with the exponent $7$ is enough, and there is no cube root.
:::

The number $2\cos\frac{360°}7$ is $\zeta+\zeta^{-1}$ with $\zeta^7=1$. So the one sign $\sqrt[7]1$ reaches it. The step from $\mathbb Q$ to $\mathbb Q(\zeta)$ has degree $6$, as [for each prime $p$ it has the degree $p-1$](/atom/fld.galois.cyclotomic), and [the three is hidden in it][^seven]. A strange sign: it hides an equation of degree six behind two characters. Is it honest to allow it?

[^seven]: Let $t=\zeta+\zeta^{-1}$. Then $\zeta$ is a root of $x^2-tx+1$, and it is not real, while $\mathbb Q(t)$ is. So $\mathbb Q(\zeta)$ has degree $2$ over $\mathbb Q(t)$, and $t$ has degree $3$ over $\mathbb Q$. Its equation comes from $1+\zeta+\cdots+\zeta^6=0$: divide by $\zeta^3$. This gives $t^3+t^2-2t-1=0$.

:::write honest-roots proof | Roots of $1$ from smaller root signs
Let $p$ be a prime. Show that the $p$th roots of $1$ can be reached from $\mathbb Q$ by a tower in which all exponents are primes smaller than $p$. (For $p=2$ nothing has to be done.)
+++ hint
Use induction. Suppose that for all primes $q<p$ the $q$th roots of $1$ have been reached. What is the group of the next step?
+++ hint
The group of $K(\zeta)$ over $K$ consists of maps $\zeta\mapsto\zeta^k$ with $k$ in the group of the remainders $1,\ldots,p-1$ with multiplication, which is commutative.
+++
Let the claim hold for all primes $q<p$. Put the towers for them one after the other. This gives a tower with exponents smaller than $p$ that ends in a field $K$ which contains all $q$th roots of $1$ for all primes $q<p$. Let $\zeta\ne1$ be a $p$th root of $1$. Then $K(\zeta)$ contains all of them, and it is Galois over $K$. A symmetry is given by $\zeta\mapsto\zeta^k$ with $1\le k\le p-1$. So the group is a subgroup of the multiplicative group modulo $p$. It is commutative, and the number of its elements divides $p-1$. It has a chain in which each quotient has a prime number $q$ of elements, and $q\le p-1$. So each step of the fields is Galois with a cyclic group of order $q$, and $K$ contains a root of unity of order $q$. So each step is made by one $q$th root.
:::

So nothing is hidden for good. The same holds for a number $n=ab$ with $a,b>1$: if $\zeta$ has the order $n$, then $\zeta^a$ is a root of $1$ of order $b$, and $\zeta$ is an $a$th root of it, which one can take in steps with prime exponents. So for every $n$ the $n$th roots of $1$ can be reached with prime exponents smaller than $n$.

For $p=17$ all exponents that one needs over $\mathbb Q$ are $2$, since [the group has $16$ elements](/atom/fld.galois.cyclotomic) and $-1$ is rational. Can one draw the regular polygon with $17$ corners? [Ruler and compass take square roots](/read/dev.fld.draw.criterion.what-a-stroke-solves), but the fields have to be real. So look at the numbers in $\mathbb Q(\zeta)$ that the complex conjugation fixes. They form a real field that contains $2\cos\frac{360°}{17}$. The group is commutative, so this field is Galois over $\mathbb Q$, and its group has $16:2=8$ elements. A chain for it gives three steps of degree $2$ through real fields. So the polygon can be drawn. [How to find these square roots](/read/dev.geo.constructions.seventeen.which-corners-belong-together) one after the other is a story of its own.

:::recall guess
Yes, a detour can reach more: with root signs inside $L$, or in any real field, one does not get to $2\cos40°$. But it never reaches *all* roots of an equation whose group is not solvable. A tower that contains the roots can be repaired so that the group of the roots is a quotient of its group.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- First repair, then read. A tower may lack roots of $1$ or images of its root signs. What is missing can be adjoined, layer by layer.
- In the repaired tower each root sign is a commutative layer of the group. If the tower contains all roots, their group is a quotient, so it is solvable.
- Conversely one cuts a finite solvable group into layers of prime order. With the roots of $1$ in the base each layer is made by one root sign.
- For an irreducible equation a formula for one root is a formula for all.
- A root of $1$ is itself an equation in disguise. The $n$th roots of $1$ can be reached with prime exponents smaller than $n$.
:::

## Problems

::problem x.fld.radical.two-and-three

:::write both-solvable proof | Sums and products of numbers that one can reach
Let $K$ have characteristic $0$. Say that a number in some fixed algebraically closed field above $K$ *can be reached* if it lies in a tower over $K$.

(a) Show that the numbers that can be reached form a field $R$, and that with $a^n\in R$, $n\ge1$, also $a\in R$.

(b) Let $f$ be a polynomial of degree at least $1$ with coefficients in $R$ that is solvable by radicals over $R$. Show that all its roots lie in $R$.

(c) Let $g$ be irreducible over $K$, and let no root of $g$ lie in $R$. Show that no factor of $g$ over $R$ has a degree from $1$ to $4$. Give such a $g$ over $\mathbb Q$ that is not irreducible over $R$.
+++ hint
In (a) put one tower on top of another.
+++ hint
In (c), which equations of degree at most four are solvable by radicals? For the example make a polynomial of degree ten from two of degree five that contain $\sqrt2$ and $-\sqrt2$.
+++
(a) Let $a$ be in the tower with the root signs $a_1,\ldots,a_m$ and $b$ in the one with $b_1,\ldots,b_l$. Adjoin first $a_1,\ldots,a_m$, then $b_1,\ldots,b_l$. For $b_j$ a power lies in $K(b_1,\ldots,b_{j-1})$, and so in the field that one has reached. So this is a tower, and it contains $a+b$, $a-b$, $ab$ and $\frac ab$ if $b\ne0$. If $a^n\in R$, take a tower that contains $a^n$ and adjoin $a$.

(b) A tower over $R$ that contains the roots of $f$ has finitely many steps. By (a) each $a_i$ lies in $R$, one after the other. So the roots lie in $R$.

(c) Let $h$ be a factor of $g$ over $R$ with a degree from $1$ to $4$. Its group over $R$ is isomorphic to a subgroup of $S_4$, and so it is solvable. By the theorem $h$ is solvable by radicals over $R$. By (b) its roots lie in $R$. But they are roots of $g$, a contradiction. (If the degree of $g$ is at most $4$, then already $g$ itself has its roots in $R$, so this case does not occur.)

For the example let $g=(x^5-4x)^2-2=x^{10}-8x^6+16x^2-2$. It is irreducible over $\mathbb Q$ by Eisenstein's criterion for the prime $2$. Over $\mathbb Q(\sqrt2)$ it is the product of $x^5-4x-\sqrt2$ and $x^5-4x+\sqrt2$. Each root $\alpha$ has degree $10$ over $\mathbb Q$, and $\sqrt2=\pm(\alpha^5-4\alpha)$ lies in $\mathbb Q(\alpha)$. So $\alpha$ has degree $5$ over $\mathbb Q(\sqrt2)$, and both factors are irreducible there. The polynomial $x^5-4x$ has the value $3$ at $-1$ and $-3$ at $1$. So it takes each of the values $\sqrt2$ and $-\sqrt2$ at least three times. Its slope is $0$ at only two real numbers, so it takes them exactly three times. So each factor has three real roots and two that are not real. The complex conjugation fixes $\mathbb Q(\sqrt2)$ and exchanges just these two. So over $\mathbb Q(\sqrt2)$ the group of each factor consists of [all $120$ permutations](/atom/grp.permutations.prime-degree-with-a-transposition), and this group [is not solvable](/read/dev.fld.radical.fifth.three-neighbours). If a root lay in $R$, it would lie in a tower over $\mathbb Q(\sqrt2)$, and its factor would be solvable by radicals, since one root is as hard as all. So no root lies in $R$.
:::

:::write abelian-group proof | Commutative groups need only one layer above the roots of $1$
Let $f$ be a polynomial over $\mathbb Q$ whose group $G$ is commutative with $n$ elements, let $L$ be the field of its roots, and let $\zeta$ be a root of unity of order $n$. Show that $L(\zeta)$ arises from $\mathbb Q(\zeta)$ by adjoining $n$th roots of elements of $\mathbb Q(\zeta)$. So here no root sign has to stand under another one, apart from $\zeta$.
+++ hint
The symmetries of $L(\zeta)$ over $\mathbb Q(\zeta)$ are commuting operators $\sigma$ with $\sigma^n=1$. Can one find common eigenvectors?
+++
Let $K=\mathbb Q(\zeta)$ and $M=L(\zeta)$. The group $H$ of $M$ over $K$ is isomorphic to a subgroup of $G$. So it is commutative, and $\sigma^n=1$ for all $\sigma\in H$. Each $\sigma\in H$ is a linear operator of the vector space $M$ over $K$ that satisfies $x^n-1=0$, and this polynomial has $n$ different roots in $K$. So $M$ is the sum of the eigenspaces of $\sigma$. Another operator $\tau\in H$ commutes with $\sigma$, so it maps each eigenspace of $\sigma$ to itself, and it splits it again into eigenspaces. After finitely many steps $M$ has a basis $e_1,\ldots,e_r$ over $K$ of vectors that all elements of $H$ multiply by $n$th roots of $1$.

So each $\sigma\in H$ fixes $e_i^n$, and $e_i^n\in K$. The $e_i$ generate $M$ over $K$.
:::
