---
id: fld.galois.radicals
status: draft
reading:
  - id: dev.fld.radical.tower.out-and-back
    says: How one finds both directions, and why a tower must first be repaired.
  - id: dev.fld.radical.fifth.three-neighbours
    says: An equation of degree five that fails, and two neighbours that do not.
  - id: dev.fld.radical.prime.three-is-forbidden
    says: What the theorem says for a prime degree, and what one can see from the real roots.
says: |-
  Let $K$ be a field of characteristic $0$ and $f$ a nonconstant polynomial over $K$. All roots of $f$ can be reached from $K$ by adjoining root signs, one after the other, exactly if the group of $f$ is solvable. Here a root sign adjoins a number of which some power lies in the field that has been reached. (Galois)
needs: '[The group of a polynomial and the correspondence between subgroups and fields](/atom/fld.galois.correspondence). A group is *solvable* if there is a chain of subgroups from the whole group to the identity, each normal in the one before, with commutative quotients.'
techniques:
  - name: Repair the tower
    says: 'A chain of root signs may have too few symmetries. Adjoin first a root of $1$ of a suitable order, and with each root sign all its images. Then every step can be read in the group.'
  - name: Look only at what is left
    says: 'Carry the equation up the tower and ask at each step for its group over the new base. A step with a commutative group can only pass from a group to a normal subgroup with a commutative quotient.'
  - name: Cut into prime layers
    says: 'To build a formula, choose a chain whose quotients have prime order. With the roots of $1$ in the base each layer is one root sign.'
    atom: fld.galois.kummer
neighbours:
  stronger:
    items:
      - atom: fld.radical.one-root-is-enough
        name: One root is as hard as all
        says: 'If $f$ is irreducible, already a single root in a tower makes the group solvable.'
      - atom: fld.inverse-galois.prime-degree
        name: Prime degree
        says: 'For an irreducible equation of prime degree the group is solvable exactly if any two roots generate all the others.'
  elsewhere:
    items:
      - atom: fld.reach.galois-criterion
        name: Ruler and compass
        how: only alike
        says: 'If only square roots are allowed, the group must have a power of $2$ as its number of elements, and this is enough.'
      - atom: fld.radical.real-by-real
        name: Real root signs only
        how: only alike
        says: 'If all roots are real and all fields must be real, nothing is left but square roots.'
  confused:
    items:
      - atom: fld.radical.false-degree-five
        name: Is degree five to blame?
        says: 'The theorem speaks of the group and not of the degree. $x^5-2$ has a formula.'
      - atom: fld.parameter.abel-ruffini
        name: The equation with letters as coefficients
        says: 'There one asks for one formula for all equations of a degree. Here each equation is asked alone.'
---

## Six equations

Which of these equations can be solved with root signs? One need not search for a formula. It is enough to know the group.

| equation over $\mathbb Q$ | number of symmetries | sizes in a chain | root signs |
| --- | --- | --- | --- |
| $x^4-10x^2+1$ | $4$ | $4, 2, 1$ | two square roots |
| $x^3-2$ | $6$ | $6, 3, 1$ | a square root, a cube root |
| $x^4-2$ | $8$ | $8, 4, 2, 1$ | three square roots |
| $x^4+8x+12$ | $12$ | $12, 4, 2, 1$ | a cube root, two square roots |
| $x^5-2$ | $20$ | $20, 5, 1$ | a fifth root of $1$, a fifth root |
| $x^5-x-1$ | $120$ | $120, 60$, and no further | none that suffice |

In the fourth line a cube root of $1$ must be in the base first, and it costs one more square root, $\sqrt{-3}$.

:::pause
The first equation has the roots $\pm\sqrt2\pm\sqrt3$. Read the chain $4,2,1$ as a chain of fields. Is there another chain?
+++
$\mathbb Q\subset\mathbb Q(\sqrt2)\subset\mathbb Q(\sqrt2,\sqrt3)$. The group has three subgroups with two elements. They belong to $\sqrt2$, $\sqrt3$ and $\sqrt6$. Each of them can be the first step.
:::

::live fld-radical/ladders

::drills read

## The move it allows

A question about all possible formulas becomes a question about one finite group.

- *To prove* that there is a formula, show that the group is solvable. One need not write the formula down. So every equation of degree at most four has one, since all permutations of four things form a solvable group. Every equation with a commutative group has one, and also [every one whose group has fewer than $60$ elements](/read/dev.grp.solvable.orders.harmless-numbers).
- *To prove* that there is none, find the cycles of three of five things in the group, or show in another way that the group is not solvable. Then no formula exists, however long.
- *To find* a formula, cut the group into layers, and make a number for each layer that the layer multiplies by a root of $1$.

What it does not give: a short formula, one with real numbers only, or one that holds for a whole family of equations.

::drills use

## Two ways to prove the hard direction

Let a tower over $K$ contain the roots of $f$, and let $L$ be the field of the roots.

**Repair, then read.** Take a large Galois extension of $K$ that contains the tower and a root of $1$ whose order is a multiple of all exponents. Adjoin this root of $1$ to $K$, then all images of the first root sign, then all images of the second, and so on. The result $N$ is again a tower, and all symmetries map it to itself. So $N$ is Galois over $K$. Each step has a commutative group: the first, because the symmetries send $\zeta$ to powers of $\zeta$, and the others, because a symmetry that fixes the field before can only multiply the new root sign by a root of $1$, and this lies in the base. So the group of $N$ is solvable. The group of $L$ is a quotient of it.

**Carry the equation up.** Do not repair anything. First adjoin to $K$ a root of $1$ whose order is a multiple of all exponents, and then the root signs $a_1,a_2,\ldots$ as they come. Let $G_i$ be the group of $f$ over the field $F_i$ that one has reached. From $F_i$ to $F_{i+1}$ the step is Galois with a commutative group. So $G_{i+1}$ is a normal subgroup of $G_i$ with a commutative quotient.

:::pause
Why is $G_{i+1}$ normal in $G_i$ with a commutative quotient? Which field between $F_i$ and $LF_i$ belongs to it?
+++
$M=LF_i\cap F_{i+1}$. [The group of $f$ over the larger base $F_{i+1}$ is that of $LF_i$ over $M$.](/atom/fld.symmetry.larger-base) And $M$ lies between $F_i$ and $F_{i+1}$, where all symmetries commute. So $M$ is Galois over $F_i$ with a commutative group, and this is the quotient $G_i/G_{i+1}$.
:::

At the end all roots lie in the field, and the last group is $1$. So $G_0\supseteq G_1\supseteq\cdots\supseteq1$ is a chain with commutative quotients, and $G_0$ itself lies in the group of $f$ over $K$, with a commutative quotient, by the same reason.

*What is the difference?* The first proof makes one large field, and the group of $f$ is a quotient. It shows in addition that one root is as hard as all. The second one never leaves the roots of $f$: the group only shrinks. It shows at each moment what a formula has achieved so far.

## Characteristic $p$

In characteristic $0$ there is a root of $1$ of every order. In characteristic $p$ there is none of order $p$, and the theorem becomes false.

:::write artin-schreier proof | A commutative group and no formula
Let $p$ be a prime, $k$ an algebraically closed field of characteristic $p$, and $K=k(t)$. Let $f=x^p-x-t$.

(a) Show that $f$ has no root in $K$.

(b) Let $F$ be any field that contains $K$, and let $f$ have no root in $F$. Show that $f$ is irreducible over $F$, and that one root generates all.

(c) Show that no tower of root signs over $K$ contains a root of $f$, though its group is cyclic of order $p$.
+++ hint
If $\alpha$ is a root, so are $\alpha+1,\alpha+2,\ldots$
+++ hint
In (c) take the first step $F\subset F(a)$ after which $f$ has a root. Its exponent may be supposed to be a prime $q$. Look at $q=p$ and $q\ne p$ separately.
+++
(a) Let $r=\frac gh\in K$ with coprime polynomials $g,h$ and $r^p-r=t$. Then $g^p-gh^{p-1}=th^p$, so $h$ divides $g^p$, and $h$ is constant. So $r$ is a polynomial. If its degree is $d\ge1$, then $r^p-r$ has the degree $pd>1$. If $r$ is constant, so is $r^p-r$. Neither is $t$.

(b) If $\alpha$ is a root, then $(\alpha+j)^p-(\alpha+j)=\alpha^p-\alpha+j^p-j=t$ for $j=0,1,\ldots,p-1$, as $j^p=j$ in characteristic $p$. So these are the $p$ roots, and one of them generates all. A factor of $f$ over $F$ of degree $m$ with $1\le m<p$ and leading coefficient $1$ has as the sum of its roots $m\alpha+j$ for some $j$. This would be in $F$, and as $m\ne0$ in $F$, also $\alpha$, a contradiction.

(c) By (a) and (b) the field of the roots of $f$ has degree $p$ over $K$. So its group has $p$ elements and is cyclic. Suppose that a tower contains a root. We may divide its steps so that all exponents are primes. Let $F\subset F(a)$ with $a^q\in F$ be the first step after which $f$ has a root $\alpha$. By (b) $F(\alpha)$ has degree $p$ over $F$ and is contained in $F(a)$.

If $q\ne p$, then $k$ and so $F$ contains $q$ different $q$th roots of $1$. So $F(a)$ has over $F$ the degree $1$ or $q$, and $p$ divides neither.

If $q=p$, the degree of $F(a)$ over $F$ is at most $p$. So $F(a)=F(\alpha)$. The element $\alpha$ is a root of a polynomial with $p$ different roots, so there are $p$ symmetries of $F(\alpha)$ over $F$. But a symmetry sends $a$ to a root of $x^p-a^p=(x-a)^p$, so to $a$. So there is only one, a contradiction.
:::

If one also allows a sign for the roots of $x^p-x=c$, [each cyclic layer of order $p$ has its sign too](/atom/fld.galois.artin-schreier). With it the theorem becomes true again for equations with different roots. We do not prove this here.

::drills conditions

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

::problem x.fld.radical.no-root

:::write inside-each-other proof | One equation inside another
Let $K$ have characteristic $0$, and let $f$ and $g$ be nonconstant polynomials over $K$.

(a) Let $f$ be solvable by radicals, and let $g$ have a degree of at most $4$. Show that $f(g(x))$ is solvable by radicals.

(b) Show conversely: if $f(g(x))$ is solvable by radicals, so is $f$, whatever $g$ is.

(c) Is $x^{10}-5x^2+1$ solvable by radicals over $\mathbb Q$? And $x^{10}-2x^5-1$?
+++ hint
The roots of $f(g(x))$ are the solutions of $g(x)=\beta$, where $\beta$ runs through the roots of $f$.
+++
(a) Take a tower that contains all roots $\beta_1,\ldots,\beta_n$ of $f$, and let $F$ be its last field. The polynomial $g(x)-\beta_1$ has a degree from $1$ to $4$ over $F$. Its group is isomorphic to a group of permutations of at most four things, so it is solvable. By the theorem there is a tower over $F$ that contains its roots. Go on over the new field with $g(x)-\beta_2$, and so on. At the end one has all roots of $f(g(x))$.

(b) Let a tower contain all roots of $f(g(x))$. For each root $\beta$ of $f$ choose a solution $\alpha$ of $g(\alpha)=\beta$. It is a root of $f(g(x))$, and $\beta=g(\alpha)$ lies in the same field.

(c) The first is $f(x^2)$ with $f=x^5-5x+1$, and $f$ is not solvable by radicals. So by (b) it is not. The second is $f(x^5)$ with $f=x^2-2x-1$. Here $g=x^5$ has the degree five, but $x^5=\beta$ is one root sign: $x=\sqrt[5]{1\pm\sqrt2}$ with all fifth roots of $1$. So it is solvable.
:::
