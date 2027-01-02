---
id: fld.equation.prime-shows-element
status: draft
reading:
  - id: dev.fld.equation.prime-shows-element.two-discs
    says: Why remainders know something about complex roots, with the whole proof.
  - id: dev.fld.inverse-galois.resolvent.three-colours
    says: Bounds from above for equations of degree four.
  - id: dev.fld.power.orbit-polynomial.counted-by-orbits
    says: Why the $p$th power moves the roots of an irreducible factor in one cycle.
says: |-
  Let $f$ be a polynomial with whole coefficients, leading coefficient $1$ and different complex roots, and let $G$ be its group over $\mathbb{Q}$. Let $p$ be a prime for which $f$ has no multiple root modulo $p$, and let $f$ modulo $p$ be a product of irreducible polynomials of the degrees $n_1,\dots,n_r$.

  Then $G$ contains an element that moves the complex roots of $f$ in cycles of the lengths $n_1,\dots,n_r$.

  More exactly: let $\varphi$ be a ring homomorphism from the ring $R$ that the roots generate to an algebraically closed field of characteristic $p$. There is exactly one $\sigma\in G$ with
  $$\varphi(\sigma(a))=\varphi(a)^p\qquad\text{for all }a\in R .$$
needs: 'The group of $f$ consists of the automorphisms of the field of all roots, seen as permutations of the roots. The *ring that the roots generate* consists of all polynomials in the roots with whole coefficients. The theorem is due to Dedekind, and the element $\sigma$ is called a Frobenius element for $p$.'
techniques:
  - name: Take a power until one cycle is left
    says: 'If the lengths are $2,3,5$, the $15$th power is an exchange of two roots. Exchanges and cycles of length three are what one wants most.'
  - name: Two primes for irreducibility
    says: 'A factor over $\mathbb{Q}$ has a degree that one gets by adding some of the $n_i$, for every prime. If two primes leave no common degree between $1$ and $n-1$, $f$ is irreducible.'
  - name: A letter for each root
    atom: fld.equation.places-modulo-p
    says: 'To find *one* symmetry that serves all roots, compare two maps on $\prod_\sigma\bigl(T-\sum_iu_i\sigma(\alpha_i)\bigr)$.'
neighbours:
  weaker:
    items:
      - atom: fld.equation.everywhere-reducible
        name: Reducible modulo every prime
        says: 'If $G$ contains no cycle of length $n$, then $f$ is reducible modulo every prime, even if it is irreducible over $\mathbb{Q}$.'
  stronger:
    items:
      - name: Chebotarev's theorem
        says: 'Every element of $G$ occurs for infinitely many primes, and the share of the primes that show a given class of conjugate elements is the share of this class in $G$. (Only reported here.)'
  confused:
    items:
      - name: A certain element of the group
        says: 'The prime gives $\sigma$ only up to conjugation in $G$. For two primes one does not know how the two cycles lie to each other.'
      - name: Many primes, so the whole group
        says: 'Primes bound the group from below. That all patterns seen so far are even does not show that all symmetries are even.'
  next:
    items:
      - atom: fld.inverse-galois.discriminant
        name: The discriminant
        says: 'A bound from above, and the list of the primes that must be left out: those that divide it.'
      - atom: fld.equation.eg-between-two-bounds
        name: Between two bounds
        says: 'For $x^5+20x+16$ a square discriminant and two primes give exactly the $60$ even permutations.'
---

## Two primes are enough

Let $f=x^4+x+1$. Modulo $2$ it has no root, and it is not $(x^2+x+1)^2=x^4+x^2+1$. So it is irreducible, and the group contains a cycle of length $4$.

Modulo $3$ the values at $0,1,2$ are $1,0,1$. So $f=(x-1)(x^3+x^2+x+2)$, and the cubic factor has no root. So the group contains a cycle of length $3$, which fixes one root.

The number of its elements is divisible by $4$ and by $3$. So it has $12$ or $24$ elements. A cycle of length $4$ is an odd permutation, and the only group of $12$ permutations of four things consists of the even ones. So all $24$ permutations are symmetries.

## The same thing in several places

| $f$ | $p$ | Degrees modulo $p$ | What follows |
| --- | --- | --- | --- |
| $x^2+1$ | $4k+3$ | $2$ | the conjugation |
| $x^2+1$ | $4k+1$ | $1,1$ | the identity |
| $x^5-x-1$ | $2$ | $2,3$ | its third power is an exchange |
| $x^4+1$ | $p\ne2$ | $1,1,1,1$ or $2,2$ | no cycle of length $4$ in the group |
| $x^n-1$ | $p\nmid n$ | the orbits of $k\mapsto pk$ modulo $n$ | the symmetry $\zeta\mapsto\zeta^p$ |

:::pause
In the last row $\zeta$ is an $n$th root of $1$. Why does the prime $p$ show exactly the symmetry that takes $p$th powers of the roots?
+++
$\varphi(\sigma(\zeta))=\varphi(\zeta)^p=\varphi(\zeta^p)$. As $\varphi$ is one to one on the roots, $\sigma(\zeta)=\zeta^p$. So for each $p$ that does not divide $n$ there is a symmetry that sends every $n$th root of $1$ to its $p$th power.
:::

::drills patterns

## What one can do with it

One finds a group between two bounds: from below with primes, from above with an expression that the group keeps. And one can show that a polynomial is irreducible although it factors modulo every prime that one has tried.

:::claim cyclotomic | All primitive roots of one belong together
Let $n\ge1$. For every whole $m$ without a common factor with $n$ there is a symmetry of $x^n-1$ over $\mathbb{Q}$ that sends each $n$th root of $1$ to its $m$th power. So all primitive $n$th roots of $1$ are roots of one irreducible polynomial over $\mathbb{Q}$.
+++
We may take $m\ge1$, since only the remainder modulo $n$ matters. Then $m$ is a product of primes $p$ that do not divide $n$. Modulo such a prime $x^n-1$ has no multiple root, because $0$ is the only root of its derivative $nx^{n-1}$. By the pause above there is a symmetry $\sigma_p$ with $\sigma_p(\zeta)=\zeta^p$ for all $n$th roots $\zeta$ of $1$. The product of these symmetries sends $\zeta$ to $\zeta^m$. If $\zeta$ is primitive, all primitive roots have the form $\zeta^m$. So symmetries carry them into each other, and so they have the same minimal polynomial.
:::

:::pause no
"$x^4-10x^2+1$ factors modulo $2$, $3$, $5$, $7$, $11$ and $13$. So it factors over $\mathbb{Q}$." What can one say instead?
+++
Nothing follows for $\mathbb{Q}$. The polynomial is irreducible: its roots are $\pm\sqrt2\pm\sqrt3$, and each generates a field of degree $4$. The group consists of four elements, none of which is a cycle of length four. So it factors modulo *every* prime.
:::

::drills use

## How the proof goes

*There is a map.* A rational number in $R$ is whole. So $\frac1p\notin R$, and $R/pR$ is a finite ring other than $0$. A quotient of it is a finite field of characteristic $p$.

*The map keeps the roots apart*, since $f$ has no multiple root modulo $p$.

*Two maps differ by one symmetry.* One compares them on a polynomial that contains a letter for each root.

*The $p$th power of a map is a map.* For $(x+y)^p=x^p+y^p$ in characteristic $p$. So it differs from the first one by a symmetry $\sigma$.

*The cycles.* $\varphi$ turns $\sigma$ into $x\mapsto x^p$ on the roots modulo $p$. The orbits of this map are the sets of roots of the irreducible factors.

::proofs prime-to-symmetry

## Why these conditions?

| What if … | What happens |
| --- | --- |
| $f$ has a multiple root modulo $p$ | Two complex roots have the same image, and the degrees need not be cycle lengths. The polynomial $x^4-2x^2+9$ has the root $\sqrt2+i$. Modulo $3$ it is $x^2(x^2+1)$, with the degrees $1,1,2$. But its group consists of the identity and the three double exchanges. |
| the leading coefficient is not $1$ | One may multiply the roots by it. For primes that do not divide it the theorem still holds. |
| $f$ is reducible over $\mathbb{Q}$ | This is allowed. The group is then not transitive. |
| one wants *each* element of the group to be shown by a prime | This theorem does not promise it. Chebotarev's theorem does: each element is shown by infinitely many primes, up to conjugation. |

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write even-patterns proof | The discriminant modulo a prime
Let $f$ of degree $n$ and $p\ne2$ be as in the theorem, and let $D$ be the discriminant of $f$. Let $r$ be the number of the irreducible factors of $f$ modulo $p$.

(a) Show that the element $\sigma$ of the theorem is an even permutation exactly if $n-r$ is even.

(b) Show that $D$ is a square modulo $p$ exactly if $n-r$ is even.

(c) Without factoring: is the number of irreducible factors of $x^3-x-1$ modulo $29$ even or odd? Its discriminant is $-23$.
+++ hint
For (b), apply $\varphi$ to $\delta=\prod_{i<j}(\alpha_i-\alpha_j)$.
+++
(a) A cycle of length $k$ is a product of $k-1$ exchanges. So the sign of $\sigma$ is $(-1)^{(n_1-1)+\dots+(n_r-1)}=(-1)^{n-r}$.

(b) $\delta\in R$ and $\delta^2=D$. Let $d=\varphi(\delta)$. Then $d^2$ is $D$ modulo $p$, and $d\ne0$, because $\varphi$ keeps the roots apart. We have $d^p=\varphi(\sigma(\delta))=\varphi(\pm\delta)=\pm d$, where the sign is that of $\sigma$. As $p\ne2$, $d\ne-d$. So $\sigma$ is even exactly if $d^p=d$, that is, if $d$ lies in the field with $p$ elements. The square roots of $D$ modulo $p$ are $d$ and $-d$. So this holds exactly if $D$ is a square modulo $p$.

(c) $-23$ leaves the remainder $6$ modulo $29$, and $8^2=64=6+2\cdot29$. So $D$ is a square, and $3-r$ is even. So $r$ is odd: there are one or three factors.
:::

:::write transitive-power proof | Irreducible, but only seen from outside
Let $f$ have degree $n$ and be as in the theorem. For each of the primes $p$ and $q$ let $f$ have no multiple root.

(a) Modulo $p$ let $f$ have an irreducible factor of degree $n-1$, and modulo $q$ no root. Show that $f$ is irreducible over $\mathbb{Q}$.

(b) Let moreover $n\ge4$, and let there be a third prime modulo which $f$ has no multiple root and irreducible factors of the degrees $2,1,\dots,1$. Show that the group of $f$ consists of all permutations.

(c) Let $f$ be irreducible over $\mathbb{Q}$, and let there be a prime modulo which $f$ has no multiple root and irreducible factors of different degrees. Show that the group of $f$ is not cyclic.
+++ hint
For (b), conjugate the exchange. For (c), what does a power of a symmetry do that fixes one root?
+++
(a) A factorisation $f=gh$ over $\mathbb{Q}$ can be made with whole coefficients and leading coefficients $1$. Modulo $p$ the irreducible factor of degree $n-1$ divides $g$ or $h$. So one of them has the degree at least $n-1$, and the other one at most $1$. If it has the degree $1$, then $f$ has a rational root. It is whole, and so $f$ has a root modulo $q$. This is excluded.

(b) By (a) the group $G$ carries each root to every other one. It contains a cycle $c$ of length $n-1$ that fixes a root $x$, and an exchange. Conjugating the exchange with an element of $G$, we get an exchange of $x$ with some root. Conjugating with the powers of $c$ gives the exchanges of $x$ with all other roots. These generate all permutations.

(c) Let $G$ be cyclic, so commutative, and let $\sigma\in G$ be the element for this prime and $d$ its shortest cycle length. Then $\tau=\sigma^d$ fixes a root $\alpha$. For another root $\rho(\alpha)$ with $\rho\in G$ we have $\tau(\rho(\alpha))=\rho(\tau(\alpha))=\rho(\alpha)$. As $f$ is irreducible, every root has this form. So $\tau$ is the identity, and all cycles of $\sigma$ have the length $d$. This contradicts the different degrees.
:::

::problem x.fld.equation.patterns
