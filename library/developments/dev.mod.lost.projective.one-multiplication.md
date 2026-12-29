---
id: dev.mod.lost.projective.one-multiplication
title: From which modules can every map be lifted?
status: draft
commission: the reading "which-modules-lose-nothing" of the inquiry "exact" in docs/proposals/levels/designs/exact.yaml
mathematics: dev.mod.lost.projective.one-multiplication/mathematics.yaml
assumes: []
raised: 2026-12-28
mathematics-changed: yes
---

The map $\mathbb{Z}/4 \to \mathbb{Z}/2$ that takes remainders is surjective. Over $1$ lie the hours $1$ and $3$. In $\mathbb{Z}/2$ twice $1$ is $0$. Is there an hour over $1$ whose double is $0$ too? No: $2 \cdot 1$ and $2 \cdot 3$ are both $2$.

Now another setting. Let the ring $\mathbb{Z}/10$ act, so that all our groups are killed by $10$, and take the group $P = \{0, 5\}$ inside $\mathbb{Z}/10$. It has two elements as well, and twice $5$ is $0$.

Somebody has a [module][^module] $M$ over $\mathbb{Z}/10$ and a surjective linear map $\mu : M \to P$. They pick an element $y$ over $5$, and its double is not $0$.

[^module]: Here a module over $\mathbb{Z}/n$ is an abelian group in which $n$ kills every element, and linear maps are the homomorphisms. [More about modules over a quotient ring](/read/dev.mod.first.cyclic.one-element).

:::write guess short
Can you make from $y$ another element over $5$ whose double is $0$? You know nothing about $M$ except that $10$ kills it. One multiplication is enough.
:::

## What it means to lift

Let $\mu : M \to N$ be a surjective linear map, and $u : P \to N$ linear. A *lift* of $u$ is a linear map $\tilde u : P \to M$ with $\mu\tilde u = u$. It chooses, for each $p$ in $P$, an element over $u(p)$, and [in such a way that sums go to sums and multiples to multiples][^lift].

[^lift]: ![lift]
  Above $M$, below $N$. The lift goes from $P$ to $M$ and must end over the place to which $u$ leads.

Not every map can be lifted. For the identity of $\mathbb{Z}/2$ and $\mathbb{Z}/4 \to \mathbb{Z}/2$ it is impossible. In other words, a solution of $2x = 0$ below [does not always come from a solution above](/read/dev.mod.lost.solutions.four-on-the-circle).

If $P$ has [a basis][^basis], there is no difficulty. Choose for each basis element $e$ any element of $M$ over $u(e)$. As a linear map can be prescribed on a basis, this gives $\tilde u$, and $\mu\tilde u = u$ holds on the basis and so everywhere.

[^basis]: Then each element is a combination of the basis in exactly one way, and the basis [may be sent anywhere](/read/dev.mod.free.basis.exactly-one-way).

:::pause
Why does the same not work with generators? Try it with the generator $1$ of $\mathbb{Z}/2$.
+++
One may choose $1$ in $\mathbb{Z}/4$ over the generator. But the generator satisfies a relation, $2 \cdot 1 = 0$, and the chosen element does not satisfy it. A basis has no relations, so nothing can go wrong there.
:::

## Lifting without a basis

The module $P = \{0, 5\}$ over $\mathbb{Z}/10$ has no basis. A module with a basis of one element has ten elements, and one with more has at least a hundred. Still it does what we want.

The number $5$ has a remarkable property. In $\mathbb{Z}/10$ we have $5 \cdot 5 = 25 = 5$. So $5$ *acts on $P$ as $1$*. Therefore take $5y$ in place of $y$:

$$\begin{gathered} \mu(5y) = 5\mu(y) = 5 \cdot 5 = 5 , \\ 2 \cdot 5y = 10y = 0 . \end{gathered}$$

The element $5y$ still lies over $5$, and its double is $0$.

:::recall guess
One multiplies by $5$. It changes nothing below and repairs the relation above.
:::

Nothing of this kind exists for $\mathbb{Z}/4$. There $0$ and $1$ are the only $e$ with $ee = e$.

Where does the $5$ come from? [Sort the numbers modulo $10$][^ten] by their remainders modulo $2$ and modulo $5$. The ring falls apart into two pieces, $\{0, 5\}$ and $\{0, 2, 4, 6, 8\}$, and every element is in exactly one way a sum of one from each. So $P$ is a *summand* of $\mathbb{Z}/10$, and the ring itself has the basis $1$.

[^ten]: ![ten]
  Left the ten numbers, with one row for each remainder modulo $5$. The row of $0$ is $\{0, 5\}$, and the column of the even numbers is the other summand. Right the clock with four hours. $\{0, 2\}$ is the diameter from the top to the bottom, and it has no partner.

*This is the general reason.* To lift a map from $P$, extend it to a larger module with a basis, by $0$ on the other summand. Lift it there, where one may choose freely. Then restrict it to $P$.

::live mod-lost/summand

## Four ways to say it

:::atom mod.exact.projective | Projective modules
For a module $P$ over a ring with $1$ the following say the same.

(a) Every linear map from $P$ to a module $N$ can be lifted along every surjective linear map $M \to N$.

(b) For every short exact sequence $0 \to A \to B \to C \to 0$ of modules also the sequence of abelian groups
$$\begin{aligned} 0 &\to \operatorname{Hom}(P, A) \\ &\to \operatorname{Hom}(P, B) \\ &\to \operatorname{Hom}(P, C) \to 0 \end{aligned}$$
is exact.

(c) Every short exact sequence $0 \to A \to B \to P \to 0$ [splits][^split].

(d) There is a module $Q$ such that $P \oplus Q$ has a basis.

If this is so, $P$ is called *projective*.
:::

[^split]: There is a linear map $s : P \to B$ that is a way back: first $s$ and then $B \to P$ gives the identity. Then $B$ is the direct sum of $A$ and $P$. [When does the middle fall apart into the two ends?](/read/dev.mod.sequences.sections.two-small-clocks)

That (d) implies (a) we have just seen. Statements (a) and (b) say the same. For the sequence in (b) [is always exact except perhaps at its right end](/read/dev.mod.lost.solutions.four-on-the-circle), and there exactness says that every map to $C$ can be lifted to $B$. And every surjective linear map $B \to C$ stands in such a sequence, with its kernel as $A$.

:::pause
Show that (a) implies (c). Which map do you lift?
+++
The identity of $P$, along the surjective map $B \to P$. The lift is a linear map $P \to B$, and if one goes back down, one is where one began.
:::

:::pause
Show that (c) implies (d). You need a module with a basis that has a surjective map to $P$. You know nothing about $P$, not even generators.
+++
Take *all* elements of $P$ as generators. Let $F$ be the module that has a basis with one element $e_p$ for each $p$ in $P$, and let $F \to P$ send $e_p$ to $p$. This is surjective, and with its kernel $Q$ we have a short exact sequence $0 \to Q \to F \to P \to 0$. By (c) it splits. So $F$ is isomorphic to $Q \oplus P$.
:::

The module $F$ is wastefully large. But nobody has to calculate with it, and it needs no knowledge of $P$ at all.

::drills lift

:::note
*The words matter.* That a sequence splits is a statement about its maps. It is [not enough](/atom/mod.exact.false-split) that $B$ is isomorphic to $A \oplus C$ in some way.
:::

## It depends on the ring

Whether a group is projective cannot be seen from the group alone. The group with two elements is projective over $\mathbb{Z}/10$, and it is not projective over $\mathbb{Z}/4$, nor over $\mathbb{Z}$. For which rings $\mathbb{Z}/n$ and which clocks does it work?

Let $m$ divide $n$. The clock with $m$ hours is a module over $\mathbb{Z}/n$, and there is a surjective map $\mathbb{Z}/n \to \mathbb{Z}/m$ that takes remainders. With $l = \frac nm$ this is the end of the short exact sequence

$$0 \to \mathbb{Z}/l \xrightarrow{m} \mathbb{Z}/n \to \mathbb{Z}/m \to 0 .$$

If $\mathbb{Z}/m$ is projective, the sequence splits. If it splits, $\mathbb{Z}/m$ is a summand of $\mathbb{Z}/n$, which has the basis $1$, and so it is projective. So the question is when a clock with $lm$ hours comes apart into two small clocks. [We know the answer][^coprime].

[^coprime]: Exactly if $l$ and $m$ have no common factor larger than $1$. A way back has to send $1$ to an hour $e$ that is a multiple of $l$ and for which $m$ divides $e - 1$. [More about it](/read/dev.mod.sequences.sections.two-small-clocks).

:::atom mod.lost.residues-projective | Which clocks are projective over $\mathbb{Z}/n$?
Let $n \ge 1$.

(a) Let $m \ge 1$ divide $n$. The $\mathbb{Z}/n$-module $\mathbb{Z}/m$ is projective if and only if $m$ and $\frac nm$ have no common factor larger than $1$.

(b) Every $\mathbb{Z}/n$-module is projective if and only if no square of a prime number divides $n$.
:::

For (b), suppose first that $p^2$ divides $n$ for a prime $p$. Then $p$ and $\frac np$ have the common factor $p$, and $\mathbb{Z}/p$ is not projective.

:::pause
Prove the other direction for $n = 6$. Let $M$ be an abelian group that $6$ kills. Use $1 = 3 - 2$ to take it apart.
+++
Each $x$ in $M$ is $3x + (-2x)$. Here $2$ kills $3x$ and $3$ kills $-2x$. If $x' + x'' = 0$, where $2$ kills $x'$ and $3$ kills $x''$, then $3x' = -3x'' = 0$ and $2x' = 0$, so $x' = 0$ and $x'' = 0$. So $M$ is the direct sum of the part that $2$ kills and the part that $3$ kills.

The first part is a vector space over $\mathbb{Z}/2$, so it has a basis over this field, and it is a direct sum of copies of $\mathbb{Z}/2$. The second is a direct sum of copies of $\mathbb{Z}/3$. And $\mathbb{Z}/2 \oplus \mathbb{Z}/3 \cong \mathbb{Z}/6$ has a basis over $\mathbb{Z}/6$. So put a $\mathbb{Z}/3$ beside each $\mathbb{Z}/2$, and a $\mathbb{Z}/2$ beside each $\mathbb{Z}/3$. The sum is a direct sum of copies of $\mathbb{Z}/6$, so $M$ satisfies (d).
:::

With more prime factors [one does the same with more parts][^primes].

[^primes]: Let $n = p_1 \cdots p_s$ with different primes, and $q_i = \frac n{p_i}$. The $q_i$ have no common prime factor, so $1 = c_1q_1 + \dots + c_sq_s$ with integers $c_i$. Then $x = \sum c_iq_ix$, and $p_i$ kills the $i$-th summand. The parts are independent: let $\sum x_i = 0$, where $p_i$ kills $x_i$. Multiply by $c_jq_j$. This kills all $x_i$ with $i \ne j$, and it leaves $x_j$ as it is, since $c_jq_j$ is $1$ modulo $p_j$. So $x_j = 0$. For $n = 1$ there are no primes, and the only module is $0$. [The whole proof](/atom/mod.lost.residues-projective).

::drills clocks

## Projective and free

A module with a basis is projective. The converse is false, as $\{0, 5\}$ over $\mathbb{Z}/10$ shows. Here it is because the ring itself falls apart. Over $\mathbb{Z}$ it does not, and there is no such example: a subgroup of an abelian group with a basis [has a basis too][^subgroups], and by (d) a projective group is such a subgroup.

[^subgroups]: For infinitely many generators this needs some set theory. We take it from the theory of modules over principal ideal domains.

Between these two cases there are rings that do not fall apart and still have projective modules without a basis. Some of them come from geometry, where a strip may be twisted like that of Möbius.

Projective modules have nothing to lose. If $P$ is projective, the maps from $P$ keep every exact sequence, whatever stands in it. For let $A \xrightarrow{f} B \xrightarrow{g} C$ be exact at $B$, and let $v : P \to B$ satisfy $gv = 0$. Then $v$ has its values in $f(A)$, and it can be lifted along the surjective map $A \to f(A)$. And $gf = 0$ gives the other direction. One has to work with the other modules too, of course. But as every module is a quotient of a module with a basis, there is always a projective module near.

:::write whole-proof proof | From a summand to every lift
Let $R$ be a ring with $1$ and $P$ an $R$-module, and let $Q$ be a module such that $P \oplus Q$ has a basis. Let $\mu : M \to N$ be a surjective linear map and $u : P \to N$ linear. Construct a linear map $\tilde u : P \to M$ with $\mu\tilde u = u$. Then show with an example that it is not enough that $P$ is a *quotient* of a module with a basis.
+++ hint
Extend $u$ to $P \oplus Q$ first.
+++
Let $u'(p, q) = u(p)$. This is a linear map $P \oplus Q \to N$. Let $E$ be a basis of $P \oplus Q$. For each $e$ in $E$ choose $m_e$ in $M$ with $\mu(m_e) = u'(e)$, which is possible since $\mu$ is surjective. There is exactly one linear map $w : P \oplus Q \to M$ with $w(e) = m_e$ for all $e$ in $E$. The linear maps $\mu w$ and $u'$ agree on $E$, so they are equal. Put $\tilde u(p) = w(p, 0)$. Then $\mu(\tilde u(p)) = u'(p, 0) = u(p)$.

Every module is a quotient of a module with a basis. The group $\mathbb{Z}/2$ is a quotient of $\mathbb{Z}$, but its identity does not lift along $\mathbb{Z}/4 \to \mathbb{Z}/2$: the elements over $1$ are $1$ and $3$, and their doubles are not $0$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- On a basis one may choose freely. On generators the choices have to satisfy the relations between them.
- A summand inherits lifts: extend by $0$, lift on the whole, restrict.
- To see that something splits, lift an identity.
- If you know nothing about a module, take all its elements as generators.
- Whether a module is projective depends on the ring that acts. For $\mathbb{Z}/m$ over $\mathbb{Z}/n$ it depends on common factors of $m$ and $\frac nm$.
:::

## Problems

:::write divisors short | Twelve hours
For which divisors $m$ of $12$ is $\mathbb{Z}/m$ projective over $\mathbb{Z}/12$? For each of them name the $e$ in $\mathbb{Z}/12$ with $ee = e$ whose multiples form a group with $m$ elements.
+++
The pairs $m, \frac{12}m$ without a common factor larger than $1$ are $1, 12$ and $3, 4$ and $4, 3$ and $12, 1$. So $m = 1, 3, 4, 12$.

The numbers with $ee = e$ are $0, 1, 4, 9$. The multiples of $0$ form a group with one element, those of $1$ all of $\mathbb{Z}/12$. The multiples of $4$ are $0, 4, 8$, and those of $9$ are $0, 9, 6, 3$. So $m = 1, 3, 4, 12$ belong to $e = 0, 4, 9, 1$.
:::

:::write idempotent proof | A number that is its own square
Let $R$ be a ring with $1$, not necessarily commutative, and $e$ in $R$ with $ee = e$.

(a) Show that the left ideal $Re$ of all $re$ is a projective module.

(b) Let $\mu : M \to N$ be a surjective linear map of left $R$-modules, and let $u : Re \to N$ be linear. Let $y$ in $M$ lie over $u(e)$. Find a lift of $u$, with one multiplication.
+++ hint
Every $r$ is $re + r(1 - e)$.
+++
(a) Every $r$ in $R$ is $re + r(1 - e)$. If $re = s(1 - e)$, multiply by $e$ from the right: $re = ree = s(1 - e)e = s(e - ee) = 0$. So $R$ is the direct sum of $Re$ and $R(1 - e)$. As $R$ has the basis $1$, the module $Re$ is projective.

(b) $\tilde u(re) = rey$. This makes sense and is linear, because it is the restriction of the linear map $R \to M$, $r \mapsto ry$, to $Re$. And $\mu(rey) = re\,u(e) = u(ree) = u(re)$. So the generator $e$ goes to $ey$.
:::

:::write sums proof | Many summands
Let $P_i$ be modules, one for each $i$ in a set $I$. Show that $\bigoplus P_i$ is projective if and only if every $P_i$ is. Then show that the *product* of infinitely many copies of $\mathbb{Z}/6$ is projective over $\mathbb{Z}/6$.
+++ hint
To give a linear map on a direct sum is to give one on each summand.
+++
Let all $P_i$ be projective, let $\mu : M \to N$ be surjective and $u : \bigoplus P_i \to N$ linear. Lift the restriction of $u$ to each $P_i$. The lifts together give a linear map on the direct sum, and it lifts $u$.

Conversely let the direct sum be projective, and let $u : P_j \to N$ be linear. Extend it by $0$ to all other summands, lift it, and restrict the lift to $P_j$.

The product of copies of $\mathbb{Z}/6$ is a module over $\mathbb{Z}/6$. No square of a prime divides $6$, so every such module is projective.
:::
