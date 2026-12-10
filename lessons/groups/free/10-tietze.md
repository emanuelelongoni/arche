---
id: lesson.grp.free.tietze
title: Tietze transformations and telling presentations apart
cluster: grp.free
state: draft
assumes:
  - id: grp.free.presentation
    reason: Every statement is about groups <X | R> = F(X)/N with N the normal closure of R; the notation, the value of a word, relators, consequences, "finitely presented" and deficiency are taken from there.
  - id: grp.free.consequence-of-relations
    reason: The moves are defined through consequences. Statement 2 there (a consequence is the reduced form of a product of finitely many conjugates of relators and their inverses) is what makes the proof of the theorem on finitely presented groups work, and it is used in Proof B of the theorem that moves preserve the group and in statement 3 of generator elimination.
  - id: grp.free.von-dyck
    reason: Proof A that adding a generator preserves the group, Proof B of generator elimination, the proof of the theorem on finitely presented groups and Proof B of the trefoil theorem all define homomorphisms out of presented groups by choosing images of generators and checking relators; statement 2 there (the value of a word goes to the value of the word at the images) is used throughout.
  - id: grp.free.presentation-is-largest-model
    reason: Statement 1 there (the elements x-bar generate <X | R>) is used whenever a homomorphism is identified by its values on generators.
  - id: grp.free.homs-out-of-a-presentation
    reason: The theorem on invariants rests on its statement 1 (homomorphisms are the solutions of the relators), statement 2 (into an abelian group the equations are linear in exponent sums) and statement 3 (the largest abelian quotient is presented by adding the commutators of generators); the last is also used for the trefoil theorem and Exercises 3 and 16.
  - id: grp.homs.homomorphism
    reason: Composites of homomorphisms, images and kernels are used throughout; Proof B that moves preserve the group uses that a kernel is a normal subgroup.
  - id: grp.foundations.check-on-generators
    reason: Every argument by mutually inverse homomorphisms uses that two homomorphisms agreeing on a generating set are equal.
  - id: grp.free.universal-property
    reason: Proof B that moves preserve the group defines the substitution homomorphism from F(X with z) to F(X) on the basis.
  - id: grp.free.maps-between-free-groups
    reason: Proof B that moves preserve the group regards F(X) as a subgroup of F(X with z); the inclusion of bases induces an injective homomorphism.
  - id: grp.homs.first-isomorphism
    reason: Proof B that moves preserve the group identifies the larger presented group with the image of a homomorphism whose kernel has been computed.
  - id: grp.cosets.normal-closure
    reason: The normal closure of a set is the smallest normal subgroup containing it; used in Proof B that moves preserve the group and in the theorem on finitely presented groups.
  - id: grp.free.dihedral-presentation
    reason: The example joining the two presentations of D_n starts from its two statements; Exercises 1, 4, 6 and 14 use that <u, v | u^2, v^2, (uv)^n> has order 2n.
  - id: grp.free.quaternion-presentation
    reason: The examples on Q_8 take from it that <a, b | a^4, a^2 b^-2, b a b^-1 a> is Q_8 and that the same group is given by a^2 = b^2 = (ab)^2.
  - id: x.grp.free.von-dyck.14
    reason: The example reducing <a, b, c | ab = c, bc = a, ca = b> ends at the presentation <a, b | aba = b, bab = a>, which that exercise shows to be Q_8; its derivations are restated as moves.
  - id: grp.free.cyclic-and-abelian-presentations
    reason: <c | c^6> is C_6, <a | > is Z and <a, b | a^2, b^3, aba^-1b^-1> is C_2 x C_3; used in the pair, the examples and Exercises 1, 3, 8 and 12.
  - id: grp.free.presentation-recognition
    reason: The solution of Exercise 4 concludes that a homomorphism from a group with at most six elements onto S_3 is an isomorphism.
  - id: grp.free.multiplication-table-presentation
    reason: The solution of Exercise 13 uses that every finite group is finitely presented.
  - id: grp.free.positive-deficiency-infinite
    reason: The discussion of deficiency after the false statement on deficiency, and the solution of Exercise 5(a), compare with it.
  - id: grp.free.infinite-dihedral-presentation
    reason: The solution of Exercise 14 uses that every element of <a, b | a^2, b^2> is the value of exactly one alternating word.
  - id: grp.free.rank
    reason: The solution of Exercise 5(c) uses that free groups on two sets of the same cardinality are isomorphic.
  - id: x.grp.free.presentations.05
    reason: The example of a trivial group in disguise restates as moves the derivation found there.
  - id: grp.solvable.derived-subgroup
    reason: The largest abelian quotient G/G' in the theorem on invariants; its proof uses that a homomorphism carries commutators to commutators.
  - id: grp.zoo.s3
    reason: The elements of S_3 (three transpositions, two 3-cycles), used in the trefoil theorem, the false statements and Exercises 4, 6 and 15.
  - id: grp.homs.aut-of-s3
    reason: The solution of Exercise 15 uses that S_3 has exactly six automorphisms.
  - id: grp.products.direct-product
    reason: The answer to Exercise 16 is the direct product C_d x Z, and the solution computes in it componentwise.
  - id: grp.foundations.subgroups-of-cyclic
    reason: The solution of Exercise 12 uses that the subgroup of an infinite cyclic group generated by the m_i-th powers of a generator is generated by its g-th power, g the greatest common divisor of the m_i.
  - id: grp.zoo.q-and-q-mod-z
    reason: The false statement on equal counts uses that every element of (Q, +) is n times another, for every n >= 1.
  - id: grp.free.eg-largest-abelian-quotients
    reason: The false statement on equal counts takes from it that D_4 and Q_8 have the same largest abelian quotient V_4.
techniques: [tech.change-the-presentation, tech.mutually-inverse-homs, tech.define-on-generators-and-check-relations, tech.factor-through-the-quotient, tech.distinguish-by-an-invariant, tech.abelianise, tech.do-linear-algebra-over-fp, tech.pin-down-a-map-by-generator-images, tech.detect-in-a-concrete-model, tech.compare-sizes-to-force-equality, tech.rewrite-to-a-normal-form, tech.sort-homomorphisms-by-image]
connections:
  - from: grp.free.tietze-moves-preserve-the-group
    rel: uses
    to: grp.free.von-dyck
    reason: Proof A builds the isomorphism for a new generator and its inverse by von Dyck's theorem, checking relators in each direction.
  - from: grp.free.tietze
    rel: uses
    to: grp.free.tietze-moves-preserve-the-group
    reason: The direction from moves to isomorphism composes the move isomorphisms; the other direction uses that each added relator is a consequence, which is read off through a move isomorphism.
  - from: grp.free.generator-elimination
    rel: specialises
    to: grp.free.tietze
    reason: For a finite presentation, eliminating a generator is a particular finite sequence of Tietze moves, at most two for each other relator and one to remove the generator.
  - from: grp.free.tietze
    rel: contrasts-with
    to: grp.free.false-isomorphic-presentations-have-equal-normal-closures
    reason: Equal normal closures describe only the isomorphisms that fix the named generators; Tietze's theorem describes every isomorphism between finitely presented groups by also letting the generators change.
  - from: grp.free.trefoil-two-presentations
    rel: illuminates
    to: grp.free.false-braid-relations-present-sn
    reason: The group <s, t | sts = tst> met there as the braid relations without the squares is the group <a, b | a^2 = b^3>, with a = sts and b = st.
  - from: grp.free.invariants-from-presentations
    rel: uses
    to: grp.free.homs-out-of-a-presentation
    reason: The number of homomorphisms into a finite group is the number of solutions of the relators, and into C_p it is the number of solutions of a linear system over the field of p elements.
  - from: grp.free.finitely-presented-on-any-generators
    rel: uses
    to: grp.free.consequence-of-relations
    reason: Each of finitely many translated words is a product of finitely many conjugates of relators, so finitely many relators are used in all.
  - from: grp.free.invariants-from-presentations
    rel: same-idea-as
    to: grp.free.rank
    reason: Free groups of different finite ranks are told apart by counting homomorphisms to C_2; statement 3 here is the same count for any finite presentation, with the rank of the exponent-sum matrix subtracted.
checks:
  scripts: [checks/tietze.py]
  attack: {date: 2026-12-10, objections: 4, open: 0, note: "Mathematical audit and SageMath checks of presentations, abelian invariants and homomorphism counts."}
---


# Tietze transformations and telling presentations apart

Lessons 08 and 09 proved that particular presentations give particular named groups, each time by an upper bound and a model. This lesson asks the question between two presentations, with no named group in sight: do $\langle X \mid R \rangle$ and $\langle Y \mid S \rangle$ define isomorphic groups? There are two things one can do. To show that they do, change one presentation into the other by small steps, each of which visibly keeps the group; the steps are the four *Tietze moves*, and Tietze's theorem says that for finite presentations they always suffice. To show that they do not, compute something from each presentation that an isomorphism would have to preserve, and find a difference.

**Notation.** As in [[grp.free.presentation]]: a word in $X$ is a finite string of letters $x$ and formal inverses $x^{-1}$, $x \in X$; $\epsilon$ is the empty word; $\rho(w)$ is the reduced form of $w$; $w^{-1}$ is the formal inverse of the word $w$ (the letters in reverse order, each inverted); $\langle\!\langle R \rangle\!\rangle$ is the normal closure in $F(X)$ of the reduced forms of the words in $R$; and $\bar w$ is the value of $w$ in $\langle X \mid R \rangle$. A relation $u = v$ in a list of relators stands for the relator $u v^{-1}$. For a map $\varphi$ from $X$ to a group, $w(\varphi)$ is the value of $w$ when each $x$ is replaced by $\varphi(x)$. When two presentations are in play, the group in which a bar is taken is named. Since $\langle\!\langle R \rangle\!\rangle$ depends only on the reduced forms, a relator may be replaced by its reduced form, and a relator whose reduced form is $\epsilon$ may be deleted, without changing the group at all; this is done without comment after substitutions.

For a word $r$ in $X$, a letter $x \in X$ and a word $w$, write $r[x := w]$ for the word obtained from $r$ by replacing each letter $x$ by $w$ and each letter $x^{-1}$ by $w^{-1}$. It is not reduced in general.

## Two cases first

<!-- unit: kind=pair id=grp.free.pair-braid-relation-and-cyclic-group-of-order-six check=attacked,script -->
**Two pairs of presentations.**

*Case 1: $B = \langle x, y \mid xyx = yxy \rangle$ and $T = \langle a, b \mid a^2 = b^3 \rangle$.* Nothing about the two lists suggests the same group. In $B$, give names to two elements: $a = xyx$ and $b = xy$. Then

$$a^2 = (xyx)(xyx) = (xyx)(yxy) = (xy)(xy)(xy) = b^3 ,$$

where the second equality replaces the second factor by means of the relation, and the third only regroups the six letters. So the elements $a, b$ of $B$ satisfy the relation of $T$. The old generators can be recovered from the new names: $b^{-1} a = (xy)^{-1}(xyx) = x$ and $a^{-1} b^2 = (xyx)^{-1}(xy)(xy) = x^{-1}y^{-1}x^{-1}\,x\,y\,x\,y = y$.

Now start from $T$ and give names to two of its elements: $x = b^{-1}a$ and $y = a^{-1}b^2$. Then $xy = b^{-1} a\, a^{-1} b^2 = b$ and $xyx = b\, b^{-1} a = a$, while $yxy = a^{-1} b^2\, b = a^{-1} b^3 = a^{-1} a^2 = a$, by the relation of $T$. So $xyx = yxy$: these elements of $T$ satisfy the relation of $B$. And $a$, $b$ are recovered as $xyx$ and $xy$.

*Case 2: $K = \langle a, b \mid a^2,\ b^3,\ aba^{-1}b^{-1} \rangle$ and $L = \langle c \mid c^6 \rangle$.* In $K$ name the element $c = ab$. Since $a$ and $b$ commute, $c^k = a^k b^k$ for every $k$, so $c^6 = (a^2)^3 (b^3)^2 = e$: the relation of $L$ holds. The old generators are recovered: $c^3 = a^3 b^3 = a$ and $c^4 = a^4 b^4 = b$. In the other direction, in $L$ name $a = c^3$ and $b = c^4$. Then $a^2 = c^6 = e$, $b^3 = c^{12} = e$, and $a$, $b$ commute, being powers of $c$: the relations of $K$ hold. And $c$ is recovered as $ab = c^7 = c$.

**Prompt.** In each case, list the kinds of step that were taken, in the order in which they could be taken to pass from the first presentation to the second. What must be checked at each kind of step for the group to stay the same?

<details>
<summary>What the two cases share</summary>

Four kinds of step occur, and no others.

1. *A new name.* A new symbol is introduced for a word in the old generators ($a = xyx$ and $b = xy$; $c = ab$). Nothing is to be checked: the word names an element already there.
2. *A new relation.* A relation among the symbols is derived from those present ($a^2 = b^3$, $x = b^{-1}a$, $y = a^{-1}b^2$; $c^6 = e$, $a = c^3$, $b = c^4$). What is checked is that it follows from the relations present.
3. *An old name is dropped.* A generator that the relations express through the others ($x = b^{-1}a$, $y = a^{-1}b^2$; $a = c^3$, $b = c^4$) is replaced by that expression everywhere and removed. What is checked is that the expression does not involve the generator itself.
4. *An old relation is dropped.* A relation that follows from the others is removed (in Case 1, after the replacement the relation $xyx = yxy$ reads $a b^{-3} a = e$, which follows from $a^2 = b^3$). What is checked is that it follows from the relations that remain.

Each step keeps the group, for a reason that can be stated once and for all ([[grp.free.tietze-moves-preserve-the-group]]). The claim that every pair of finite presentations of one group is joined by such steps is Tietze's theorem ([[grp.free.tietze]]). Case 1 is proved in full as [[grp.free.trefoil-two-presentations]], and Case 2 is written out move by move in [[grp.free.eg-c2-times-c3-to-c6]].

</details>

## Statements

<!-- unit: kind=definition id=grp.free.tietze-transformations check=attacked -->
**Definition (Tietze moves).** Let $X$ be a set and $R$ a set of words in $X$. Each of the following replaces the pair $(X, R)$ by a pair $(X', R')$; it is called a *Tietze move* (or *Tietze transformation*) from the presentation $\langle X \mid R \rangle$ to the presentation $\langle X' \mid R' \rangle$.

- **(T1) Add a relator.** Let $s$ be a word in $X$ that is a consequence of $R$. Put $X' = X$ and $R' = R \cup \lbrace s \rbrace$.
- **(T2) Remove a relator.** Let $r \in R$ be a consequence of $R \setminus \lbrace r \rbrace$. Put $X' = X$ and $R' = R \setminus \lbrace r \rbrace$.
- **(T3) Add a generator.** Let $z$ be a symbol not in $X$ and let $w$ be a word in $X$. Put $X' = X \cup \lbrace z \rbrace$ and $R' = R \cup \lbrace z^{-1} w \rbrace$.
- **(T4) Remove a generator.** Let $z \in X$ and let $w$ be a word in $X \setminus \lbrace z \rbrace$ such that $z^{-1} w \in R$ and neither $z$ nor $z^{-1}$ occurs in any other word of $R$. Put $X' = X \setminus \lbrace z \rbrace$ and $R' = R \setminus \lbrace z^{-1} w \rbrace$.

The side conditions are part of the moves. In (T2) the relator must follow from the relators that *remain*. In (T3) the new symbol must be new and $w$ must not involve it. In (T4) the word $w$ must not involve $z$, and $z$ must occur nowhere else. What goes wrong without each condition is shown in [[grp.free.false-remove-all-redundant-relators-at-once]] and [[grp.free.false-a-defined-generator-can-always-be-removed]].

*The moves come in inverse pairs.* If $(X, R')$ comes from $(X, R)$ by (T1) with $s \notin R$, then $s$ is a consequence of $R = R' \setminus \lbrace s \rbrace$, so (T2) leads back; and (T1) undoes (T2), since the removed relator is a consequence of what remains. If $(X', R')$ comes from $(X, R)$ by (T3), then $z \in X'$, $w$ is a word in $X' \setminus \lbrace z \rbrace = X$, and $z$ occurs in no word of $R$, because these are words in $X$; so (T4) leads back. And (T3) undoes (T4): $z \notin X \setminus \lbrace z \rbrace$ and $w$ is a word in $X \setminus \lbrace z \rbrace$. A move (T1) with $s \in R$ changes nothing and is left out of every count.

Each move that changes the presentation adds or removes exactly one relator. The moves (T3) and (T4) do not change the deficiency $\lvert X \rvert - \lvert R \rvert$ of a finite presentation; (T1) lowers it by one and (T2) raises it by one.

<!-- unit: kind=theorem id=grp.free.tietze-moves-preserve-the-group check=attacked -->
**Theorem (Tietze moves preserve the group).** Let $\langle X' \mid R' \rangle$ be obtained from $\langle X \mid R \rangle$ by one Tietze move. Then there is exactly one isomorphism

$$\tau \colon \langle X \mid R \rangle \to \langle X' \mid R' \rangle \quad \text{with} \quad \tau(\bar x) = \bar x \ \text{ for every } x \in X \cap X' ,$$

the bar on the left being taken in $\langle X \mid R \rangle$ and on the right in $\langle X' \mid R' \rangle$. In detail:

1. For (T1) and (T2), $\langle\!\langle R' \rangle\!\rangle = \langle\!\langle R \rangle\!\rangle$ in $F(X)$, the two presented groups are the same quotient of $F(X)$, and $\tau$ is the identity map.
2. For (T3), with new generator $z$ and relator $z^{-1} w$: $\tau(\bar x) = \bar x$ for $x \in X$, and $\tau^{-1}$ sends $\bar x \mapsto \bar x$ and $\bar z \mapsto \bar w$.
3. For (T4), removing $z$ and $z^{-1} w$: $\tau(\bar x) = \bar x$ for $x \ne z$ and $\tau(\bar z) = \bar w$.

Call $\tau$ the *move isomorphism*. A finite sequence of moves from $\langle X \mid R \rangle$ to $\langle Y \mid S \rangle$ therefore gives an isomorphism $\langle X \mid R \rangle \to \langle Y \mid S \rangle$, the composite of the move isomorphisms.

<!-- unit: kind=theorem id=grp.free.generator-elimination check=attacked -->
**Theorem (eliminating a generator).** Let $X$ be a set, $R$ a set of words in $X$, $x \in X$, and $w$ a word in $X \setminus \lbrace x \rbrace$ with $x^{-1} w \in R$. Put

$$R^{\ast} = \lbrace\, r[x := w] : r \in R,\ r \ne x^{-1}w \,\rbrace ,$$

a set of words in $X \setminus \lbrace x \rbrace$.

1. There is an isomorphism $\sigma \colon \langle X \mid R \rangle \to \langle X \setminus \lbrace x \rbrace \mid R^{\ast} \rangle$ with $\sigma(\bar y) = \bar y$ for $y \in X \setminus \lbrace x \rbrace$ and $\sigma(\bar x) = \bar w$. Its inverse sends $\bar y \mapsto \bar y$.
2. If $R$ is finite, then $\langle X \setminus \lbrace x \rbrace \mid R^{\ast} \rangle$ is obtained from $\langle X \mid R \rangle$ by at most $2(\lvert R \rvert - 1) + 1$ Tietze moves, and the composite of their move isomorphisms is $\sigma$.
3. *(A relator in which $x$ occurs exactly once.)* Suppose instead that some $r_0 \in R$ has the form $u\, x^{\varepsilon} v$ with $\varepsilon \in \lbrace 1, -1 \rbrace$ and $u$, $v$ words in $X \setminus \lbrace x \rbrace$. Put $w = u^{-1} v^{-1}$ if $\varepsilon = 1$, and $w = v u$ if $\varepsilon = -1$. Then $x^{-1} w$ is a consequence of $\lbrace r_0 \rbrace$ and $r_0$ is a consequence of $\lbrace x^{-1} w \rbrace$. So $\langle X \mid R \rangle = \langle X \mid (R \setminus \lbrace r_0 \rbrace) \cup \lbrace x^{-1} w \rbrace \rangle$ as quotients of $F(X)$, and statements 1 and 2 apply to the second presentation.
4. *(Renaming.)* Let $x'$ be a symbol not in $X$. Then there is an isomorphism from $\langle X \mid R \rangle$ to $\langle (X \setminus \lbrace x \rbrace) \cup \lbrace x' \rbrace \mid \lbrace r[x := x'] : r \in R \rbrace \rangle$ with $\bar x \mapsto \bar x'$ and $\bar y \mapsto \bar y$ for $y \ne x$; if $R$ is finite it is the composite of the move isomorphisms of a finite sequence of Tietze moves.

In words: a generator that some relator expresses through the others may be struck out, provided it is replaced by that expression in every other relator. A generator that occurs twice or more in every relator in which it occurs cannot be removed in this way ([[grp.free.false-any-generator-in-a-relator-can-be-eliminated]]).

<!-- unit: kind=theorem id=grp.free.tietze check=attacked -->
**Theorem (Tietze).** Let $\langle X \mid R \rangle$ and $\langle Y \mid S \rangle$ be finite presentations: $X$, $R$, $Y$, $S$ are finite. The following are equivalent.

1. The groups $\langle X \mid R \rangle$ and $\langle Y \mid S \rangle$ are isomorphic.
2. There is a finite sequence of Tietze moves leading from $\langle X \mid R \rangle$ to $\langle Y \mid S \rangle$.

More exactly: for every isomorphism $\theta \colon \langle X \mid R \rangle \to \langle Y \mid S \rangle$ there is a finite sequence of Tietze moves from the first presentation to the second whose move isomorphisms compose to $\theta$.

*What the theorem does not give.* The proof needs the isomorphism $\theta$ before it produces the moves, so it is no method for deciding whether two presentations give isomorphic groups, and it gives no bound on the length of the words the moves introduce (the words that express one set of generators in the other, and the products of conjugates that certify each added relator); the sizes of the two presentations bound the *number* of moves in the proof. Stated without proof: there is no procedure that decides, for every pair of finite presentations, whether the two groups are isomorphic ([undecidability of the isomorphism problem](https://www.cambridge.org/core/books/abs/groups-combinatorics-and-geometry/testing-for-isomorphism-between-finitely-presented-groups/02804DB9558830FD034C477A22CE9F8D)); see [[grp.free.word-problem]]. *Finiteness is needed* for statement 2 as it stands: $\langle a \mid a^2, a^4, a^6, \dots \rangle$ and $\langle a \mid a^2 \rangle$ are the same group ([[grp.free.false-infinitely-many-relators-means-not-finitely-presented]]), but each move changes the set of relators by one word, so after finitely many moves from the first presentation infinitely many relators are still present.

<!-- unit: kind=theorem id=grp.free.finitely-presented-on-any-generators check=attacked -->
**Theorem (a finitely presented group needs only finitely many of any relators).** Let $X$ be a finite set and $R$ a set of words in $X$, finite or infinite, and suppose that the group $G = \langle X \mid R \rangle$ is finitely presented, that is, isomorphic to $\langle Y \mid S \rangle$ for some finite $Y$ and $S$. Then there is a finite subset $R_0 \subseteq R$ of which every word in $R$ is a consequence. So $\langle\!\langle R_0 \rangle\!\rangle = \langle\!\langle R \rangle\!\rangle$ and $\langle X \mid R_0 \rangle = \langle X \mid R \rangle$.

So being finitely presented does not depend on the finite generating set chosen: if one finite presentation exists, then on any finite set of generators finitely many of the relations among them already imply all the others. The theorem is also how one shows that a group is *not* finitely presented: exhibit generators $X$, finite in number, and relators $r_1, r_2, \dots$ presenting it, such that for every $n$ some $r_m$ is not a consequence of $r_1, \dots, r_n$. (No such example is proved in this lesson; the lamplighter group of [[grp.free.eg-stated-without-proof]] is one.)

*The hypothesis that $X$ is finite is needed.* $\langle x_1, x_2, \dots \mid x_1, x_2, \dots \rangle$ is the trivial group, which is finitely presented. But for a finite set $R_0$ of these relators, some $x_m$ is not in $R_0$, and sending $x_m \mapsto 1$ and every other generator to $0$ gives a homomorphism $\langle X \mid R_0 \rangle \to \mathbb{Z}$ ([[grp.free.von-dyck]]) under which $\bar x_m \mapsto 1$; so $x_m$ is not a consequence of $R_0$.

<!-- unit: kind=theorem id=grp.free.trefoil-two-presentations check=attacked,script -->
**Theorem (two presentations of one group).** Let $B = \langle x, y \mid xyx = yxy \rangle$ and $T = \langle a, b \mid a^2 = b^3 \rangle$, that is, $B = \langle x, y \mid xyx\,y^{-1}x^{-1}y^{-1} \rangle$ and $T = \langle a, b \mid a^2 b^{-3} \rangle$.

1. There is an isomorphism $\theta \colon B \to T$ with $\theta(\bar x) = \bar b^{-1} \bar a$ and $\theta(\bar y) = \bar a^{-1} \bar b^{2}$. Its inverse sends $\bar a \mapsto \bar x \bar y \bar x$ and $\bar b \mapsto \bar x \bar y$. The presentation of $T$ is obtained from that of $B$ by a finite sequence of Tietze moves.
2. The group is infinite: there is a homomorphism of $B$ onto $\mathbb{Z}$ with $\bar x, \bar y \mapsto 1$; on $T$ it reads $\bar a \mapsto 3$, $\bar b \mapsto 2$.
3. The group is not abelian: there is a homomorphism of $B$ onto $S_3$ with $\bar x \mapsto (1\,2)$, $\bar y \mapsto (2\,3)$; on $T$ it reads $\bar a \mapsto (1\,3)$, $\bar b \mapsto (1\,2\,3)$.
4. Its largest abelian quotient is infinite cyclic: $B/B' \cong \mathbb{Z}$, by the homomorphism of statement 2.

The group $B$ is the braid group on three strands, met as $B_3$ in [[grp.free.false-braid-relations-present-sn]]. It is also the group that topology attaches to the trefoil knot (stated only; nothing here uses it), which is where the name of the unit comes from.

<!-- unit: kind=theorem id=grp.free.invariants-from-presentations check=attacked,script -->
**Theorem (invariants that can be read off a presentation).**

1. Let $\theta \colon G_1 \to G_2$ be an isomorphism of groups and $H$ any group. Then $f \mapsto f \circ \theta$ is a bijection from $\mathrm{Hom}(G_2, H)$ to $\mathrm{Hom}(G_1, H)$, and it matches the homomorphisms onto $H$ with one another. Also $\theta(G_1') = G_2'$, so $\theta$ induces an isomorphism $G_1/G_1' \cong G_2/G_2'$ of the largest abelian quotients.
2. Let $G = \langle X \mid R \rangle$ with $X$ and $R$ finite, and let $H$ be a finite group. Then $\lvert \mathrm{Hom}(G, H) \rvert$ is the number of maps $\varphi \colon X \to H$ with $r(\varphi) = e$ for every $r \in R$, and it is found by testing the $\lvert H \rvert^{\lvert X \rvert}$ maps one by one. The largest abelian quotient is $\langle X \mid R \cup C \rangle$, with $C$ the set of commutators $x y x^{-1} y^{-1}$ of generators.
3. Let $G = \langle x_1, \dots, x_k \mid R \rangle$, let $p$ be a prime, and let $E_p$ be the matrix over the field $\mathbb{F}_p$ of $p$ elements with one row $(\varepsilon_1(r), \dots, \varepsilon_k(r))$ modulo $p$ for each $r \in R$, where $\varepsilon_i(r)$ is the exponent sum of $x_i$ in $r$. Then

$$\lvert \mathrm{Hom}(G, C_p) \rvert = p^{\,k - \operatorname{rank}(E_p)} .$$

So if two presentations give different numbers of homomorphisms into some finite group, or non-isomorphic largest abelian quotients, they present non-isomorphic groups. The converse fails for any fixed finite list of test groups ([[grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic]]); for finite groups the counts into all finite groups together do decide ([[x.grp.free.tietze.17]]).

## Proofs

<!-- unit: kind=proof id=grp.free.tietze-moves-preserve-the-group.proof-same-normal-closure-or-inverse-homs of=grp.free.tietze-moves-preserve-the-group check=attacked -->
**Proof A that the moves preserve the group (equal normal closures; two homomorphisms that undo each other).**

*Idea.* Adding or removing a consequence does not change the normal closure, so the group is literally the same. For a new generator $z = w$, von Dyck's theorem gives a homomorphism in each direction, one forgetting nothing and one sending $z$ to $w$, and they undo each other.

*(T1).* Let $N = \langle\!\langle R \rangle\!\rangle$ and let $s$ be a consequence of $R$, so that $\rho(s) \in N$ ([[grp.free.presentation]]). The normal closure $\langle\!\langle R \cup \lbrace s \rbrace \rangle\!\rangle$ is the smallest normal subgroup of $F(X)$ containing the reduced forms of the words of $R$ and $\rho(s)$ ([[grp.cosets.normal-closure]]). $N$ is a normal subgroup containing all of these, so $\langle\!\langle R \cup \lbrace s \rbrace \rangle\!\rangle \subseteq N$; and $N \subseteq \langle\!\langle R \cup \lbrace s \rbrace \rangle\!\rangle$ because the right side is a normal subgroup containing the reduced forms of the words of $R$. So the two normal closures are equal, the two presented groups are the same quotient $F(X)/N$, and the identity map sends each $\bar x$ to $\bar x$.

*(T2).* Here $R = R' \cup \lbrace r \rbrace$ with $r$ a consequence of $R'$. By the case (T1) applied to $R'$ and $s = r$, $\langle\!\langle R \rangle\!\rangle = \langle\!\langle R' \rangle\!\rangle$.

*(T3).* Let $P = \langle X \mid R \rangle$ and $Q = \langle X \cup \lbrace z \rbrace \mid R \cup \lbrace z^{-1}w \rbrace \rangle$, with $z \notin X$ and $w$ a word in $X$. Write $\bar u^P$ and $\bar u^Q$ for values in the two groups.

Define $\varphi \colon X \to Q$ by $\varphi(x) = \bar x^Q$. For $r \in R$, the value $r(\varphi)$ is $\bar r^Q$, which is $e$ because $r$ is a relator of $Q$. By [[grp.free.von-dyck]] there is a homomorphism $\alpha \colon P \to Q$ with $\alpha(\bar x^P) = \bar x^Q$ for $x \in X$, and $\alpha(\bar u^P) = \bar u^Q$ for every word $u$ in $X$.

Define $\psi \colon X \cup \lbrace z \rbrace \to P$ by $\psi(x) = \bar x^P$ and $\psi(z) = \bar w^P$. For $r \in R$, $r(\psi) = \bar r^P = e$. For the relator $z^{-1}w$: since $w$ is a word in $X$, its value under $\psi$ is $\bar w^P$, so $(z^{-1}w)(\psi) = (\bar w^P)^{-1}\, \bar w^P = e$. By [[grp.free.von-dyck]] there is a homomorphism $\beta \colon Q \to P$ with $\beta(\bar x^Q) = \bar x^P$ and $\beta(\bar z^Q) = \bar w^P$.

The composite $\beta \circ \alpha$ fixes each $\bar x^P$, and these generate $P$ ([[grp.free.presentation-is-largest-model]], statement 1), so $\beta \circ \alpha$ is the identity of $P$ ([[grp.foundations.check-on-generators]]). The composite $\alpha \circ \beta$ fixes each $\bar x^Q$, and it sends $\bar z^Q$ to $\alpha(\bar w^P) = \bar w^Q$. Now $z^{-1}w$ is a relator of $Q$, so $(\bar z^Q)^{-1}\, \bar w^Q = e$, that is $\bar w^Q = \bar z^Q$. So $\alpha \circ \beta$ fixes every generator of $Q$ and is the identity of $Q$. Hence $\tau = \alpha$ is an isomorphism with inverse $\beta$, as stated in 2.

*(T4).* The presentation $\langle X \mid R \rangle$ is obtained from $\langle X' \mid R' \rangle$ by the move (T3) that adds $z$ with the relator $z^{-1}w$ ([[grp.free.tietze-transformations]], the remark on inverse pairs). By the case (T3), with the two presentations exchanged, there is an isomorphism $\beta \colon \langle X \mid R \rangle \to \langle X' \mid R' \rangle$ with $\beta(\bar x) = \bar x$ for $x \ne z$ and $\beta(\bar z) = \bar w$. Take $\tau = \beta$.

*Uniqueness.* In every case the elements $\bar x$, $x \in X \cap X'$, generate $\langle X \mid R \rangle$: for (T1), (T2), (T3) these are all the generators, and for (T4) the relator $z^{-1}w$ gives $\bar z = \bar w$, a product of the others and their inverses. A homomorphism is determined by its values on a generating set ([[grp.foundations.check-on-generators]]). $\blacksquare$

*Uses.* [[grp.free.presentation]], [[grp.cosets.normal-closure]], [[grp.free.von-dyck]], [[grp.free.presentation-is-largest-model]], [[grp.foundations.check-on-generators]]. Techniques: [[tech.define-on-generators-and-check-relations]], [[tech.mutually-inverse-homs]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.free.tietze-moves-preserve-the-group.proof-kernel-of-the-substitution of=grp.free.tietze-moves-preserve-the-group check=attacked -->
**Proof B of the case (T3) (the kernel of the substitution $z := w$).**

*Idea.* Substituting $w$ for $z$ is a homomorphism from the free group on $X \cup \lbrace z \rbrace$ onto the free group on $X$. Follow it by the quotient map to $P$ and compute the kernel: it is exactly the normal closure of $R$ and $z^{-1}w$. The first isomorphism theorem then identifies $Q$ with $P$.

Let $X' = X \cup \lbrace z \rbrace$. The reduced words in $X$ are reduced words in $X'$, and $F(X)$ is a subgroup of $F(X')$ ([[grp.free.maps-between-free-groups]]). Write $w_0 = \rho(w) \in F(X)$. Let $N = \langle\!\langle R \rangle\!\rangle$, a normal subgroup of $F(X)$, with quotient map $\pi \colon F(X) \to P$; and let $M$ be the normal closure in $F(X')$ of the reduced forms of the words of $R$ together with $z^{-1} w_0$, so that $Q = F(X')/M$. (The word $z^{-1}w_0$ is reduced, since $w_0$ is reduced and has no letter $z$, and it is the reduced form of $z^{-1}w$.)

By [[grp.free.universal-property]] there is a homomorphism $\psi \colon F(X') \to F(X)$ with $\psi(x) = x$ for $x \in X$ and $\psi(z) = w_0$. Its restriction to $F(X)$ is a homomorphism $F(X) \to F(X)$ fixing the basis $X$, so $\psi(u) = u$ for all $u \in F(X)$; in particular $\psi$ is onto. Put $f = \pi \circ \psi \colon F(X') \to P$, a homomorphism onto $P$, and let $K$ be its kernel, a normal subgroup of $F(X')$ ([[grp.homs.homomorphism]]).

*$M \subseteq K$.* For $r \in R$: $f(\rho(r)) = \pi(\rho(r)) = e$. And $f(z^{-1}w_0) = \pi(\psi(z)^{-1} \psi(w_0)) = \pi(w_0^{-1} w_0) = e$. So the normal subgroup $K$ contains the elements of which $M$ is the normal closure, and $M \subseteq K$.

*$K \subseteq M$.* Let $L$ be the normal closure of $z^{-1}w_0$ in $F(X')$; then $L \subseteq M$. Let $q \colon F(X') \to F(X')/L$ be the quotient map. The two homomorphisms $q$ and $q \circ \psi$ from $F(X')$ to $F(X')/L$ agree on the basis: on $x \in X$ both give $q(x)$, and on $z$ they give $q(z)$ and $q(w_0)$, which are equal because $z^{-1}w_0 \in L$. By the uniqueness in [[grp.free.universal-property]], $q = q \circ \psi$. So for every $u \in F(X')$,

$$u^{-1}\, \psi(u) \in L \subseteq M .$$

Next, $M \cap F(X)$ is a normal subgroup of $F(X)$ containing the reduced forms of the words of $R$, so it contains $N$ ([[grp.cosets.normal-closure]]); that is, $N \subseteq M$. Now let $u \in K$. Then $\pi(\psi(u)) = e$, so $\psi(u) \in N \subseteq M$, and $u = \psi(u)\,\big(u^{-1}\psi(u)\big)^{-1} \in M$.

So $K = M$. By [[grp.homs.first-isomorphism]], $f$ induces an isomorphism $\bar f \colon Q = F(X')/M \to P$ with $\bar f(\bar x^Q) = \pi(x) = \bar x^P$ and $\bar f(\bar z^Q) = \pi(w_0) = \bar w^P$. Its inverse is the isomorphism $\tau$ of statement 2. $\blacksquare$

*Uses.* [[grp.free.universal-property]], [[grp.free.maps-between-free-groups]], [[grp.cosets.normal-closure]], [[grp.homs.homomorphism]], [[grp.homs.first-isomorphism]]. Technique: [[tech.factor-through-the-quotient]].
*Packaging.* Direct; two inclusions.

**The two proofs compared.** Proof A never looks inside the groups: it uses only that homomorphisms out of a presented group are fixed by images of generators that satisfy the relators, and the same argument works wherever von Dyck's theorem does. Proof B works in the free groups and proves more than the isomorphism: it shows that $M = \lbrace u \in F(X') : \psi(u) \in N \rbrace$. So a word in $X \cup \lbrace z \rbrace$ has value $e$ in $Q$ exactly when the word obtained by substituting $w$ for $z$ has value $e$ in $P$. Proof A hides this, although it can be recovered from it (apply $\beta$). Proof B uses the first isomorphism theorem and the description of free groups by reduced words; Proof A needs neither. The ideas are different: A constructs an inverse, B computes a kernel.

<!-- unit: kind=proof id=grp.free.generator-elimination.proof-inverse-homomorphisms-for-any-relator-set of=grp.free.generator-elimination check=attacked -->
**Proof A of generator elimination: statements 1 and 3, for any set of relators.**

*Idea.* In the first group $x$ and $w$ have the same value, so a relator and its substituted form have the same value. That gives homomorphisms both ways by von Dyck's theorem, and they undo each other.

*Statement 1.* Let $P = \langle X \mid R \rangle$ and $Q = \langle X \setminus \lbrace x \rbrace \mid R^{\ast} \rangle$. One fact is used twice. Let $H$ be a group and $\varphi \colon X \to H$ a map with $\varphi(x) = w(\varphi)$ (the right side makes sense because $w$ does not involve $x$). Then for every word $r$ in $X$,

$$r(\varphi) = \big(r[x := w]\big)(\varphi) , \tag{1}$$

because the two sides are products of the same factors: where $r$ has a letter $x^{\pm 1}$, contributing $\varphi(x)^{\pm 1}$, the word $r[x := w]$ has $w^{\pm 1}$, contributing $w(\varphi)^{\pm 1}$.

*From $P$ to $Q$.* Define $\varphi \colon X \to Q$ by $\varphi(y) = \bar y^Q$ for $y \ne x$ and $\varphi(x) = \bar w^Q$. Then $\varphi(x) = w(\varphi)$, so (1) applies. For $r \in R$ with $r \ne x^{-1}w$: $r(\varphi) = (r[x := w])(\varphi)$, the value in $Q$ of a relator of $Q$, which is $e$. For $r = x^{-1}w$: $r(\varphi) = \varphi(x)^{-1}\, w(\varphi) = e$. By [[grp.free.von-dyck]] there is a homomorphism $\sigma \colon P \to Q$ with $\sigma(\bar y) = \bar y$ for $y \ne x$ and $\sigma(\bar x) = \bar w$.

*From $Q$ to $P$.* Define $\chi \colon X \setminus \lbrace x \rbrace \to P$ by $\chi(y) = \bar y^P$, and extend it to $X$ by $\chi(x) = \bar x^P$. Since $x^{-1}w$ is a relator of $P$, $\bar x^P = \bar w^P = w(\chi)$, so (1) applies to the extended map: for $r \in R$, $r \ne x^{-1}w$, the relator $r[x := w]$ of $Q$ has value $(r[x:=w])(\chi) = r(\chi) = \bar r^P = e$. By [[grp.free.von-dyck]] there is a homomorphism $\sigma' \colon Q \to P$ with $\sigma'(\bar y) = \bar y$.

*They undo each other.* $\sigma' \circ \sigma$ fixes $\bar y^P$ for $y \ne x$ and sends $\bar x^P$ to $\sigma'(\bar w^Q) = \bar w^P = \bar x^P$; so it fixes the generators of $P$ and is the identity. $\sigma \circ \sigma'$ fixes the generators $\bar y^Q$ of $Q$ and is the identity ([[grp.foundations.check-on-generators]]). So $\sigma$ is an isomorphism.

*Statement 3.* The following are equalities in the free group $F(X)$, checked by multiplying out the right sides. For $\varepsilon = 1$, $r_0 = u x v$ and $w = u^{-1}v^{-1}$:

$$x^{-1} u^{-1} v^{-1} = v\,(u x v)^{-1}\, v^{-1}, \qquad u x v = v^{-1}\,(x^{-1} u^{-1} v^{-1})^{-1}\, v .$$

For $\varepsilon = -1$, $r_0 = u x^{-1} v$ and $w = vu$:

$$x^{-1} v u = u^{-1}\,(u x^{-1} v)\, u, \qquad u x^{-1} v = u\,(x^{-1} v u)\, u^{-1} .$$

In each case $x^{-1}w$ is freely equal to a conjugate of $r_0$ or of $r_0^{-1}$, and $r_0$ to a conjugate of $x^{-1}w$ or of its inverse. By [[grp.free.consequence-of-relations]], statement 2, each is a consequence of the other alone. So the normal closure of $R$ contains $\rho(x^{-1}w)$, the normal closure of $(R \setminus \lbrace r_0 \rbrace) \cup \lbrace x^{-1}w \rbrace$ contains $\rho(r_0)$, and each of the two normal closures, containing the generators of the other, contains the other. $\blacksquare$

*Uses.* [[grp.free.von-dyck]], [[grp.foundations.check-on-generators]], [[grp.free.consequence-of-relations]]. Techniques: [[tech.define-on-generators-and-check-relations]], [[tech.mutually-inverse-homs]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.free.generator-elimination.proof-two-tietze-moves of=grp.free.generator-elimination check=attacked -->
**Proof B of generator elimination: statements 2 and 4, by Tietze moves (and statement 1 again when $R$ is finite).**

*Idea.* Substituting $w$ for $x$ in one relator changes it by a consequence of $x^{-1}w$: add the substituted relator, then remove the original. When every relator has been treated, $x$ occurs only in $x^{-1}w$, and the pair can be removed.

*Statement 2.* Let $r_1, \dots, r_m$ be the relators of $R$, other than $x^{-1}w$, in which $x$ or $x^{-1}$ occurs; $m \le \lvert R \rvert - 1$. Write $r_i^{\ast} = r_i[x := w]$. For a relator $r \ne x^{-1}w$ in which $x$ does not occur, $r[x := w] = r$. Put $R_0 = R$ and, for $i = 1, \dots, m$,

$$R_i = \big(R_{i-1} \cup \lbrace r_i^{\ast} \rbrace\big) \setminus \lbrace r_i \rbrace .$$

Every $R_i$ contains $x^{-1}w$: it is not removed, because it is none of the $r_i$. So in each group $\langle X \mid R_{i-1} \rangle$ and $\langle X \mid R_{i-1} \cup \lbrace r_i^{\ast} \rbrace \rangle$ the values of $x$ and $w$ agree, and by (1) of Proof A, applied to the map $y \mapsto \bar y$, the words $r_i$ and $r_i^{\ast}$ have the same value there.

- *Add $r_i^{\ast}$.* In $\langle X \mid R_{i-1} \rangle$ the relator $r_i$ has value $e$ (it lies in $R_{i-1}$: it is in $R$, it is not one of the removed $r_1, \dots, r_{i-1}$). So $r_i^{\ast}$ has value $e$: it is a consequence of $R_{i-1}$, and (T1) adds it.
- *Remove $r_i$.* In $\langle X \mid R_i \rangle$, where $r_i^{\ast}$ is a relator and $x^{-1}w$ is still present, $r_i$ has the same value as $r_i^{\ast}$, namely $e$. So $r_i$ is a consequence of the remaining relators $R_i$, and (T2) removes it. (The word $r_i$ involves $x$ and $r_i^{\ast}$ does not, so they are different words and $r_i \notin R_i$.)

After these at most $2m$ moves the relators are $R_m = \lbrace x^{-1}w \rbrace \cup R^{\ast}$: the words $r_i$ have been replaced by the $r_i^{\ast}$, and the relators without $x$ are their own substituted forms. Now $x$ occurs in no relator other than $x^{-1}w$, and $w$ is a word in $X \setminus \lbrace x \rbrace$, so (T4) removes $x$ and $x^{-1}w$, leaving $\langle X \setminus \lbrace x \rbrace \mid R^{\ast} \rangle$. The move isomorphisms of the moves (T1) and (T2) are identity maps, and that of (T4) sends $\bar y \mapsto \bar y$ and $\bar x \mapsto \bar w$ ([[grp.free.tietze-moves-preserve-the-group]]). The composite is $\sigma$. This proves statement 2, and statement 1 once more for finite $R$.

*Statement 4.* Three moves prepare the ground. (T3) adds the generator $x'$ with the relator $x'^{-1}x$. The word $x^{-1}x'$ is the formal inverse of that relator, hence a consequence ([[grp.free.consequence-of-relations]], statement 2 with one factor), and (T1) adds it. Then $x'^{-1}x$, the formal inverse of the relator $x^{-1}x'$, is a consequence of the remaining relators, and (T2) removes it. The presentation is now $\langle X \cup \lbrace x' \rbrace \mid R \cup \lbrace x^{-1}x' \rbrace \rangle$, and the relator $x^{-1}x'$ has the form required in the theorem, with $w = x'$, a word not involving $x$. By statement 1 (Proof A) there is an isomorphism onto $\langle (X \setminus \lbrace x \rbrace) \cup \lbrace x' \rbrace \mid \lbrace r[x := x'] : r \in R \rbrace \rangle$ sending $\bar x \mapsto \bar x'$ and fixing the other generators; composed with the three move isomorphisms, which fix every $\bar y$ with $y \in X$, it is the isomorphism claimed. If $R$ is finite, statement 2 realises it by moves. $\blacksquare$

*Uses.* [[grp.free.tietze-transformations]], [[grp.free.tietze-moves-preserve-the-group]], [[grp.free.consequence-of-relations]], equation (1) of Proof A. Technique: [[tech.change-the-presentation]].
*Packaging.* Direct; a finite sequence of moves described step by step.

**The two proofs compared.** They rest on the same observation, equation (1): where $x$ and $w$ have equal values, a word and its substituted form have equal values. Proof A turns it into two homomorphisms, exactly as Proof A of the theorem on moves did for (T3), and so covers infinitely many relators. Proof B turns it into moves, which is what Tietze's theorem needs, but it handles one relator at a time and so covers finite $R$ only. They are two packagings of one idea, not two ideas.

<!-- unit: kind=proof id=grp.free.tietze.proof-pass-through-the-union-presentation of=grp.free.tietze check=attacked -->
**Proof of Tietze's theorem.**

*Idea.* Use the isomorphism to express each set of generators through the other. Starting from the first presentation, add the second set of generators with these expressions as definitions; then every relator of the second presentation, and the expression of each first generator through the second, has become a consequence and can be added. The presentation reached contains both, and it is reached in the same way from the second presentation. Go up from one side and come down on the other.

*From 2 to 1.* The composite of the move isomorphisms ([[grp.free.tietze-moves-preserve-the-group]]) is an isomorphism.

*From 1 to 2, when $X \cap Y = \emptyset$.* Let $G = \langle X \mid R \rangle$, $H = \langle Y \mid S \rangle$ and let $\theta \colon G \to H$ be an isomorphism. The elements $\bar x$ generate $G$, so for each $y \in Y$ there is a word $u_y$ in $X$ whose value in $G$ is $\theta^{-1}(\bar y)$; likewise for each $x \in X$ there is a word $v_x$ in $Y$ whose value in $H$ is $\theta(\bar x)$. Put

$$U = \lbrace y^{-1} u_y : y \in Y \rbrace, \qquad V = \lbrace x^{-1} v_x : x \in X \rbrace .$$

*Step 1: add the generators $Y$.* Take the elements of $Y$ one at a time and apply (T3), adding $y$ with the relator $y^{-1}u_y$. This is allowed: $y$ is not among the generators present, since $X \cap Y = \emptyset$ and the elements of $Y$ are added once each, and $u_y$ is a word in $X$. After $\lvert Y \rvert$ moves the presentation is

$$P_1 = \langle X \cup Y \mid R \cup U \rangle .$$

Let $\alpha \colon G \to P_1$ be the composite of the move isomorphisms. By statement 2 of [[grp.free.tietze-moves-preserve-the-group]], $\alpha(\bar x) = \bar x$ and $\alpha^{-1}(\bar y) = \bar u_y^{\,G} = \theta^{-1}(\bar y)$. So

$$\kappa = \theta \circ \alpha^{-1} \colon P_1 \to H \quad \text{is an isomorphism with} \quad \kappa(\bar y) = \bar y, \qquad \kappa(\bar x) = \theta(\bar x) = \bar v_x^{\,H} .$$

*Step 2: add the relators $S$ and $V$.* Let $t$ be a word in $X \cup Y$. Because $\kappa$ is a homomorphism, $\kappa(\bar t)$ is the value of $t$ when each $y$ is replaced by $\bar y^H$ and each $x$ by $\bar v_x^{\,H}$. For $t = s \in S$, a word in $Y$, this is $\bar s^H = e$. For $t = x^{-1}v_x$ it is $(\bar v_x^{\,H})^{-1}\, \bar v_x^{\,H} = e$. Since $\kappa$ is injective, each word of $S \cup V$ has value $e$ in $P_1$: it is a consequence of $R \cup U$. Adding a consequence does not change the group, so the words of $S \cup V$ can be added one after another by (T1), each being a consequence of the relators present at that time. The presentation is now

$$P_2 = \langle X \cup Y \mid R \cup U \cup S \cup V \rangle ,$$

the same quotient of $F(X \cup Y)$ as $P_1$. The move isomorphisms of Step 2 are identity maps.

*Step 3: the same from the other side.* Everything in Steps 1 and 2 is symmetric: exchange $(X, R, U)$ with $(Y, S, V)$ and $\theta$ with $\theta^{-1}$; the words $v_x$ and $u_y$ were chosen so that they play each other's parts. So there is a sequence of moves from $\langle Y \mid S \rangle$, first (T3) adding each $x$ with the relator $x^{-1}v_x$, then (T1) adding the words of $R \cup U$, that ends at the same presentation $P_2$; and the composite $\beta \colon H \to P_2$ of its move isomorphisms satisfies $\beta(\bar y) = \bar y$ and $\beta^{-1}(\bar x) = \bar v_x^{\,H} = \theta(\bar x)$. Leave out the moves of this sequence that change nothing and reverse it. Each reversed move is a move ([[grp.free.tietze-transformations]], the remark on inverse pairs): the reversed sequence removes relators by (T2), then removes the generators $x \in X$ by (T4), and leads from $P_2$ to $\langle Y \mid S \rangle$ with composite move isomorphism $\beta^{-1}$.

*Step 4: join the two.* The sequence of Steps 1 and 2 followed by the reversed sequence of Step 3 leads from $\langle X \mid R \rangle$ to $\langle Y \mid S \rangle$. It has at most $\lvert Y \rvert + \lvert S \rvert + \lvert X \rvert$ moves on the way up and at most $\lvert R \rvert + \lvert Y \rvert + \lvert X \rvert$ on the way down, a finite number because the four sets are finite. Its composite move isomorphism sends $\bar x \mapsto \alpha(\bar x) = \bar x^{P_2} \mapsto \beta^{-1}(\bar x^{P_2}) = \theta(\bar x)$. It agrees with $\theta$ on the generators of $G$, so it is $\theta$.

*From 1 to 2 in general.* If $X$ and $Y$ have symbols in common, choose a set $X^{\circ}$ disjoint from $X \cup Y$ with a bijection $x \mapsto x^{\circ}$ from $X$. Rename the elements of $X$ one at a time, $x$ to $x^{\circ}$, by statement 4 of [[grp.free.generator-elimination]]: each renaming is a finite sequence of moves, since the relators are finitely many, and when $x$ is renamed the symbol $x^{\circ}$ is not among the generators present. The result is a finite presentation $\langle X^{\circ} \mid R^{\circ} \rangle$ and an isomorphism $\lambda \colon G \to \langle X^{\circ} \mid R^{\circ} \rangle$, the composite of the move isomorphisms, with $\lambda(\bar x) = \bar x^{\circ}$. Now $X^{\circ} \cap Y = \emptyset$, and the case already proved, applied to the isomorphism $\theta \circ \lambda^{-1}$, gives a finite sequence of moves from $\langle X^{\circ} \mid R^{\circ} \rangle$ to $\langle Y \mid S \rangle$ with composite $\theta \circ \lambda^{-1}$. The whole sequence has composite $\theta \circ \lambda^{-1} \circ \lambda = \theta$. $\blacksquare$

*Uses.* [[grp.free.tietze-transformations]], [[grp.free.tietze-moves-preserve-the-group]], [[grp.free.generator-elimination]] (statement 4, only when $X \cap Y \ne \emptyset$), [[grp.free.presentation-is-largest-model]] (the $\bar x$ generate), [[grp.foundations.check-on-generators]]. Technique: [[tech.change-the-presentation]].
*Packaging.* Direct and constructive, given $\theta$.

*One proof only.* The writer knows no proof of this theorem with a different idea: every proof passes through a presentation containing both. Where finiteness is used: only to make the number of moves finite. If a move were allowed to add or remove a whole set of relators or of generators at once, the same four steps would join any two presentations of isomorphic groups; this lesson does not use that form.

<!-- unit: kind=proof id=grp.free.finitely-presented-on-any-generators.proof-finitely-many-relators-used-in-the-translation of=grp.free.finitely-presented-on-any-generators check=attacked -->
**Proof of the theorem on finitely presented groups.**

*Idea.* Translate the finite presentation $\langle Y \mid S \rangle$ into the generators $X$: finitely many words in $X$ say "the relators of $S$ hold" and "each $x$ is the right word in the $y$". Each is a consequence of $R$, and each uses only finitely many relators of $R$. Those relators are enough to rebuild the isomorphism.

Let $\theta \colon \langle Y \mid S \rangle \to G$ be an isomorphism, with $Y$ and $S$ finite. For each $y \in Y$ choose a word $u_y$ in $X$ whose value in $G$ is $\theta(\bar y)$, and for each $x \in X$ choose a word $v_x$ in $Y$ with $\theta(\bar v_x) = \bar x$; both exist because the $\bar x$ generate $G$ and the $\bar y$ generate $\langle Y \mid S \rangle$. For a word $t$ in $Y$ write $t[u]$ for the word in $X$ obtained by replacing each letter $y$ by $u_y$ and each $y^{-1}$ by $u_y^{-1}$. Since $\theta$ is a homomorphism,

$$\text{the value of } t[u] \text{ in } G \text{ is } \theta(\bar t) . \tag{2}$$

Consider the finite set of words in $X$

$$T_0 = \lbrace s[u] : s \in S \rbrace \cup \lbrace x^{-1}\, v_x[u] : x \in X \rbrace .$$

By (2), $s[u]$ has value $\theta(\bar s) = e$ in $G$, and $x^{-1} v_x[u]$ has value $\bar x^{-1}\, \theta(\bar v_x) = e$. So every word of $T_0$ is a consequence of $R$. By statement 2 of [[grp.free.consequence-of-relations]], the reduced form of each $t \in T_0$ is the reduced form of a product of finitely many conjugates of relators of $R$ and their inverses. Let $R_0$ be the set of the relators that occur in these products, for all $t \in T_0$. It is finite, because $T_0$ is finite and each product has finitely many factors; here the finiteness of $X$, $Y$ and $S$ is used. By the same statement 2, read for the presentation $\langle X \mid R_0 \rangle$, every word of $T_0$ is a consequence of $R_0$.

Let $G_0 = \langle X \mid R_0 \rangle$.

- Since $R_0 \subseteq R$, the relators of $G_0$ have value $e$ in $G$, and [[grp.free.von-dyck]] gives a homomorphism $q \colon G_0 \to G$ with $q(\bar x) = \bar x$; it sends the value of a word in $G_0$ to its value in $G$.
- Define $\varphi \colon Y \to G_0$ by $\varphi(y) = \bar u_y^{\,G_0}$. For $s \in S$, $s(\varphi)$ is the value of $s[u]$ in $G_0$, which is $e$ because $s[u] \in T_0$. By [[grp.free.von-dyck]] there is a homomorphism $\phi \colon \langle Y \mid S \rangle \to G_0$ with $\phi(\bar y) = \bar u_y^{\,G_0}$, and $\phi(\bar t)$ is the value of $t[u]$ in $G_0$ for every word $t$ in $Y$.
- $q \circ \phi = \theta$: on a generator, $q(\phi(\bar y)) = q(\bar u_y^{\,G_0}) = \bar u_y^{\,G} = \theta(\bar y)$.
- $\phi$ is onto: $\phi(\bar v_x)$ is the value of $v_x[u]$ in $G_0$, and that is $\bar x^{G_0}$, because $x^{-1} v_x[u] \in T_0$ is a consequence of $R_0$. So the image of $\phi$ contains the generators of $G_0$.
- $q$ is injective: let $g \in G_0$ with $q(g) = e$. Write $g = \phi(h)$. Then $\theta(h) = q(\phi(h)) = e$, so $h = e$ because $\theta$ is injective, and $g = \phi(e) = e$.

Now let $r \in R$. Then $q(\bar r^{G_0}) = \bar r^{G} = e$, so $\bar r^{G_0} = e$ by injectivity: $r$ is a consequence of $R_0$. $\blacksquare$

*Uses.* [[grp.free.consequence-of-relations]] (statement 2), [[grp.free.von-dyck]], [[grp.free.presentation-is-largest-model]]. Technique: [[tech.define-on-generators-and-check-relations]].
*Packaging.* Direct.

*What the proof needed.* Not an abstract isomorphism $\langle X \mid R_0 \rangle \cong \langle X \mid R \rangle$ but injectivity of the natural map $q$; an abstract isomorphism would not show that the remaining relators are consequences ([[x.grp.free.tietze.05]], part (c)). No second proof with a different idea is given; the argument is the "way up" of the proof of Tietze's theorem, stopped when the finitely many words of $T_0$ have been found.

<!-- unit: kind=proof id=grp.free.trefoil-two-presentations.proof-substitute-and-eliminate of=grp.free.trefoil-two-presentations check=attacked,script -->
**Proof A of statement 1 of the theorem on $B$ and $T$ (Tietze moves).**

*Idea.* Add the names $a = xyx$ and $b = xy$; derive $a^2 = b^3$ and the expressions of $x$ and $y$; eliminate $x$ and $y$; see that the old relation has become a consequence of the new one.

Write $\beta_0$ for the relator $xyx\,y^{-1}x^{-1}y^{-1}$ of $B$. The moves, with the relators listed as relations:

| Step | Move | Presentation after the move |
|---|---|---|
| 0 | start | $\langle x, y \mid xyx = yxy \rangle$ |
| 1 | (T3), twice | $\langle x, y, a, b \mid xyx = yxy,\ a = xyx,\ b = xy \rangle$ |
| 2 | (T1) | add $a^2 = b^3$ |
| 3 | (T1), twice | add $x = b^{-1}a$ and $y = a^{-1}b^2$ |
| 4 | eliminate $x$, then $y$ | $\langle a, b \mid a b^{-3} a,\ a^2 b^{-3} \rangle$ |
| 5 | (T2) | $\langle a, b \mid a^2 b^{-3} \rangle$ |

*Step 1.* The relators added are $a^{-1}xyx$ and $b^{-1}xy$; $a$ and $b$ are new symbols and $xyx$, $xy$ are words in the generators present.

*Step 2.* In the group of step 1, $a = xyx$ and $b = xy$, so $a^2 = (xyx)(xyx) = (xyx)(yxy) = (xy)^3 = b^3$, the second equality by the relation $xyx = yxy$. So $a^2 b^{-3}$ is a consequence.

*Step 3.* In the same group $b^{-1}a = (xy)^{-1}(xyx) = x$ and $a^{-1}b^2 = (xyx)^{-1}(xy)(xy) = y$; these two hold already in the free group once $a$ and $b$ are replaced by their definitions. So $x^{-1}b^{-1}a$ and $y^{-1}a^{-1}b^2$ are consequences.

*Step 4.* The relator $x^{-1}(b^{-1}a)$ has the form required in [[grp.free.generator-elimination]], with $w = b^{-1}a$ not involving $x$. Eliminating $x$ replaces $x$ by $b^{-1}a$ in the five other relators. Then $y^{-1}(a^{-1}b^2)$ is still a relator, with $w = a^{-1}b^2$ not involving $y$, and eliminating $y$ replaces $y$ by $a^{-1}b^2$. After both substitutions, and reduction, the relators are:

- from $\beta_0$: the reduced form of $(b^{-1}a)(a^{-1}b^2)(b^{-1}a)(a^{-1}b^2)^{-1}(b^{-1}a)^{-1}(a^{-1}b^2)^{-1}$. The first three factors reduce to $b^{-1}\,b^2\,b^{-1} a = a$, and the last three are $b^{-2}a \cdot a^{-1}b \cdot b^{-2}a$, which reduces to $b^{-3}a$. So this relator is $a\, b^{-3} a$.
- from $a^{-1}xyx$: $a^{-1}$ followed by the first three factors above, which reduce to $a$; the reduced form is $\epsilon$, and the relator is deleted.
- from $b^{-1}xy$: $b^{-1}(b^{-1}a)(a^{-1}b^2)$, which reduces to $\epsilon$; deleted.
- $a^2 b^{-3}$, unchanged.

*Step 5.* $a\,b^{-3}a = a^{-1}(a^2 b^{-3})\,a$ in the free group, a conjugate of the other relator, hence a consequence of it ([[grp.free.consequence-of-relations]], statement 2); (T2) removes it.

Each step is a finite sequence of Tietze moves (for step 4 by statement 2 of [[grp.free.generator-elimination]]), so the presentation of $T$ is obtained from that of $B$ by Tietze moves. The composite move isomorphism $\theta$: steps 1, 2, 3 and 5 fix the generators present; eliminating $x$ sends $\bar x \mapsto \bar b^{-1}\bar a$; eliminating $y$ sends $\bar y \mapsto \bar a^{-1}\bar b^2$. And $\theta^{-1}$ sends $\bar a$ and $\bar b$ to the elements they named in step 1, $\bar x\bar y\bar x$ and $\bar x \bar y$. $\blacksquare$

*Uses.* [[grp.free.tietze-moves-preserve-the-group]], [[grp.free.generator-elimination]], [[grp.free.consequence-of-relations]]. Technique: [[tech.change-the-presentation]].
*Packaging.* Direct; a sequence of moves.

<!-- unit: kind=proof id=grp.free.trefoil-two-presentations.proof-mutually-inverse-homomorphisms of=grp.free.trefoil-two-presentations check=attacked,script -->
**Proof B of statement 1 (two homomorphisms that undo each other).**

*Idea.* The substitutions of the pair define homomorphisms in both directions by von Dyck's theorem, and the composites fix the generators.

*From $B$ to $T$.* Put $\varphi(x) = \bar b^{-1}\bar a$ and $\varphi(y) = \bar a^{-1}\bar b^2$ in $T$, where $\bar a^2 = \bar b^3$. Then $\varphi(x)\varphi(y) = \bar b^{-1}\bar a\,\bar a^{-1}\bar b^2 = \bar b$, so $\varphi(x)\varphi(y)\varphi(x) = \bar b\,\bar b^{-1}\bar a = \bar a$ and $\varphi(y)\varphi(x)\varphi(y) = \bar a^{-1}\bar b^2\,\bar b = \bar a^{-1}\bar b^3 = \bar a^{-1}\bar a^2 = \bar a$. The relator $xyx(yxy)^{-1}$ has value $\bar a\,\bar a^{-1} = e$, so by [[grp.free.von-dyck]] there is a homomorphism $\theta \colon B \to T$ with $\theta(\bar x) = \bar b^{-1}\bar a$, $\theta(\bar y) = \bar a^{-1}\bar b^2$.

*From $T$ to $B$.* Put $\chi(a) = \bar x\bar y\bar x$ and $\chi(b) = \bar x \bar y$ in $B$. Then $\chi(a)^2 = (\bar x\bar y\bar x)(\bar x\bar y\bar x) = (\bar x\bar y\bar x)(\bar y\bar x\bar y) = (\bar x\bar y)^3 = \chi(b)^3$, by the relation of $B$. The relator $a^2b^{-3}$ has value $e$, and there is a homomorphism $\eta \colon T \to B$ with $\eta(\bar a) = \bar x\bar y\bar x$, $\eta(\bar b) = \bar x\bar y$.

*The composites.* $\eta\theta(\bar x) = (\bar x \bar y)^{-1}(\bar x\bar y\bar x) = \bar x$ and $\eta\theta(\bar y) = (\bar x\bar y\bar x)^{-1}(\bar x \bar y)^2 = \bar y$. $\theta\eta(\bar b) = \theta(\bar x)\theta(\bar y) = \bar b$ and $\theta\eta(\bar a) = \theta(\bar x)\theta(\bar y)\theta(\bar x) = \bar a$, both computed above. Both composites fix the generators, so they are identity maps ([[grp.foundations.check-on-generators]]), and $\theta$ is an isomorphism with inverse $\eta$. That the presentations are then joined by moves follows from [[grp.free.tietze]]. $\blacksquare$

*Uses.* [[grp.free.von-dyck]], [[grp.foundations.check-on-generators]]; for the last sentence, [[grp.free.tietze]]. Techniques: [[tech.define-on-generators-and-check-relations]], [[tech.mutually-inverse-homs]].
*Packaging.* Direct.

**The two proofs compared.** They make the same four computations: $a^2 = b^3$ from the braid relation, the braid relation from $a^2 = b^3$, and the two recoveries of the generators. Proof A files them as moves, and its table is what the proof of Tietze's theorem produces from the isomorphism of Proof B, tidied. Proof B is shorter and needs no bookkeeping. Proof A is the one to imitate when the second presentation is not known in advance: one adds names for promising words and watches what the relations become. As with generator elimination, this is one idea in two packagings.

<!-- unit: kind=proof id=grp.free.trefoil-two-presentations.proof-models-in-z-and-s3 of=grp.free.trefoil-two-presentations check=attacked,script -->
**Proof of statements 2, 3 and 4.**

*Idea.* Each property is shown by a homomorphism to a group where it can be computed; the largest abelian quotient is found by simplifying its presentation.

*Statement 2.* In $\mathbb{Z}$, written additively, the assignment $x, y \mapsto 1$ gives the two sides of $xyx = yxy$ the value $3$. By [[grp.free.von-dyck]] there is a homomorphism $p \colon B \to \mathbb{Z}$ with $p(\bar x) = p(\bar y) = 1$; it is onto, so $B$ is infinite. Since $\theta^{-1}(\bar a) = \bar x \bar y \bar x$ and $\theta^{-1}(\bar b) = \bar x \bar y$, the map $p \circ \theta^{-1}$ on $T$ sends $\bar a \mapsto 3$ and $\bar b \mapsto 2$.

*Statement 3.* In $S_3$ put $\xi = (1\,2)$ and $\eta = (2\,3)$. Composing right to left, $\eta\xi = (1\,3\,2)$ and $\xi\eta = (1\,2\,3)$, so $\xi\eta\xi = (1\,2)(1\,3\,2) = (1\,3)$ and $\eta\xi\eta = (2\,3)(1\,2\,3) = (1\,3)$. The relator holds, so there is a homomorphism $B \to S_3$ with $\bar x \mapsto \xi$, $\bar y \mapsto \eta$. Its image contains two transpositions, so its order is divisible by $2$ and it contains the $3$-cycle $\xi\eta$; the image is $S_3$. As $\xi\eta \ne \eta\xi$, the images of $\bar x$ and $\bar y$ do not commute, so $\bar x$ and $\bar y$ do not commute. On $T$ the map sends $\bar a \mapsto \xi\eta\xi = (1\,3)$ and $\bar b \mapsto \xi\eta = (1\,2\,3)$.

*Statement 4.* By statement 3 of [[grp.free.homs-out-of-a-presentation]], $B/B'$ is isomorphic to

$$A = \langle x, y \mid xyx\,y^{-1}x^{-1}y^{-1},\ xyx^{-1}y^{-1} \rangle ,$$

by $\bar x B' \mapsto \bar x$, $\bar y B' \mapsto \bar y$. In $A$ the generators commute, so the first relator has the value $\bar x^{\,1+1-1}\,\bar y^{\,1-1-1} = \bar x \bar y^{-1}$. Hence $xy^{-1}$ is a consequence, and (T1) adds it. In $\langle x, y \mid xy^{-1} \rangle$ the two generators have the same value, so the first relator has the value $\bar x^3 \bar x^{-3} = e$ and the commutator has the value $e$: both old relators are consequences of $xy^{-1}$ alone, and two moves (T2) remove them. In the relator $xy^{-1}$ the generator $x$ occurs once; by statement 3 of [[grp.free.generator-elimination]] (with $u = \epsilon$, $v = y^{-1}$, $w = y$) it can be eliminated, and no relator is left: $A \cong \langle y \mid\ \rangle$, by $\bar x, \bar y \mapsto \bar y$. And $\langle y \mid\ \rangle \cong \mathbb{Z}$ by $\bar y \mapsto 1$ ([[grp.free.cyclic-and-abelian-presentations]], statement 2). The composite $B \to B/B' \to A \to \mathbb{Z}$ sends $\bar x$ and $\bar y$ to $1$: it is $p$. $\blacksquare$

*Uses.* [[grp.free.von-dyck]], [[grp.zoo.s3]], [[grp.free.homs-out-of-a-presentation]], [[grp.free.generator-elimination]], [[grp.free.cyclic-and-abelian-presentations]]. Techniques: [[tech.detect-in-a-concrete-model]], [[tech.abelianise]], [[tech.change-the-presentation]].
*Packaging.* Direct.

<!-- unit: kind=proof id=grp.free.invariants-from-presentations.proof-count-solutions-of-the-relators of=grp.free.invariants-from-presentations check=attacked -->
**Proof of the theorem on invariants.**

*Idea.* An isomorphism carries homomorphisms to homomorphisms and commutators to commutators. For a presented group the homomorphisms are the solutions of the relators, and into $C_p$ the relators become linear equations over a field.

*Statement 1.* The map $f \mapsto f \circ \theta$ has the inverse $g \mapsto g \circ \theta^{-1}$, so it is a bijection. Since $\theta$ is onto, $f \circ \theta$ and $f$ have the same image; so one is onto $H$ exactly when the other is. For the derived subgroups ([[grp.solvable.derived-subgroup]]): $\theta(ghg^{-1}h^{-1}) = \theta(g)\theta(h)\theta(g)^{-1}\theta(h)^{-1}$, so $\theta$ maps the set of commutators of $G_1$ into the set of commutators of $G_2$; and onto it, since a commutator of $u, v \in G_2$ is the image of the commutator of $\theta^{-1}(u)$, $\theta^{-1}(v)$. The image under a homomorphism of the subgroup generated by a set is the subgroup generated by the image of the set, so $\theta(G_1') = G_2'$. The homomorphism $G_1 \to G_2 \to G_2/G_2'$ is onto with kernel $\theta^{-1}(G_2') = G_1'$, and [[grp.homs.first-isomorphism]] gives $G_1/G_1' \cong G_2/G_2'$.

*Statement 2.* This is statements 1 and 3 of [[grp.free.homs-out-of-a-presentation]]. The search is finite because $X$, $R$ and $H$ are.

*Statement 3.* Write $C_p$ additively as $\mathbb{Z}/p = \mathbb{F}_p$. A map $\varphi$ from the generators to $\mathbb{F}_p$ is a vector $c = (c_1, \dots, c_k)$, $c_i = \varphi(x_i)$. By statement 2 of [[grp.free.homs-out-of-a-presentation]], $\varphi$ is a solution exactly when $\sum_i \varepsilon_i(r)\, c_i = 0$ in $\mathbb{F}_p$ for every $r \in R$, that is, when $c$ is orthogonal to every row of $E_p$. The set of such $c$ is the solution space of a homogeneous linear system over the field $\mathbb{F}_p$; its dimension is $k$ minus the dimension of the row space of $E_p$, which is $\operatorname{rank}(E_p)$ (if $R$ is infinite there are infinitely many rows, but they span a subspace of $\mathbb{F}_p^k$ and finitely many of them span it). A vector space of dimension $d$ over $\mathbb{F}_p$ has $p^d$ elements. By statement 1 of the same theorem the solutions correspond to the homomorphisms. $\blacksquare$

*Uses.* [[grp.free.homs-out-of-a-presentation]], [[grp.solvable.derived-subgroup]], [[grp.homs.first-isomorphism]]; the rank theorem of linear algebra over a field. Techniques: [[tech.distinguish-by-an-invariant]], [[tech.do-linear-algebra-over-fp]].
*Packaging.* Direct.

## Examples and false neighbours

<!-- unit: kind=example id=grp.free.eg-c2-times-c3-to-c6 check=attacked,script -->
**Example (from $\langle a, b \mid a^2, b^3, aba^{-1}b^{-1} \rangle$ to $\langle c \mid c^6 \rangle$, move by move).** This is Case 2 of the pair. All eight presentations below have order $6$ (the script recomputes each).

1. Start: $\langle a, b \mid a^2,\ b^3,\ aba^{-1}b^{-1} \rangle$.
2. (T3): add $c$ with the relator $c^{-1}ab$.
3. (T1): add $a^{-1}c^3$. It is a consequence: $c = ab$ and $ab = ba$ give $c^3 = a^3b^3 = a \cdot a^2 \cdot b^3 = a$.
4. (T1): add $b^{-1}c^4$: $c^4 = a^4 b^4 = (a^2)^2\, b^3\, b = b$.
5. (T1): add $c^6$: $c^6 = (a^2)^3 (b^3)^2 = e$. The presentation is now $\langle a, b, c \mid a^2,\ b^3,\ aba^{-1}b^{-1},\ c^{-1}ab,\ a^{-1}c^3,\ b^{-1}c^4,\ c^6 \rangle$.
6. Eliminate $a$ by the relator $a^{-1}c^3$ ([[grp.free.generator-elimination]]), replacing $a$ by $c^3$ in the other six relators and reducing: $a^2 \to c^6$; $b^3 \to b^3$; $aba^{-1}b^{-1} \to c^3 b c^{-3} b^{-1}$; $c^{-1}ab \to c^2 b$; $b^{-1}c^4$ and $c^6$ unchanged. Result: $\langle b, c \mid c^6,\ b^3,\ c^3bc^{-3}b^{-1},\ c^2b,\ b^{-1}c^4 \rangle$.
7. Eliminate $b$ by the relator $b^{-1}c^4$, replacing $b$ by $c^4$: $b^3 \to c^{12}$; $c^3bc^{-3}b^{-1} \to c^3c^4c^{-3}c^{-4}$, whose reduced form is $\epsilon$; $c^2 b \to c^6$. Result: $\langle c \mid c^6,\ c^{12} \rangle$.
8. (T2): remove $c^{12} = (c^6)^2$, a consequence of $c^6$. Result: $\langle c \mid c^6 \rangle$.

The composite move isomorphism sends $\bar a \mapsto \bar c^3$ and $\bar b \mapsto \bar c^4 = \bar c^{-2}$, and its inverse sends $\bar c \mapsto \bar a \bar b$. Counting single moves: $1 + 3$ in steps 2 to 5; in step 6, two moves for each of the three relators that involve $a$ ($a^2$, the commutator, $c^{-1}ab$), and one (T4), so seven, of which the (T1) for $a^2$ changes nothing because $c^6$ is already present; in step 7, two moves each for $b^3$ and the commutator, one (T2) for $c^2b$ because its substituted form $c^6$ is present, one (T4), and one (T2) for the empty relator; and one in step 8.

<!-- unit: kind=example id=grp.free.eg-dihedral-and-quaternion-by-moves check=attacked,script -->
**Example (the two presentations of $D_n$, and two of $Q_8$, joined by moves).**

*$D_n$.* Join $\langle r, s \mid r^n,\ s^2,\ srsr \rangle$ to $\langle u, v \mid u^2,\ v^2,\ (uv)^n \rangle$ ([[grp.free.dihedral-presentation]]), $n \ge 1$.

1. (T3), twice: add $u$ with $u^{-1}s$ and $v$ with $v^{-1}sr$. So $u = s$ and $v = sr$.
2. (T1), five times: add $u^2$ (it is $s^2$), $v^2$ (it is $(sr)^2 = srsr$), $(uv)^n$ (since $uv = s\,sr = r$, it is $r^n$), $r^{-1}uv$ and $s^{-1}u$.
3. (T2), twice: remove $u^{-1}s$, the formal inverse of the relator $s^{-1}u$; and remove $v^{-1}sr$, a consequence of the rest: from $s = u$, $r = uv$ and $u^2 = e$, $sr = u\,uv = v$.
4. Eliminate $r$ by $r^{-1}uv$ and $s$ by $s^{-1}u$. The old relators $r^n$, $s^2$, $srsr$ become $(uv)^n$, $u^2$ and $u\,uv\,u\,uv = uuvuuv$.
5. (T2): remove $uuvuuv$, which is $u^2 \cdot v u^2 v^{-1} \cdot v^2$ in the free group, a product of conjugates of the relators $u^2$ and $v^2$. Result: $\langle u, v \mid u^2,\ v^2,\ (uv)^n \rangle$.

The composite sends $\bar r \mapsto \bar u \bar v$, $\bar s \mapsto \bar u$, the isomorphism named after [[grp.free.dihedral-presentation]]. The proof by mutually inverse homomorphisms given there (its Proof B) makes the same computations.

*$Q_8$, same generators.* $\langle a, b \mid a^4,\ a^2b^{-2},\ bab^{-1}a \rangle$ and $\langle a, b \mid a^2b^{-2},\ b^2(ab)^{-2} \rangle$ ([[grp.free.quaternion-presentation]]) have the same generators, so only (T1) and (T2) are needed: the two sets of relators have the same normal closure. From the first set: $a^2 = b^2$ and $bab^{-1} = a^{-1}$ give $(ab)^2 = a\,(bab^{-1})\,b^2 = a\,a^{-1}\,b^2 = b^2$; so $b^2(ab)^{-2}$ is a consequence, and (T1) adds it. From the second set, $a^2 = b^2 = abab$: cancelling $b$ on the right in $b^2 = abab$ gives $b = aba$, so $bab^{-1} = a^{-1}$; and $a^2 = b^2$ commutes with $b$, so $a^2 = b a^2 b^{-1} = (bab^{-1})^2 = a^{-2}$ and $a^4 = e$. So $bab^{-1}a$ and $a^4$ are consequences of $\lbrace a^2b^{-2},\ b^2(ab)^{-2} \rbrace$, and two moves (T2) remove them. Three moves in all.

<!-- unit: kind=example id=grp.free.eg-three-generators-to-q8 check=attacked,script -->
**Example ($\langle a, b, c \mid ab = c,\ bc = a,\ ca = b \rangle$ is $Q_8$).** The relators are $abc^{-1}$, $bca^{-1}$, $cab^{-1}$: each generator is the product of the two before it, cyclically.

1. In $abc^{-1}$ the generator $c$ occurs once. By statement 3 of [[grp.free.generator-elimination]] (with $u = ab$, $v = \epsilon$, $\varepsilon = -1$, so $w = vu = ab$) it can be eliminated: replace $c$ by $ab$ in the other two relators. $bca^{-1} \to b\,ab\,a^{-1}$ and $cab^{-1} \to ab\,a\,b^{-1}$. Result:

$$\langle a, b \mid bab = a,\ aba = b \rangle .$$

2. This is the presentation of [[x.grp.free.von-dyck.14]] (with $x = a$, $y = b$), shown there to be isomorphic to $\langle a, b \mid a^4, a^2b^{-2}, bab^{-1}a \rangle \cong Q_8$ by an isomorphism fixing the generators. In the language of this lesson that proof consists of moves (T1) and (T2) only: from $aba = b$ and $bab = a$ one derives $a^2 = a\,(bab) = (aba)\,b = b^2$, then $bab^{-1} = a^{-1}$ (from $aba = b$), then $a^4 = e$ as in the previous example; these three relators are added. Conversely, from $a^2 = b^2$ and $ba = a^{-1}b$: $aba = a\,a^{-1}b = b$ and $bab = a^{-1}b^2 = a^{-1}a^2 = a$; so the two old relators are consequences of the three new ones and are removed.

So the group has order $8$, and it is $Q_8$ with $\bar a \mapsto A$, $\bar b \mapsto B$, $\bar c \mapsto AB$ in the notation of [[grp.free.quaternion-presentation]]. The same pattern with four generators gives a cyclic group ([[x.grp.free.tietze.08]]).

<!-- unit: kind=example id=grp.free.eg-telling-apart-by-counting check=attacked,script -->
**Example (telling $\langle a, b \mid a^2, b^2 \rangle$ from $\langle a, b \mid a^2, b^3 \rangle$).** Both groups are infinite, generated by two elements of finite order, and no sequence of moves suggests itself. Count homomorphisms instead ([[grp.free.invariants-from-presentations]]). A homomorphism to $C_2$ or to $C_3$ is a pair of images of $a$ and $b$ satisfying the two relators.

| Target | $\langle a, b \mid a^2, b^2 \rangle$ | $\langle a, b \mid a^2, b^3 \rangle$ |
|---|---|---|
| $C_2$ | $a$, $b$ arbitrary: $4$ | $a$ arbitrary, $b^3 = e$ forces $b = e$: $2$ |
| $C_3$ | $a^2 = e$ and $b^2 = e$ force $a = b = e$: $1$ | $a = e$, $b$ arbitrary: $3$ |

The counts differ, so the groups are not isomorphic. By statement 3 of [[grp.free.invariants-from-presentations]] the same numbers come from ranks: the exponent-sum matrices are $\begin{pmatrix} 2 & 0 \\ 0 & 2 \end{pmatrix}$ and $\begin{pmatrix} 2 & 0 \\ 0 & 3 \end{pmatrix}$; modulo $2$ their ranks are $0$ and $1$, giving $2^2$ and $2^1$; modulo $3$ their ranks are $2$ and $1$, giving $3^0$ and $3^1$.

<!-- unit: kind=example id=grp.free.eg-a-trivial-group-in-disguise check=attacked,script -->
**Non-example (a presentation that no single obvious move simplifies).** Let $P = \langle a, b \mid aba^{-1} = b^2,\ bab^{-1} = a^2 \rangle$, with relators $r_1 = aba^{-1}b^{-2}$ and $r_2 = bab^{-1}a^{-2}$. Each generator occurs at least twice in each relator, so no generator can be eliminated; neither relator is a consequence of the other, since each one alone presents an infinite group ([[x.grp.free.presentations.05]], part (b), and the same with the letters exchanged), while the two together present a trivial one; and counting homomorphisms to abelian groups shows only that $P$ has no abelian quotient other than the trivial one (the exponent sums give $b = 0$ and $a = 0$). Yet $P$ is trivial ([[x.grp.free.presentations.05]], part (a)). As moves:

1. (T1): add the relator $ba$. It is a consequence: $r_1$ says $aba^{-1}b^{-1} = b$ and $r_2$ says $bab^{-1}a^{-1} = a$; the two left sides are inverse to each other, so $b = a^{-1}$. As a product of conjugates, in the free group, $ba = \big(b\, r_2^{-1}\, b^{-1}\big)\, r_1^{-1}$.
2. In $ba$ the generator $a$ occurs once: $a = b^{-1}$ (statement 3 of [[grp.free.generator-elimination]]). Eliminate $a$: $r_1 \to b^{-1}\,b\,b\,b^{-2}$, with reduced form $b^{-1}$, and $r_2 \to b\,b^{-1}\,b^{-1}\,b^{2}$, with reduced form $b$. Result: $\langle b \mid b^{-1},\ b \rangle$.
3. (T2): remove $b^{-1}$, the inverse of the other relator. In the relator $b$ the generator $b$ occurs once, with $u = v = \epsilon$ and $w = \epsilon$: eliminate it. Result: $\langle\ \mid\ \rangle$, the presentation with no generators, of the trivial group.

The derivation is short once found. What the presentation does not offer is any sign of where to start: the move that unlocks it, step 1, *adds* a relator before anything can be removed. This is the general situation. Tietze's theorem promises a sequence of moves whenever two finite presentations give isomorphic groups, but the sequence may have to make the presentation longer before it gets shorter, and the relator lengths introduced by the proof have no stated bound. A second presentation of the trivial group, in which the first step is harder to see, is [[x.grp.free.tietze.11]].

<!-- unit: kind=false-statement id=grp.free.false-deficiency-is-an-invariant check=attacked,script -->
**False: "the number of generators minus the number of relators is the same for all finite presentations of a group."**

*Why it is tempting.* A vector space has a dimension, a free group has a rank, and "generators minus relations" looks like the same kind of count; the moves (T3) and (T4) do leave it unchanged.

*Witness.* $\langle a \mid a^2 \rangle$ and $\langle a \mid a^2, a^4 \rangle$ both present $C_2$, since $a^4 = (a^2)^2$ is a consequence of $a^2$. The deficiencies are $0$ and $-1$.

*Where the argument fails.* At the moves (T1) and (T2): adding a consequence changes the count of relators and not the group. Only the direction of the failure is free: redundant relators can always be added, so the deficiency can be made as negative as one likes, but it cannot be raised at will. For instance a finite group has no presentation of positive deficiency ([[grp.free.positive-deficiency-infinite]]).

<!-- unit: kind=false-statement id=grp.free.false-remove-all-redundant-relators-at-once check=attacked,script -->
**False: "if each of several relators is a consequence of the other relators, they may all be removed together."**

*Why it is tempting.* Each removal, taken alone, is a move (T2), and the group does not change under moves.

*Witness.* $\langle a \mid a^2,\ a^{-2} \rangle$ is $C_2$. Each relator is a consequence of the other (it is its formal inverse). Removing both gives $\langle a \mid\ \rangle \cong \mathbb{Z}$.

*Where the argument fails.* (T2) requires the relator to be a consequence of the relators that remain *at the time it is removed*. After $a^{-2}$ has been removed, $a^2$ is the only relator, and it is not a consequence of the empty set: in $\langle a \mid\ \rangle \cong \mathbb{Z}$ it has the value $2 \ne 0$. The second removal is not a move. Exercise 9 hides the same mistake in a longer argument.

<!-- unit: kind=false-statement id=grp.free.false-infinitely-many-relators-means-not-finitely-presented check=attacked,script -->
**False: "a group given by infinitely many relators on finitely many generators is not finitely presented."**

*Why it is tempting.* "Finitely presented" sounds like a property of the presentation one is looking at.

*Witness.* $\langle a \mid a^2, a^4, a^6, \dots \rangle$. Every relator $a^{2k} = (a^2)^k$ is a consequence of $a^2$, so the normal closure of all of them is that of $a^2$, and the group is $\langle a \mid a^2 \rangle \cong C_2$.

*Where the argument fails.* Finitely presented means that *some* presentation is finite. What is true is [[grp.free.finitely-presented-on-any-generators]]: if the group is finitely presented and the generators are finitely many, then finitely many of the given relators imply the rest, as $a^2$ does here. To prove that a group is not finitely presented one must show that no finite subset of the relators implies the rest.

<!-- unit: kind=false-statement id=grp.free.false-abelianisation-z-means-infinite-cyclic check=attacked,script -->
**False: "a group whose largest abelian quotient is $\mathbb{Z}$ is infinite cyclic."**

*Why it is tempting.* For an abelian group it is true, the largest abelian quotient being the group itself; and the count of homomorphisms to every $C_p$ is the same as for $\mathbb{Z}$.

*Witness.* $T = \langle a, b \mid a^2 = b^3 \rangle$. Its largest abelian quotient is $\mathbb{Z}$ ([[grp.free.trefoil-two-presentations]], statement 4, carried over by $\theta$). But $a \mapsto (1\,2)$, $b \mapsto (1\,2\,3)$ in $S_3$ satisfies the relator, both sides being $e$, so $T$ maps onto the non-abelian group $S_3$ and is not abelian.

*Where the argument fails.* The largest abelian quotient sees only $G/G'$ and forgets $G'$ entirely. Two groups with different largest abelian quotients are different; two groups with the same one may or may not be.

<!-- unit: kind=false-statement id=grp.free.false-any-generator-in-a-relator-can-be-eliminated check=attacked,script -->
**False: "a generator that occurs in a relator can be eliminated by solving the relator for it."**

*Why it is tempting.* In [[grp.free.eg-three-generators-to-q8]] and in the pair, every relation used for an elimination was first solved for one generator; it looks as if any relation can be.

*Witness.* $T = \langle a, b \mid a^2 b^{-3} \rangle$. If $a$ could be eliminated, $T$ would be generated by $\bar b$ alone, hence cyclic and abelian. It is not abelian (previous unit). The same holds for $b$.

*Where the argument fails.* Solving $a^2 = b^3$ for $a$ would need a square root of $b^3$ expressed as a word in $b$, and there is none: the hypothesis of statement 3 of [[grp.free.generator-elimination]] is that the generator occurs *exactly once* in the relator, and here $a$ occurs twice. With a second relator things can change: in $\langle a, b \mid a^2b^{-3},\ aba^{-1}b^{-1} \rangle$ the element $ab^{-1}$ generates ([[x.grp.free.tietze.03]]), but to see it one must first add a new generator.

<!-- unit: kind=false-statement id=grp.free.false-a-defined-generator-can-always-be-removed check=attacked,script -->
**False: "if $z^{-1}w$ is a relator, the generator $z$ and this relator may be struck out."**

*Why it is tempting.* The relator says $z = w$, so $z$ looks superfluous; the conditions on $w$ and on the other relators in (T4) are easy to overlook.

*Witness 1 ($w$ involves $z$).* $\langle z \mid z^{-1}z^3 \rangle$: the relator reduces to $z^2$, and the group is $C_2$. Striking out $z$ and the relator leaves $\langle\ \mid\ \rangle$, the trivial group.

*Witness 2 ($z$ occurs in another relator).* $\langle a, z \mid z^{-1}a,\ z^2 \rangle$ is $C_2$: eliminating $z$ correctly, by [[grp.free.generator-elimination]], turns $z^2$ into $a^2$ and gives $\langle a \mid a^2 \rangle$. Striking out $z$ and $z^{-1}a$ leaves the word $z^2$, which is no longer a word in the generators; dropping it too gives $\langle a \mid\ \rangle \cong \mathbb{Z}$.

*Witness 3, for (T3) ($w$ involves the new generator).* Adding to $\langle\ \mid\ \rangle$ a generator $z$ with the "definition" $z^{-1}z$ gives $\langle z \mid z^{-1}z \rangle = \langle z \mid\ \rangle \cong \mathbb{Z}$, not the trivial group.

*Where the argument fails.* (T4) is the reverse of (T3), and (T3) adds a symbol that is new, defined by a word in the old generators, to relators that are words in the old generators. In Proof A of [[grp.free.tietze-moves-preserve-the-group]] the homomorphism $\beta$ sends $z$ to the value of $w$ in the smaller group; if $w$ involves $z$ there is no such value, and if another relator involves $z$ it is not a relator of the smaller presentation at all. The correct procedure when $z$ occurs elsewhere is to substitute first.

<!-- unit: kind=false-statement id=grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic check=attacked,script -->
**False: "two groups with the same largest abelian quotient and the same number of homomorphisms into $C_2$, $C_3$ and $S_3$ are isomorphic"; and, for infinite groups, the same with all finite groups in place of these three.**

*Why it is tempting.* In [[grp.free.eg-telling-apart-by-counting]] two counts were enough, and it is natural to read agreement of several invariants as evidence of isomorphism.

*Witness 1.* $D_4 = \langle r, s \mid r^4, s^2, srsr \rangle$ and $Q_8 = \langle a, b \mid a^4, a^2b^{-2}, bab^{-1}a \rangle$. Both have largest abelian quotient $V_4$ ([[grp.free.eg-largest-abelian-quotients]]). Each has $4$ homomorphisms to $C_2$, $1$ to $C_3$ and $10$ to $S_3$ (the script counts the solutions of the relators). They are not isomorphic: $D_4$ has five elements of order $2$ and $Q_8$ has one. The counts into $D_4$ itself do differ: $36$ for $D_4$ and $28$ for $Q_8$.

*Witness 2.* The additive group $\mathbb{Q}$ and the trivial group. Let $f \colon \mathbb{Q} \to H$ be a homomorphism to a finite group, and let $n$ be the order of the image $f(\mathbb{Q})$. Every $q \in \mathbb{Q}$ is $n$ times $q/n$ ([[grp.zoo.q-and-q-mod-z]]), so $f(q) = f(q/n)^n = e$, the $n$-th power of an element of a group of order $n$. So $\mathbb{Q}$ has exactly one homomorphism into every finite group, as the trivial group has, and its largest finite quotient is trivial. ($\mathbb{Q}$ is not finitely generated; finitely presented witnesses exist but are not proved here, see [[grp.free.higman-relations-no-finite-quotients]].)

*Where the argument fails.* A finite list of invariants separates only what it separates. Equal values prove nothing; a difference proves non-isomorphism. For *finite* groups the full list of counts, into every finite group, does determine the group ([[x.grp.free.tietze.17]]), and Witness 1 is consistent with this: the two groups differ at the target $D_4$.

## Exercises

<!-- unit: kind=exercise id=x.grp.free.tietze.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** For each presentation, remove one generator and name the group.

(a) $\langle a, b, c \mid c^{-1}ab,\ a^2,\ b^2,\ c^2 \rangle$.
(b) $\langle a, b \mid a^{-1}b^2,\ b^6 \rangle$.
(c) $\langle a, b \mid ab,\ a^3b^5 \rangle$.
(d) $\langle x, y, z \mid xyz \rangle$.

<details>
<summary>Solution</summary>

In each part [[grp.free.generator-elimination]] applies.

(a) The relator $c^{-1}ab$ has the form $c^{-1}w$ with $w = ab$. Replace $c$ by $ab$: $c^2 \to abab$. Result: $\langle a, b \mid a^2,\ b^2,\ (ab)^2 \rangle$, which is $D_2 \cong V_4$ by statement 2 of [[grp.free.dihedral-presentation]] with $n = 2$. Order $4$.

(b) $a^{-1}b^2$ has the form $a^{-1}w$ with $w = b^2$. No other relator involves $a$. Result: $\langle b \mid b^6 \rangle \cong C_6$.

(c) In $ab$ the generator $a$ occurs once, with $u = \epsilon$, $v = b$, so $a = u^{-1}v^{-1} = b^{-1}$ (statement 3). Replace $a$ by $b^{-1}$: $a^3b^5 \to b^{-3}b^5$, with reduced form $b^2$. Result: $\langle b \mid b^2 \rangle \cong C_2$.

(d) In $xyz$ the generator $z$ occurs once, with $u = xy$, $v = \epsilon$, so $z = y^{-1}x^{-1}$. There is no other relator. Result: $\langle x, y \mid\ \rangle$, the free group of rank $2$.

**Techniques.** [[tech.change-the-presentation]].

**Where else.** [[grp.free.eg-three-generators-to-q8]]; step 4 of [[grp.free.trefoil-two-presentations.proof-substitute-and-eliminate]]. In (d) any one of the three generators could have been removed; a presentation with one relator in which some generator occurs exactly once always gives a free group.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.02 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 2.** Let $G = \langle a, b, c \mid a^2b^2,\ b^3c^3,\ a^6c^{-6} \rangle$. Find the number of homomorphisms from $G$ to $C_p$ for $p = 2, 3, 5, 7$.

<details>
<summary>Solution</summary>

**Answer.** $4$, $9$, $5$, $7$.

By statement 3 of [[grp.free.invariants-from-presentations]] the number is $p^{3 - \operatorname{rank}(E_p)}$, where $E_p$ is the matrix of exponent sums

$$E = \begin{pmatrix} 2 & 2 & 0 \\ 0 & 3 & 3 \\ 6 & 0 & -6 \end{pmatrix}$$

read modulo $p$. Over the integers the third row is $3$ times the first minus $2$ times the second, so the rank modulo any prime is at most $2$.

- $p = 2$: the rows are $(0,0,0)$, $(0,1,1)$, $(0,0,0)$. Rank $1$, so $2^2 = 4$ homomorphisms.
- $p = 3$: the rows are $(2,2,0)$, $(0,0,0)$, $(0,0,0)$. Rank $1$, so $3^2 = 9$.
- $p = 5$ and $p = 7$: the first two rows, $(2,2,0)$ and $(0,3,3)$, are not multiples of one another modulo $p$ (the first has third entry $0$ and the second does not, and the second has first entry $0$ and the first does not). Rank $2$, so $p^1$: $5$ and $7$.

**Techniques.** [[tech.do-linear-algebra-over-fp]], [[tech.abelianise]].

**Where else.** [[grp.free.eg-telling-apart-by-counting]]; [[grp.free.rank.proof-count-homs-to-c2]], where the matrix is empty; [[grp.free.positive-deficiency-infinite]], where the same matrix is used over $\mathbb{Q}$.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.03 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 3.** Name the group $\langle a, b \mid ab = ba,\ a^2 = b^3 \rangle$, and give an element that generates it, as a word in $a$ and $b$.

<details>
<summary>Solution</summary>

**Answer.** The group is infinite cyclic, generated by $a b^{-1}$; in terms of this generator $c$, $a = c^3$ and $b = c^2$.

*Finding the generator.* A homomorphism to $\mathbb{Z}$ must send $a \mapsto 3k$, $b \mapsto 2k$; for it to be onto, $k = \pm 1$, and then $ab^{-1} \mapsto \pm 1$. So $ab^{-1}$ is the candidate.

*Moves.* Start from $\langle a, b \mid aba^{-1}b^{-1},\ a^2b^{-3} \rangle$.

1. (T3): add $c$ with the relator $c^{-1}ab^{-1}$.
2. (T1): add $a^{-1}c^3$ and $b^{-1}c^2$. They are consequences: $a$ and $b$ commute, so $c^3 = a^3b^{-3} = a \cdot a^2 b^{-3} = a$ and $c^2 = a^2 b^{-2} = (a^2b^{-3})\, b = b$.
3. Eliminate $a$ by $a^{-1}c^3$, then $b$ by $b^{-1}c^2$ ([[grp.free.generator-elimination]]). After both substitutions the remaining relators are $c^3c^2c^{-3}c^{-2}$ (from the commutator), $c^6 c^{-6}$ (from $a^2b^{-3}$) and $c^{-1}c^3c^{-2}$ (from $c^{-1}ab^{-1}$). All three have reduced form $\epsilon$ and are deleted.

Result: $\langle c \mid\ \rangle \cong \mathbb{Z}$ ([[grp.free.cyclic-and-abelian-presentations]], statement 2). The composite isomorphism sends $\bar a \mapsto 3$, $\bar b \mapsto 2$, and its inverse sends $1 \mapsto \bar a \bar b^{-1}$.

**Techniques.** [[tech.change-the-presentation]], [[tech.abelianise]] (to guess the generator).

**Where else.** [[grp.free.eg-c2-times-c3-to-c6]], where the new generator is $ab$; statement 4 of [[grp.free.trefoil-two-presentations]], since this group is the largest abelian quotient of $T$; [[grp.abelian.smith-normal-form]], which does the same for any abelian presentation.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.04 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 4.** Show that $\langle a, b \mid aba = bab,\ a^2 \rangle \cong S_3$.

<details>
<summary>Solution</summary>

Let $G$ be the group presented, with relators $aba(bab)^{-1}$ and $a^2$.

*$b^2$ is a consequence.* From $aba = bab$, $(ab)a = b(ab)$, so $b = (ab)\,a\,(ab)^{-1}$ and $b^2 = (ab)\,a^2\,(ab)^{-1} = e$.

*$(ab)^3$ is a consequence.* $(ab)^3 = (aba)(bab) = (aba)(aba) = ab\,a^2\,ba = a\,b^2\,a = a^2 = e$.

So two moves (T1) add $b^2$ and $(ab)^3$.

*The braid relator is now redundant.* From $a^2 = b^2 = (ab)^3 = e$: $(aba)(bab) = e$, so $aba = (bab)^{-1} = b^{-1}a^{-1}b^{-1} = bab$. So $aba(bab)^{-1}$ is a consequence of the other three relators, and (T2) removes it.

Hence $G = \langle a, b \mid a^2,\ b^2,\ (ab)^3 \rangle$, which has order $6$ by statement 2 of [[grp.free.dihedral-presentation]] with $n = 3$. In $S_3$ the transpositions $(1\,2)$ and $(2\,3)$ satisfy the three relators, their product $(1\,2)(2\,3) = (1\,2\,3)$ having order $3$, and they generate $S_3$. By [[grp.free.presentation-recognition]], statement 1, $G \cong S_3$ by $\bar a \mapsto (1\,2)$, $\bar b \mapsto (2\,3)$. $\blacksquare$

**Techniques.** [[tech.change-the-presentation]], [[tech.detect-in-a-concrete-model]], [[tech.compare-sizes-to-force-equality]].

**Where else.** [[grp.free.false-braid-relations-present-sn]], which shows that the relator $a^2$ cannot be left out; [[grp.free.symmetric-group-presentation]] for $n = 3$; statement 3 of [[grp.free.trefoil-two-presentations]], which is the quotient map from $B$ to this group.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.05 form=true-false marking=rule level=2 check=attacked,script -->
**Exercise 5.** True or false? Give a proof or a witness.

(a) If a group has a presentation with $2$ generators and $3$ relators, then it has no presentation with $2$ generators and $1$ relator.
(b) If $\langle X \mid R \rangle$ is the trivial group and $R$ has at least two elements, then some relator in $R$ is a consequence of the others.
(c) If $R \subseteq S$ are sets of words in $X$ and $\langle X \mid R \rangle \cong \langle X \mid S \rangle$, then every word in $S$ is a consequence of $R$.
(d) If $R \subseteq S$ are sets of words in a finite set $X$, the group $\langle X \mid R \rangle$ is finite and $\langle X \mid R \rangle \cong \langle X \mid S \rangle$, then every word in $S$ is a consequence of $R$.
(e) The moves (T3) and (T4) do not change the number of generators minus the number of relators of a finite presentation.

<details>
<summary>Solution</summary>

**Answers.** (a) False. (b) False. (c) False. (d) True. (e) True.

(a) $\langle a, b \mid a^2b^{-3},\ a^4b^{-6},\ a^6b^{-9} \rangle$ is $\langle a, b \mid a^2b^{-3} \rangle$: the second and third relators are consequences of the first, since $a^2 = b^3$ gives $a^4 = b^6$ and $a^6 = b^9$. (In the free group, $a^4b^{-6} = (a^2b^{-3}) \cdot b^3(a^2b^{-3})b^{-3}$.) Redundant relators can always be added; only removing them is restricted.

(b) $\langle a \mid a^2,\ a^3 \rangle$ is trivial, since $a = a^3 (a^2)^{-1}$. But $a^2$ is not a consequence of $a^3$ (in $\langle a \mid a^3 \rangle \cong C_3$ the value of $a^2$ is not $e$), and $a^3$ is not a consequence of $a^2$ (in $C_2$ its value is $\bar a \ne e$).

(c) Let $X = \lbrace x_1, x_2, x_3, \dots \rbrace$ be countably infinite, $R = \emptyset$ and $S = \lbrace x_1 \rbrace$. Then $\langle X \mid R \rangle = F(X)$. In the relator $x_1$ the generator $x_1$ occurs once, and eliminating it ([[grp.free.generator-elimination]], statements 1 and 3, which allow any $X$ and $R$) gives $\langle X \mid S \rangle \cong \langle x_2, x_3, \dots \mid\ \rangle$, a free group on a countably infinite set, isomorphic to $F(X)$ by [[grp.free.rank]]. But $x_1$ is not a consequence of $\emptyset$: it is a non-empty reduced word, not the identity of $F(X)$.

(d) Since $R \subseteq S$ hold in $\langle X \mid S \rangle$, [[grp.free.von-dyck]] gives a homomorphism $q \colon \langle X \mid R \rangle \to \langle X \mid S \rangle$ with $q(\bar x) = \bar x$, and it is onto. The two groups are finite of the same order, so $q$ is a bijection. For $s \in S$, $q(\bar s) = \bar s = e$ in $\langle X \mid S \rangle$, so $\bar s = e$ in $\langle X \mid R \rangle$.

(e) (T3) adds one generator and one relator; (T4) removes one of each.

**Techniques.** [[tech.compare-sizes-to-force-equality]] in (d); [[tech.change-the-presentation]] in (c). The others use none from the registry: (a), (b) and (e) read off the definitions of the moves.

**Where else.** (c) is why the proof of [[grp.free.finitely-presented-on-any-generators]] shows that the natural map is injective and does not stop at an abstract isomorphism. A group that is isomorphic to a proper quotient of itself, as $F(X)$ is in (c), is called non-Hopfian; by [[grp.free.hopfian]] this cannot happen for a free group of finite rank. (b) is taken further in [[x.grp.free.tietze.12]]; (e) is the true part of [[grp.free.false-deficiency-is-an-invariant]].

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.06 form=compute marking=rule level=3 check=attacked,script -->
**Exercise 6.** For each pair, decide whether the two presentations define isomorphic groups.

(a) $\langle x, y \mid xyx = yxy \rangle$ and $\langle x, y \mid xyxy = yxyx \rangle$.
(b) $\langle a, b \mid a^3,\ b^2,\ abab \rangle$ and $\langle s, t \mid s^2,\ t^2,\ ststst \rangle$.
(c) $\langle a, b \mid a^2 = b^3 \rangle$ and $\langle a, b \mid a^2 = b^5 \rangle$.

<details>
<summary>Solution</summary>

**Answers.** (a) No. (b) Yes. (c) No.

(a) Count homomorphisms to $C_2$, written additively. For the first group a solution is a pair $(x, y)$ with $2x + y = x + 2y$, that is $x = y$: $2$ solutions. For the second, the relation reads $2x + 2y = 2x + 2y$, which always holds: $4$ solutions. By [[grp.free.invariants-from-presentations]] the groups are not isomorphic. (Their largest abelian quotients are $\mathbb{Z}$ and $\mathbb{Z} \times \mathbb{Z}$: in the second, the relator has exponent sums $(0, 0)$, so adding the commutator leaves $\langle x, y \mid xyx^{-1}y^{-1} \rangle$.)

(b) Both are $D_3$, by [[grp.free.dihedral-presentation]] with $n = 3$. The first is the presentation of its statement 1, with $a, b$ in the parts of $r, s$, once the relator $abab$ is replaced by its conjugate $baba = b\,(abab)\,b^{-1}$, which has the same normal closure. The second is the presentation of its statement 2, with $s, t$ in the parts of $u, v$. An isomorphism from the first group to the second is $\bar a \mapsto \bar s\bar t$, $\bar b \mapsto \bar s$.

(c) The largest abelian quotients do not help: both are $\mathbb{Z}$. For the first this is [[x.grp.free.tietze.03]]. For the second the same moves work with $c = ab^{-2}$: when $a$ and $b$ commute and $a^2 = b^5$, $c^2 = a^2b^{-4} = b$ and $c^5 = a^5b^{-10} = a\,(a^2)^2\,b^{-10} = a$. Accordingly each group has exactly $p$ homomorphisms to $C_p$ for every prime $p$: the rows $(2, -3)$ and $(2, -5)$ are non-zero modulo every prime. Count homomorphisms to $S_3$ instead. In $S_3$: the identity and the three transpositions $t$ satisfy $t^2 = e$; the two $3$-cycles $c$ satisfy $c^2 = c^{-1}$, $c^3 = e$, $c^5 = c^{-1}$. So the squares are $e$ (the square of four elements) and the two $3$-cycles (each the square of exactly one element, the other $3$-cycle); a transposition is not a square.

- $a^2 = b^3$. The cube $b^3$ is $e$ for $b$ the identity or a $3$-cycle, and is $b$ itself for $b$ a transposition. A transposition is not a square, so $b$ is one of $3$ elements with $b^3 = e$, and then $a^2 = e$ has $4$ solutions: $12$ homomorphisms.
- $a^2 = b^5$. For $b = e$: $a^2 = e$, $4$ solutions. For $b$ a $3$-cycle: $a^2 = b^{-1}$, a $3$-cycle, $1$ solution; two such $b$. For $b$ a transposition: $b^5 = b$ is not a square, no solution. Total $4 + 2 = 6$ homomorphisms.

$12 \ne 6$, so the groups are not isomorphic.

**Techniques.** [[tech.distinguish-by-an-invariant]], [[tech.abelianise]] in (a); [[tech.change-the-presentation]] in (b); [[tech.distinguish-by-an-invariant]] and [[tech.pin-down-a-map-by-generator-images]] in (c).

**Where else.** [[grp.free.eg-telling-apart-by-counting]]; [[grp.free.false-abelianisation-z-means-infinite-cyclic]], on why (c) needs a non-abelian target; [[grp.free.rank.proof-count-homs-to-c2]].

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.07 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 7.** In $B = \langle x, y \mid xyx = yxy \rangle$ let $z = (xyx)^2$. Show that $z = (xy)^3$, that $z$ commutes with every element of $B$, and that $z$ has infinite order.

<details>
<summary>Solution</summary>

Write $a = xyx$ and $b = xy$, elements of $B$.

*$z = b^3$.* $z = a^2 = (xyx)(xyx) = (xyx)(yxy) = (xy)^3 = b^3$, using the relation once.

*$z$ is central.* $z$ is a power of $a$, so it commutes with $a$; it is a power of $b$, so it commutes with $b$. And $a$, $b$ generate $B$, because $x = b^{-1}a$ and $y = a^{-1}b^2$ ([[grp.free.pair-braid-relation-and-cyclic-group-of-order-six]], Case 1). The elements commuting with $z$ form a subgroup, which contains $a$ and $b$, hence is all of $B$.

*Infinite order.* The homomorphism $p \colon B \to \mathbb{Z}$ with $p(\bar x) = p(\bar y) = 1$ ([[grp.free.trefoil-two-presentations]], statement 2) sends $z \mapsto 6$, so $p(z^k) = 6k \ne 0$ for $k \ne 0$, and $z^k \ne e$. $\blacksquare$

**Techniques.** [[tech.change-the-presentation]] (the generators $a$, $b$ make the centrality visible); [[tech.detect-in-a-concrete-model]] for the order.

**Where else.** In $T = \langle a, b \mid a^2 = b^3 \rangle$ the statement is immediate, which is the point of having two presentations. The centre of $Q_8$ arises in the same way, from $a^2 = b^2$ ([[grp.free.eg-q8-from-a-template]]); [[grp.free.dicyclic-presentation]] has the central element $a^n = b^2$.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.08 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 8.** Name the group

$$\langle x_1, x_2, x_3, x_4 \mid x_1x_2 = x_3,\ x_2x_3 = x_4,\ x_3x_4 = x_1,\ x_4x_1 = x_2 \rangle .$$

<details>
<summary>Solution</summary>

**Answer.** $C_5$, generated by $\bar x_1$, with $\bar x_2 = \bar x_1^{-2}$, $\bar x_3 = \bar x_1^{-1}$, $\bar x_4 = \bar x_1^{-3} = \bar x_1^{2}$.

The relators are $x_1x_2x_3^{-1}$, $x_2x_3x_4^{-1}$, $x_3x_4x_1^{-1}$, $x_4x_1x_2^{-1}$.

1. In the first relator $x_3$ occurs once: $x_3 = x_1x_2$. Eliminate it ([[grp.free.generator-elimination]], statement 3). The other relators become $x_2x_1x_2x_4^{-1}$, $x_1x_2x_4x_1^{-1}$, $x_4x_1x_2^{-1}$.
2. In $x_2x_1x_2x_4^{-1}$ the generator $x_4$ occurs once: $x_4 = x_2x_1x_2$. Eliminate it. The remaining relators become

$$x_1x_2\,x_2x_1x_2\,x_1^{-1} \quad \text{and} \quad x_2x_1x_2\,x_1\,x_2^{-1} .$$

3. The second is $x_2\,(x_1x_2x_1)\,x_2^{-1}$, a conjugate of $x_1x_2x_1$; replace it by $x_1x_2x_1$ (each is a consequence of the other). There $x_2$ occurs once: $x_2 = x_1^{-1}x_1^{-1}$. Eliminate it. The first relator becomes $x_1\,x_1^{-2}\,x_1^{-2}\,x_1\,x_1^{-2}\,x_1^{-1}$, with reduced form $x_1^{-5}$.

Result: $\langle x_1 \mid x_1^{-5} \rangle = \langle x_1 \mid x_1^5 \rangle \cong C_5$. The values of the other generators follow from the substitutions: $x_2 = x_1^{-2}$, $x_3 = x_1x_2 = x_1^{-1}$, $x_4 = x_2x_1x_2 = x_1^{-3}$.

**Techniques.** [[tech.change-the-presentation]].

**Where else.** [[grp.free.eg-three-generators-to-q8]] is the same pattern with three generators, where the answer is $Q_8$; [[x.grp.free.tietze.01]]. With five generators the same pattern gives $C_{11}$ and with six an infinite group ([Fibonacci groups](https://londmathsoc.onlinelibrary.wiley.com/doi/abs/10.1112/tlm3.12007)); the pattern does not predict the answer.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.09 form=find-flaw marking=rule level=2 check=attacked,script -->
**Exercise 9.** Here is an argument that $P = \langle a, b \mid a^4,\ b^4,\ a^2b^{-2},\ aba^{-1}b^{-1} \rangle$ is infinite. Exactly one step is wrong. Which, and why? What is the order of $P$?

1. $a^4$ is a consequence of the other three relators: $a^4 = (a^2)^2 = (b^2)^2 = b^4 = e$.
2. $b^4$ is a consequence of the other three relators: $b^4 = (b^2)^2 = (a^2)^2 = a^4 = e$.
3. So both may be removed: $P = \langle a, b \mid a^2b^{-2},\ aba^{-1}b^{-1} \rangle$.
4. Add a generator $c$ with $c = ab^{-1}$ and eliminate $a = cb$. The relator $a^2b^{-2}$ becomes $cbcb^{-1}$ and the commutator becomes $cbc^{-1}b^{-1}$; as $b$ and $c$ commute, the first is equivalent to $c^2$. So the group of step 3 is $\langle b, c \mid c^2,\ cbc^{-1}b^{-1} \rangle$.
5. The group $\langle b, c \mid c^2,\ cbc^{-1}b^{-1} \rangle$ maps onto $\mathbb{Z}$ by $b \mapsto 1$, $c \mapsto 0$, so it is infinite.

<details>
<summary>Solution</summary>

**Answer.** Step 3 is wrong. $\lvert P \rvert = 8$.

Steps 1 and 2 are each correct. Step 3 removes both relators on the strength of them, but after $a^4$ has been removed, step 2 is no longer available: its derivation of $b^4 = e$ uses $a^4 = e$. A move (T2) requires the relator to be a consequence of the relators remaining at that time, and $b^4$ is not a consequence of $a^2b^{-2}$ and the commutator alone: in the group they present, $b$ has infinite order (steps 4 and 5, which are correct as deductions about the group of step 3: under the map of step 5, $b \mapsto 1$).

*The order.* Remove only $a^4$. Then $P = \langle a, b \mid b^4,\ a^2b^{-2},\ aba^{-1}b^{-1} \rangle$. Running step 4 on this presentation gives $\langle b, c \mid b^4,\ c^2,\ cbc^{-1}b^{-1} \rangle \cong C_4 \times C_2$ ([[grp.free.cyclic-and-abelian-presentations]], statement 3), of order $8$.

**Techniques.** [[tech.change-the-presentation]] (steps 4 and 5 and the correction). The flaw itself is found by checking the side condition of a move, which is no technique from the registry.

**Where else.** [[grp.free.false-remove-all-redundant-relators-at-once]] is the same mistake in two lines; the same care is needed when discarding redundant generators of a group one at a time.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.10 form=order-lines marking=rule level=2 check=attacked,script -->
**Exercise 10.** The groups $\langle a \mid a^6 \rangle$ and $\langle b, c \mid b^2,\ c^3,\ bcb^{-1}c^{-1} \rangle$ are isomorphic, by an isomorphism sending $\bar a \mapsto \bar b \bar c$. Four of the following six lines, in the right order, are a sequence of Tietze moves (several moves to a line) from the first presentation to the second. Give the order. Two lines do not belong; say why.

- A. Remove the generator $a$ together with the relator $a^{-1}bc$.
- B. Add the relators $b^2$, $c^3$, $bcb^{-1}c^{-1}$ and $a^{-1}bc$.
- C. Remove the generator $a$ together with the relator $a^6$.
- D. Add the generators $b$ and $c$, with the relators $b^{-1}a^3$ and $c^{-1}a^4$.
- E. Add the relator $a^{-1}b$.
- F. Remove the relators $a^6$, $b^{-1}a^3$ and $c^{-1}a^4$.

<details>
<summary>Solution</summary>

**Answer.** D, B, F, A. Lines C and E do not belong.

This is the proof of [[grp.free.tietze]] carried out for the given isomorphism $\theta$: $\theta^{-1}(\bar b) = \bar a^3$ and $\theta^{-1}(\bar c) = \bar a^4$ (because $(bc)^3 = b^3c^3 = b$ and $(bc)^4 = b^4c^4 = c$ in the second group), so $u_b = a^3$, $u_c = a^4$, and $v_a = bc$.

- *D* is two moves (T3): $b$, $c$ are new and $a^3$, $a^4$ are words in $a$. The presentation is $\langle a, b, c \mid a^6,\ b^{-1}a^3,\ c^{-1}a^4 \rangle$, in which $b = a^3$ and $c = a^4$.
- *B* is four moves (T1). The words are consequences: $b^2 = a^6 = e$; $c^3 = a^{12} = e$; $b$ and $c$ commute, being powers of $a$; $bc = a^7 = a$.
- *F* is three moves (T2). The relators that remain throughout are $b^2$, $c^3$, $bcb^{-1}c^{-1}$ and $a^{-1}bc$, and each removed relator is a consequence of these four alone: $a = bc$ with $b$, $c$ commuting gives $a^6 = b^6c^6 = e$, $a^3 = b^3c^3 = b$, $a^4 = b^4c^4 = c$.
- *A* is a move (T4): now $a$ occurs only in $a^{-1}bc$, and $bc$ does not involve $a$. The result is $\langle b, c \mid b^2,\ c^3,\ bcb^{-1}c^{-1} \rangle$.

The order is forced. B needs the generators $b$, $c$, so it follows D. F cannot precede B: without the relators of B, the relator $a^6$ is not a consequence of $b^{-1}a^3$ and $c^{-1}a^4$ (send $a \mapsto 1$, $b \mapsto 3$, $c \mapsto 4$ in $\mathbb{Z}$: these two relators get the value $0$ and $a^6$ the value $6$). A cannot precede F, since before F the generator $a$ occurs in other relators.

*C does not belong*: $a^6$ is not of the form $a^{-1}w$ with $w$ a word not involving $a$, so this is no move (T4); carried out at the start it would turn $C_6$ into the presentation with no generators. *E does not belong*: at each stage with both symbols present, the group is cyclic of order $6$ with generator $\bar a$ and $\bar b = \bar a^3 \ne \bar a$, so $a^{-1}b$ is never a consequence.

**Techniques.** [[tech.change-the-presentation]].

**Where else.** [[grp.free.eg-c2-times-c3-to-c6]] goes the other way by a shorter, hand-made route; the proof of [[grp.free.tietze]] always produces the pattern "add generators, add relators, remove relators, remove generators".

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.11 form=fill-step marking=judged level=3 check=attacked,script -->
**Exercise 11.** The following argument shows that $P = \langle a, b \mid aba = bab,\ a^4 = b^5 \rangle$ is the trivial group. Step 2 is missing. Supply it, with its proof.

1. Put $\Delta = aba$, an element of $P$. By the first relation, $\Delta = bab$ as well.
2. (Missing.)
3. Conjugating both sides of $a^4 = b^5$ by $\Delta$ therefore gives $b^4 = a^5$.
4. Hence $a^4 = b^5 = b^4\, b = a^5\, b$. Cancelling $a^4$ on the left gives $e = ab$, so $b = a^{-1}$.
5. Putting $b = a^{-1}$ into $aba = bab$ gives $a = a^{-1}$. So $a^2 = e$ and $b = a^{-1} = a$.
6. Then $a^4 = e$ and $b^5 = a^5 = a$, so $a^4 = b^5$ reads $e = a$. Hence $a = b = e$, and $P$, being generated by $a$ and $b$, is trivial.

<details>
<summary>Solution</summary>

**The missing step.** *Conjugation by $\Delta$ exchanges $a$ and $b$: $\Delta a \Delta^{-1} = b$ and $\Delta b \Delta^{-1} = a$.*

*Proof.* Use the two expressions for $\Delta$:

$$\Delta a = (bab)\,a = b\,(aba) = b\,\Delta, \qquad \Delta b = (aba)\,b = a\,(bab) = a\,\Delta .$$

So $\Delta a \Delta^{-1} = b$ and $\Delta b \Delta^{-1} = a$. Conjugation by $\Delta$ is a homomorphism, so it sends $a^4 \mapsto b^4$ and $b^5 \mapsto a^5$, and step 3 follows: from $a^4 = b^5$, $b^4 = \Delta a^4 \Delta^{-1} = \Delta b^5 \Delta^{-1} = a^5$.

The other steps, checked. Step 4: $b^5 = b^4 b$ and $b^4 = a^5$. Step 5: with $b = a^{-1}$, $aba = a\,a^{-1}a = a$ and $bab = a^{-1}a\,a^{-1} = a^{-1}$. Step 6 as written.

The same argument shows that $\langle a, b \mid aba = bab,\ a^n = b^{n+1} \rangle$ is trivial for every $n \ge 1$: step 3 gives $b^n = a^{n+1}$, step 4 gives $a^n = b^n\, b = a^{n+1}b$ and so $b = a^{-1}$, step 5 is unchanged and gives $b = a$, and then $a^n = b^{n+1} = a^{n+1}$ gives $a = e$.

**Techniques.** None from the registry. The step finds an element whose conjugation exchanges the two generators and applies that symmetry to the second relation.

**Where else.** The element $\Delta$ is the element $a$ of $T$ in [[grp.free.trefoil-two-presentations]] (there $xyx$), and $\Delta^2$ is the central element of [[x.grp.free.tietze.07]]. Another trivial group in disguise is [[grp.free.eg-a-trivial-group-in-disguise]]; a family where triviality is much harder is [[grp.free.higman-relations-no-finite-quotients]].

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.12 form=example-hunt marking=rule level=2 check=attacked,script -->
**Exercise 12.** For $k = 2$, for $k = 3$, and then for every $k \ge 2$, find a presentation of the trivial group with one generator and $k$ relators in which no relator is a consequence of the other $k - 1$.

<details>
<summary>Solution</summary>

**Answer.** $\langle a \mid a^2,\ a^3 \rangle$; $\langle a \mid a^6,\ a^{10},\ a^{15} \rangle$; in general, with $p_1, \dots, p_k$ different primes and $N = p_1 \cdots p_k$, the presentation $\langle a \mid a^{N/p_1}, \dots, a^{N/p_k} \rangle$.

*What $\langle a \mid a^{m_1}, \dots, a^{m_k} \rangle$ is.* $F(a)$ is infinite cyclic, so every subgroup is normal, and the normal closure of the relators is the subgroup generated by the $a^{m_i}$. A subgroup of an infinite cyclic group is cyclic ([[grp.foundations.subgroups-of-cyclic]]); here it is generated by $a^g$ with $g = \gcd(m_1, \dots, m_k)$, because $g$ divides every $m_i$ and $g$ is an integer combination of the $m_i$. So the group is $\langle a \mid a^g \rangle \cong C_g$, and a word $a^m$ is a consequence of the relators exactly when $g$ divides $m$.

*The check.* Put $m_i = N/p_i$. The prime $p_i$ does not divide $m_i$, and no other prime divides $N$, so $\gcd(m_1, \dots, m_k) = 1$: the group is trivial. Fix $j$. Every $m_i$ with $i \ne j$ is divisible by $p_j$, and for each $l \ne j$ the number $m_l$, which is among them, is not divisible by $p_l$; as the $m_i$ divide $N$, which is a product of different primes, $\gcd(m_i : i \ne j) = p_j$. Since $p_j$ does not divide $m_j$, the relator $a^{m_j}$ is not a consequence of the others: without it the group is $C_{p_j}$. For $k = 2$ and primes $2, 3$ this gives the exponents $3, 2$; for $k = 3$ and $2, 3, 5$ the exponents $15, 10, 6$.

**Techniques.** None from the registry: the solution identifies the subgroup of $\mathbb{Z}$ generated by finitely many integers and chooses the integers.

**Where else.** [[x.grp.free.tietze.05]], part (b); [[grp.free.false-deficiency-is-an-invariant]], since these are presentations of one group with deficiencies $-1, -2, -3, \dots$ none of which can be improved by a move (T2); [[grp.products.crt]], where the same numbers $N/p_i$ appear.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.13 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 13.** Let $X$ be a finite set and $R$ a set of words in $X$ such that $\langle X \mid R \rangle$ is a finite group. Show that there is a finite subset $R_0 \subseteq R$ with $\langle X \mid R_0 \rangle = \langle X \mid R \rangle$.

<details>
<summary>Solution</summary>

*First solution.* A finite group is finitely presented: its multiplication table is a finite presentation ([[grp.free.multiplication-table-presentation]]). So [[grp.free.finitely-presented-on-any-generators]] applies and gives $R_0$.

*Second solution, without that theorem.* Let $G = \langle X \mid R \rangle$ have $N$ elements, and choose words $w_1, \dots, w_N$ in $X$ whose values are the $N$ elements of $G$, with $w_1 = \epsilon$. For each $i$ and each letter $y$ (an element of $X$ or the inverse of one) the word $w_i y$ has the same value in $G$ as exactly one $w_j$; so $w_i\, y\, w_j^{-1}$ is a consequence of $R$. These are $2 N \lvert X \rvert$ words. By statement 2 of [[grp.free.consequence-of-relations]] each is, after reduction, a product of finitely many conjugates of relators and their inverses; let $R_0$ be the finite set of relators occurring in these products. Then each $w_i\, y\, w_j^{-1}$ is a consequence of $R_0$.

In $G_0 = \langle X \mid R_0 \rangle$ every element is the value of some $w_i$: by induction on the length of a word $t$, the empty word is $w_1$, and if $t$ has the value of $w_i$ then $t y$ has the value of $w_i y$, which is that of $w_j$. So $G_0$ has at most $N$ elements. Since $R_0 \subseteq R$, there is a homomorphism $q \colon G_0 \to G$ with $q(\bar x) = \bar x$ ([[grp.free.von-dyck]]), and it is onto. A map from a set of at most $N$ elements onto a set of $N$ elements is a bijection. So $q$ is injective, and for $r \in R$, $q(\bar r) = e$ gives $\bar r = e$ in $G_0$: every relator of $R$ is a consequence of $R_0$. $\blacksquare$

For instance, in $\langle a, b \mid a^2,\ b^2,\ (ab)^3,\ (ab)^6,\ (ab)^9, \dots \rangle$ the first three relators suffice, since the others are powers of the third. No two of the three imply the third: $a^2$ and $b^2$ hold for the maps $u \mapsto -u$ and $u \mapsto 1 - u$ of $\mathbb{Z}$, whose product $u \mapsto u - 1$ has infinite order; $a^2$ and $(ab)^3$ hold in $C_3$ with $a \mapsto e$ and $b$ a generator, where $b^2 \ne e$; and likewise with $a$ and $b$ exchanged.

**Techniques.** Second solution: [[tech.rewrite-to-a-normal-form]], [[tech.compare-sizes-to-force-equality]]. The first solution applies a theorem directly.

**Where else.** The second solution is the proof of [[grp.free.multiplication-table-presentation]] run on normal forms, and it is what a completed coset enumeration proves ([[grp.free.coset-enumeration-correct]]): the finitely many relator scans that closed the table already force the group to be finite.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.14 form=explore marking=judged level=3 check=attacked,script -->
**Exercise 14.** For a word $w$ in $a, b$ and their inverses let $G_w = \langle a, b \mid a^2,\ b^2,\ w \rangle$.

(a) Find $G_w$ for $w = ab$, $aba$, $abab$, $ab^{-1}ab$, $a^3b^3$, $ababab$.
(b) Which groups occur as $G_w$ when $w$ has at most six letters? State a rule that gives $G_w$ from $w$ for words of any length, and prove it.
(c) What does the parity of the number of letters of $w$ tell?

<details>
<summary>Solution</summary>

Write $D = \langle a, b \mid a^2, b^2 \rangle$, the infinite dihedral group. By [[grp.free.infinite-dihedral-presentation]] every element of $D$ is the value of exactly one *alternating word*: a word in the letters $a$, $b$ without inverses in which no two neighbouring letters are equal.

*Reduction of $w$.* Replace each $a^{-1}$ in $w$ by $a$ and each $b^{-1}$ by $b$, then delete neighbouring pairs $aa$ and $bb$ until none is left. The result is an alternating word $n(w)$ with the same value in $D$ as $w$, since $a^{-1} = a$, $b^{-1} = b$, $a^2 = e$, $b^2 = e$ there. Then $w\,n(w)^{-1}$ is a consequence of $a^2, b^2$, so in the presence of $a^2$ and $b^2$ each of $w$ and $n(w)$ is a consequence of the other: one move (T1) and one (T2) give

$$G_w = G_{n(w)} .$$

Likewise $G_w$ does not change when $w$ is replaced by a conjugate or by its inverse, since the normal closure does not change.

*The three cases.*

- $n(w) = \epsilon$. Then $G_w = D$, the infinite dihedral group.
- $n(w)$ has odd length $2k + 1$. An alternating word of odd length reads the same backwards, so $n(w) = u\,c\,u'$ with $c$ its middle letter, $u$ its first $k$ letters and $u'$ the same letters in reverse order; in $D$, $u'$ has the value of $u^{-1}$. So in the presence of $a^2$, $b^2$ the relator $n(w)$ may be replaced by the conjugate $u\,c\,u^{-1}$ of the single letter $c$, and then by $c$. If $c = a$: $G_w = \langle a, b \mid a^2, b^2, a \rangle$, and eliminating $a$ (it occurs once in the relator $a$, with $w = \epsilon$) gives $\langle b \mid b^2 \rangle \cong C_2$. If $c = b$, likewise $C_2$, generated by $\bar a$.
- $n(w)$ has even length $2k \ge 2$. Then $n(w)$ is $(ab)^k$ or $(ba)^k$, and $(ba)^k$ is a conjugate of $(ab)^k$. So $G_w = \langle a, b \mid a^2, b^2, (ab)^k \rangle \cong D_k$, of order $2k$, by statement 2 of [[grp.free.dihedral-presentation]].

(a) $n(ab) = ab$: $D_1 \cong C_2$ (here $a = b$). $n(aba) = aba$: odd, $C_2$ (here $b = e$). $n(abab) = abab$: $D_2 \cong V_4$. $ab^{-1}ab \to abab$: $V_4$. $a^3b^3 \to aaabbb \to ab$: $C_2$. $ababab$: $D_3 \cong S_3$.

(b) Reduction never lengthens a word, so for at most six letters $n(w)$ has length at most $6$, and the groups are: the infinite dihedral group ($n(w) = \epsilon$), $C_2$ (odd length, or length $2$), $V_4$ (length $4$) and $S_3$ (length $6$). The rule for any length is the three cases above: $G_w$ is infinite dihedral, or $C_2$, or $D_k$ with $2k$ the length of $n(w)$.

(c) Each step of the reduction keeps the number of letters or lowers it by $2$. So $n(w)$ has odd length exactly when $w$ has an odd number of letters, and then $G_w \cong C_2$ whatever $w$ is. For an even number of letters $G_w$ is infinite dihedral or some $D_k$ with $2k$ at most the length of $w$.

*What else a reader might find.* The count of words of each kind (the script lists them for lengths up to $6$). That $G_w$ is infinite exactly when $w$ already has value $e$ in $D$. That every proper quotient of the infinite dihedral group by the normal closure of one element is finite. The corresponding question for $\langle a, b \mid a^2, b^3, w \rangle$ has no such answer: lesson 09 shows that the single extra relator $(ab)^n$ already gives $S_3$, $A_4$, $S_4$, $A_5$ and an infinite group ([[grp.free.polyhedral-presentations]]).

**Techniques.** [[tech.change-the-presentation]], [[tech.rewrite-to-a-normal-form]].

**Where else.** [[grp.free.infinite-dihedral-presentation]]; [[grp.zoo.infinite-dihedral]]; [[x.grp.free.tietze.01]], part (a).

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.15 form=compute marking=rule level=2 check=attacked,script -->
**Exercise 15.** Let $B = \langle x, y \mid xyx = yxy \rangle$.

(a) How many homomorphisms are there from $B$ to $S_3$? How many are onto?
(b) How many normal subgroups $N$ of $B$ have $B/N \cong C_2$? How many have $B/N \cong C_3$? How many have $B/N \cong S_3$?

<details>
<summary>Solution</summary>

**Answers.** (a) $12$, of which $6$ are onto. (b) One, one and one.

(a) By [[grp.free.homs-out-of-a-presentation]] the homomorphisms are the pairs $(\xi, \eta)$ in $S_3$ with $\xi\eta\xi = \eta\xi\eta$. The relation gives $\eta = (\xi\eta)\,\xi\,(\xi\eta)^{-1}$, so $\eta$ is conjugate to $\xi$ and has the same cycle type.

- $\eta = \xi$: the relation reads $\xi^3 = \xi^3$. $6$ pairs.
- $\xi \ne \eta$ both transpositions: $\xi\eta$ is a $3$-cycle, so $(\xi\eta)^3 = e$, that is $(\xi\eta\xi)(\eta\xi\eta) = e$, and $\xi\eta\xi = (\eta\xi\eta)^{-1} = \eta\xi\eta$ because $\xi$ and $\eta$ are their own inverses. All $3 \cdot 2 = 6$ pairs work.
- $\xi \ne \eta$ both $3$-cycles: then $\eta = \xi^{-1}$, and $\xi\eta\xi = \xi$ while $\eta\xi\eta = \eta \ne \xi$. No pair.

Total $12$. A pair with $\eta = \xi$ has cyclic image; two different transpositions generate $S_3$. So $6$ homomorphisms are onto.

(b) Let $Q$ be a finite group. Every normal subgroup $N$ with $B/N \cong Q$ is the kernel of a homomorphism of $B$ onto $Q$. The group $\mathrm{Aut}(Q)$ acts on the set of these homomorphisms by $f \mapsto \alpha \circ f$. Two of them, $f$ and $g$, have the same kernel exactly when $g = \alpha \circ f$ for some $\alpha$: if $g = \alpha \circ f$ the kernels agree because $\alpha$ is injective; conversely, if both have kernel $N$, they induce isomorphisms $\bar f, \bar g \colon B/N \to Q$ ([[grp.homs.first-isomorphism]]), and $\alpha = \bar g \circ \bar f^{-1}$ works. And $\alpha \circ f = f$ forces $\alpha$ to be the identity, since $f$ is onto. So each kernel corresponds to exactly $\lvert \mathrm{Aut}(Q) \rvert$ homomorphisms onto $Q$, and the number of $N$ is the number of homomorphisms onto $Q$ divided by $\lvert \mathrm{Aut}(Q) \rvert$.

- $Q = C_2$: into an abelian group the relation forces $\xi = \eta$ (cancel). So there are $2$ homomorphisms to $C_2$, one of them onto; $\lvert \mathrm{Aut}(C_2) \rvert = 1$. One subgroup.
- $Q = C_3$: $3$ homomorphisms, $2$ onto; $\lvert \mathrm{Aut}(C_3) \rvert = 2$. One subgroup.
- $Q = S_3$: $6$ onto by (a); $\lvert \mathrm{Aut}(S_3) \rvert = 6$ ([[grp.homs.aut-of-s3]]). One subgroup.

**Techniques.** [[tech.pin-down-a-map-by-generator-images]]; in (b), counting the homomorphisms onto $Q$ up to the automorphisms of $Q$.

**Where else.** [[grp.free.normal-subgroups-by-quotient]] is the argument of (b) for a free group; [[x.grp.free.tietze.06]], part (c), counted the same $12$ through the other presentation of this group, as $\theta$ of [[grp.free.trefoil-two-presentations]] says it must; [[grp.free.eg-homs-out-of-d4]].

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.16 form=prove marking=judged level=3 check=attacked,script -->
**Exercise 16.** Let $m, n \ge 2$, let $d = \gcd(m, n)$, and let $G = \langle a, b \mid a^m = b^n \rangle$.

(a) Show that the largest abelian quotient of $G$ is isomorphic to $C_d \times \mathbb{Z}$.
(b) Show that $G$ is not abelian.
(c) For which $m$, $n$ is the largest abelian quotient of $G$ infinite cyclic?

<details>
<summary>Solution</summary>

(a) By statement 3 of [[grp.free.homs-out-of-a-presentation]] the largest abelian quotient is $A = \langle a, b \mid a^mb^{-n},\ aba^{-1}b^{-1} \rangle$. Write $m = dm'$, $n = dn'$; then $\gcd(m', n') = 1$, and there are integers $u, v$ with $um' + vn' = 1$. Let $C_d = \langle x \rangle$ with $\lvert x \rvert = d$, and write the elements of $C_d \times \mathbb{Z}$ as pairs $(x^i, k)$.

*From $A$.* Send $a \mapsto (x^u, n')$ and $b \mapsto (x^{-v}, m')$. The target is abelian, so the commutator has value $e$. The relator $a^mb^{-n}$ has the value $(x^{um + vn},\ mn' - nm')$. Now $um + vn = d(um' + vn') = d$, so $x^{um+vn} = x^d = e$; and $mn' - nm' = dm'n' - dn'm' = 0$. By [[grp.free.von-dyck]] there is a homomorphism $f \colon A \to C_d \times \mathbb{Z}$ with these values.

*To $A$.* In $A$ put $c = \bar a^{m'}\bar b^{-n'}$ and $t = \bar a^{v}\bar b^{u}$. Since $A$ is abelian, $c^d = \bar a^{m}\bar b^{-n} = e$. So $g(x^i, k) = c^i t^k$ is well defined, and it is a homomorphism $C_d \times \mathbb{Z} \to A$ because $A$ is abelian.

*The composites.* In $C_d \times \mathbb{Z}$:

$$f(c) = (x^{um' + vn'},\ n'm' - m'n') = (x, 0), \qquad f(t) = (x^{uv - vu},\ vn' + um') = (e, 1) ,$$

so $f \circ g$ fixes $(x, 0)$ and $(e, 1)$, which generate. In $A$, using commutativity:

$$g(f(\bar a)) = c^u t^{n'} = \bar a^{um' + vn'}\,\bar b^{-un' + un'} = \bar a, \qquad g(f(\bar b)) = c^{-v} t^{m'} = \bar a^{-vm' + vm'}\,\bar b^{vn' + um'} = \bar b .$$

So $g \circ f$ fixes the generators of $A$. Both composites are identity maps and $A \cong C_d \times \mathbb{Z}$.

(b) In the symmetric group on $\lbrace 1, \dots, m + n - 1 \rbrace$ let $\alpha = (1\,2\,\dots\,m)$ and $\beta = (m\ \ m{+}1\ \dots\ m{+}n{-}1)$, cycles of lengths $m$ and $n$ sharing the one point $m$. Then $\alpha^m = e = \beta^n$, so $a \mapsto \alpha$, $b \mapsto \beta$ satisfies the relator and defines a homomorphism from $G$. Compose right to left: $\alpha\beta$ sends $m \mapsto m + 1 \mapsto m + 1$ (as $n \ge 2$, $\beta(m) = m+1$, which $\alpha$ fixes), and $\beta\alpha$ sends $m \mapsto 1 \mapsto 1$ (as $m \ge 2$, $\alpha(m) = 1 \ne m$, which $\beta$ fixes). So $\alpha\beta \ne \beta\alpha$: the images of $\bar a$ and $\bar b$ do not commute, and neither do $\bar a$ and $\bar b$.

(c) $C_d \times \mathbb{Z}$ is infinite cyclic exactly when $d = 1$: for $d > 1$ it has the element $(x, 0)$ of order $d$, and $\mathbb{Z}$ has no element of finite order other than $0$. So the answer is: exactly when $m$ and $n$ are coprime. Together with (b): for coprime $m, n \ge 2$ the group $G$ has largest abelian quotient $\mathbb{Z}$ and is not cyclic. The case $(m, n) = (2, 3)$ is the group $T$, and there $f$ can be taken as $\bar a \mapsto 3$, $\bar b \mapsto 2$.

**Techniques.** [[tech.abelianise]], [[tech.mutually-inverse-homs]], [[tech.define-on-generators-and-check-relations]] in (a); [[tech.detect-in-a-concrete-model]] in (b).

**Where else.** [[grp.abelian.smith-normal-form]] reduces the one-row matrix $(m, -n)$ to $(d, 0)$ by the same change of generators; [[grp.free.false-abelianisation-z-means-infinite-cyclic]]; [[x.grp.free.tietze.03]] is the case $(2, 3)$ done by moves.

</details>

<!-- unit: kind=exercise id=x.grp.free.tietze.17 form=prove marking=judged level=4 check=attacked,script -->
**Exercise 17.** Let $G_1$ and $G_2$ be finite groups such that, for every finite group $H$, the number of homomorphisms from $G_1$ to $H$ equals the number of homomorphisms from $G_2$ to $H$. Show that $G_1 \cong G_2$.

<details>
<summary>Solution</summary>

For finite groups $G$ and $K$ write $h(G, K)$ for the number of homomorphisms $G \to K$ and $s(G, K)$ for the number of those that are onto.

*Sorting by image.* Every homomorphism $G \to K$ has an image, a subgroup $L \le K$, and is a homomorphism of $G$ onto $L$; conversely a homomorphism of $G$ onto a subgroup $L$ of $K$ is a homomorphism $G \to K$ with image $L$. So

$$h(G, K) = \sum_{L \le K} s(G, L), \qquad \text{that is,} \qquad s(G, K) = h(G, K) - \sum_{L < K} s(G, L) , \tag{3}$$

the last sum over the proper subgroups of $K$.

*Claim: $s(G_1, K) = s(G_2, K)$ for every finite group $K$.* Induct on $\lvert K \rvert$. In (3), the term $h(G_i, K)$ is the same for $i = 1, 2$ by hypothesis, and each $s(G_i, L)$ with $L$ a proper subgroup of $K$ is the same for $i = 1, 2$ by the induction hypothesis, since $\lvert L \rvert < \lvert K \rvert$. (For $\lvert K \rvert = 1$ the sum is empty.) So the left sides agree.

*Conclusion.* Take $K = G_2$. Then $s(G_1, G_2) = s(G_2, G_2) \ge 1$, because the identity map is onto. So there is a homomorphism of $G_1$ onto $G_2$, and $\lvert G_1 \rvert \ge \lvert G_2 \rvert$. By symmetry $\lvert G_2 \rvert \ge \lvert G_1 \rvert$. So the orders are equal, and a map of $G_1$ onto $G_2$ between finite sets of equal size is a bijection: the homomorphism is an isomorphism. $\blacksquare$

The hypothesis was used only for the finitely many groups $H$ that are subgroups of $G_1$ or of $G_2$. The statement fails for infinite groups ([[grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic]], Witness 2). The equality for finite targets cannot in that case be applied with the groups themselves as targets.

**Techniques.** [[tech.sort-homomorphisms-by-image]], [[tech.compare-sizes-to-force-equality]].

**Where else.** The recursion (3) is how homomorphisms onto a group are counted from all homomorphisms in [[grp.free.homs-from-a-free-group]] and how transitive actions are counted in [[grp.free.counting-finite-index-subgroups]]. For $D_4$ and $Q_8$ the separating target is $D_4$: $36$ homomorphisms against $28$.

</details>

## Techniques in this lesson

**[[tech.change-the-presentation]]: add or remove a generator with a relation that defines it, add or remove a relation that follows from the others, until the presentation is recognised.** The subject of the lesson. Used in Proof B of [[grp.free.generator-elimination]], in the proof of [[grp.free.tietze]], in Proof A and in the proof of statement 4 of [[grp.free.trefoil-two-presentations]], in the examples [[grp.free.eg-c2-times-c3-to-c6]], [[grp.free.eg-dihedral-and-quaternion-by-moves]], [[grp.free.eg-three-generators-to-q8]] and [[grp.free.eg-a-trivial-group-in-disguise]], and in Exercises 1, 3, 4, 5(c), 6(b), 7, 8, 9, 10 and 14. Three habits inside it: *introduce a name* for a word that keeps recurring (Exercise 3, the pair); *eliminate* a generator that occurs once in some relator (Exercises 1 and 8); *replace a relator* by a conjugate, an inverse or an equivalent one before doing either (Exercise 14). Where else: [[grp.zoo.dn]], [[grp.zoo.q8]], [[grp.zoo.infinite-dihedral]], [[x.grp.free.von-dyck.13]], [[grp.free.free-product-presentation]].

**[[tech.mutually-inverse-homs]] and [[tech.define-on-generators-and-check-relations]]: a homomorphism each way, defined on generators, with composites fixing the generators.** Proof A of [[grp.free.tietze-moves-preserve-the-group]] for (T3), Proof A of [[grp.free.generator-elimination]], Proof B of [[grp.free.trefoil-two-presentations]], and Exercise 16(a). The second technique alone: the proof of [[grp.free.finitely-presented-on-any-generators]] and every model in the lesson. Where else: [[grp.free.dihedral-presentation.proof-mutually-inverse-homomorphisms]], [[grp.free.triangle-presentation-symmetry]], [[x.grp.free.von-dyck.14]], [[grp.free.free-group-unique]].

**[[tech.factor-through-the-quotient]]: a map out of a quotient is a map out of the group that kills the subgroup.** Proof B of [[grp.free.tietze-moves-preserve-the-group]], where the kernel is then computed exactly. Where else: [[grp.free.von-dyck.proof-factor-through-the-quotient]], [[grp.homs.first-isomorphism]].

**[[tech.distinguish-by-an-invariant]]: compute something every isomorphism preserves and find a difference.** [[grp.free.invariants-from-presentations]], [[grp.free.eg-telling-apart-by-counting]], Exercise 6(a) and 6(c). Its limits are [[grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic]] and its completeness for finite groups is Exercise 17. Where else: [[grp.free.rank]], [[grp.classification.order-8]], [[grp.products.crt]].

**[[tech.abelianise]]: push the question into an abelian quotient.** Statement 4 of [[grp.free.trefoil-two-presentations]], Exercises 2, 3, 6(a) and 16(a). What it cannot see: [[grp.free.false-abelianisation-z-means-infinite-cyclic]], Exercise 6(c). Where else: [[grp.free.positive-deficiency-infinite]], [[grp.free.eg-largest-abelian-quotients]], [[grp.solvable.derived-subgroup]].

**[[tech.do-linear-algebra-over-fp]]: homomorphisms to $C_p$ form a vector space over $\mathbb{F}_p$.** Statement 3 of [[grp.free.invariants-from-presentations]] and Exercise 2. Where else: [[grp.free.rank.proof-quotient-by-squares-is-a-vector-space]], [[grp.pgroups.burnside-basis]].

**[[tech.pin-down-a-map-by-generator-images]]: list the possible images of the generators and test them.** Exercises 6(c) and 15. Where else: [[grp.free.eg-homs-out-of-d4]], [[grp.homs.aut-of-s3]].

**[[tech.detect-in-a-concrete-model]]: map to a group where the question can be computed.** Statements 2 and 3 of [[grp.free.trefoil-two-presentations]], the witnesses of the false statements, Exercises 4, 7 and 16(b), and the reasons in Exercises 5(b) and 10 that a word is *not* a consequence. Where else: [[grp.free.presentation-recognition]], [[grp.free.false-triangle-presentations-are-finite]].

**[[tech.compare-sizes-to-force-equality]]: a map between finite sets of equal size that is onto is a bijection.** Exercises 4, 5(d), 13 and 17. Where else: [[grp.free.presentation-recognition]], [[grp.free.coset-count-bound]].

**[[tech.rewrite-to-a-normal-form]]: push every word into a fixed shape.** The second solution of Exercise 13 and the reduction $w \mapsto n(w)$ of Exercise 14. Where else: [[grp.free.normal-forms-bound-order]], [[grp.free.infinite-dihedral-presentation]].

**[[tech.sort-homomorphisms-by-image]] (proposed in this cluster's `proposals.yaml`): count the homomorphisms onto a group from the counts into it and into its proper subgroups.** Exercise 17. Where else: [[grp.free.homs-from-a-free-group]], [[grp.free.counting-finite-index-subgroups]].

*A choice the exercises ask for.* Faced with two presentations, one may try to change one into the other or try to separate them by an invariant, and nothing in the question says which will succeed (Exercise 6). A cheap first test is statement 3 of [[grp.free.invariants-from-presentations]] for a few primes; if the counts agree, try a small non-abelian target, and at the same time look for a generator that occurs once in a relator.

## Connections

- **What the lesson uses.** The definition of a presented group and of a consequence ([[grp.free.presentation]], [[grp.free.consequence-of-relations]]); von Dyck's theorem ([[grp.free.von-dyck]]) for every homomorphism it builds; the description of homomorphisms out of a presentation as solutions of the relators, and of the largest abelian quotient ([[grp.free.homs-out-of-a-presentation]]). The front matter records these and the smaller debts.
- **What it generalises, and what specialises it.** [[grp.free.generator-elimination]] is, for finite presentations, a particular sequence of Tietze moves. The isomorphisms between the two presentations of $D_n$, the presentations of $Q_8$, and the rearrangements of a triangle presentation ([[grp.free.dihedral-presentation]], [[grp.free.quaternion-presentation]], [[grp.free.triangle-presentation-symmetry]]) are instances of [[grp.free.tietze]], each proved in its place by two homomorphisms; [[grp.free.eg-dihedral-and-quaternion-by-moves]] rewrites two of them as moves.
- **What it contrasts with.** [[grp.free.false-isomorphic-presentations-have-equal-normal-closures]]: equal normal closures capture only isomorphisms that fix the named generators, which is the content of moves (T1) and (T2); the moves (T3) and (T4) are what lets the generators change.
- **What it illuminates.** The group $B_3 = \langle s, t \mid sts = tst \rangle$ of [[grp.free.false-braid-relations-present-sn]] is $\langle a, b \mid a^2 = b^3 \rangle$ ([[grp.free.trefoil-two-presentations]]); in the second form its central element $a^2 = b^3$ and its quotient $\langle a, b \mid a^2, b^3 \rangle$ are visible. That quotient is the free product $C_2 \ast C_3$ ([[grp.free.free-product-presentation]]) and is the group of [[grp.free.psl2z-is-free-product]].
- **What is the same idea elsewhere.** Statement 3 of [[grp.free.invariants-from-presentations]] is the count behind [[grp.free.rank.proof-count-homs-to-c2]], with relators. Reducing an abelian presentation by changes of generators (Exercises 3 and 16) is done systematically in [[grp.abelian.smith-normal-form]].
- **What uses it.** [[grp.free.free-product-presentation]] and the later lessons of the cluster change presentations freely; [[grp.free.coset-enumeration]] and [[grp.free.word-problem]] take up the question this lesson leaves open, of what can be decided about a presentation by a procedure. The theorem [[grp.free.finitely-presented-on-any-generators]] is what makes "finitely presented" a property of the group.
- **What it is easily confused with.** Removing redundant relators together ([[grp.free.false-remove-all-redundant-relators-at-once]]); treating the count of generators and relators as an invariant ([[grp.free.false-deficiency-is-an-invariant]]); reading agreement of invariants as isomorphism ([[grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic]]).
- **Looked for and not found.** A connection from Tietze's theorem to a statement outside this cluster with the same proof idea (passing through a common refinement of two descriptions) was looked for; the nearest is the common refinement of two series in the Schreier refinement theorem, but the writer could not make the analogy exact enough to record it as a connection.

## Check record

**Mathematical audit, 10 December 2026.** Re-derived the moves, generator substitutions, and exercise arguments. Ran the existing Python check and an independent SageMath check for the finite presentations, exponent-sum invariants and homomorphism counts.

**What the script checks.** `checks/tietze.py` runs in under a second and recomputes concrete claims; it proves no general statement. It contains a free-reduction routine, a substitution routine, its own coset enumeration (used only to recompute orders of finite presented groups and to test whether a word has value $e$ in a finite presented group), permutations, and a brute-force count of homomorphisms into small groups. A claim that a word is a consequence in an *infinite* group is asserted through an explicit product of conjugates of relators, checked by free reduction; no claim of infiniteness is asserted from an enumeration that fails to close. It asserts:

- [[grp.free.pair-braid-relation-and-cyclic-group-of-order-six]]: the substitutions of Case 1 (images of $xy$, $xyx$, $yxy$; the two recoveries as free identities) and the orders and substitutions of Case 2.
- [[grp.free.trefoil-two-presentations]] and its three proofs: the image of the braid relator is $a b^{-3} a$, a conjugate of $a^2b^{-3}$; the image of $a^2b^{-3}$ is a conjugate of the braid relator; both composites are the identity in the free groups; the exponent sums; the permutations in $S_3$; the counts of homomorphisms into $C_2, C_3, C_5, C_7$ and $S_3$ agree for the two presentations.
- [[grp.free.invariants-from-presentations]], statement 3: the formula against a brute-force count for eight presentations and $p = 2, 3, 5, 7$. Statements 1 and 2 are not checked by the script.
- [[grp.free.generator-elimination]] and [[grp.free.tietze-moves-preserve-the-group]]: finite instances only (equal orders before and after), and the four free identities in the proof of statement 3 of generator elimination. These units have no `script` mark.
- The five examples: every presentation in the chains has the stated order; each added relator has value $e$ in the group before it; every substituted relator is the word printed; the certificate $ba = (b r_2^{-1} b^{-1}) r_1^{-1}$.
- The seven false statements: the orders of the finite witnesses, the counts $4$, $1$, $10$ for $D_4$ and $Q_8$ and $36$ against $28$ into $D_4$. For [[grp.free.false-infinitely-many-relators-means-not-finitely-presented]] only the first seven truncations are checked. Witness 2 of [[grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic]] (the group $\mathbb{Q}$) is a proof in the text and is not checked by the script.
- Exercises 1 to 17: every order, count, rank and substituted word in the answers. For Exercise 11 the orders for $n = 2, 3, 4$ and the two identities for $\Delta$ as certificates; for Exercise 14 all words of length at most $6$ (normal form, parity, value in the model of the infinite dihedral group) and the order of $G_w$ by enumeration for all words of length at most $4$ and one word for each further normal form; for Exercise 16 the arithmetic of the two composites and the permutation model for $2 \le m, n \le 6$; for Exercise 17 five pairs of small groups. The general arguments of Exercises 5(c), 5(d), 13 and 17 are not checked by the script; they carry `check=script` because their concrete instances are, and the doubts file says so.

**Units without a `script` mark.** The definition, the theorems [[grp.free.tietze-moves-preserve-the-group]], [[grp.free.generator-elimination]], [[grp.free.tietze]], [[grp.free.finitely-presented-on-any-generators]], and all their proofs, and the proof of [[grp.free.invariants-from-presentations]]: these are general arguments with no concrete claim the script could settle.

**Objections resolved.** Distinguished the bound on the number of moves from the lengths of substituted relators. Corrected the elementary move count, the range of deficiencies, and the use of finiteness in the homomorphism-count argument. Checked the quoted Fibonacci group and undecidability claims against references.

**Departures from the plan.**

1. *Order of the statements.* Generator elimination is stated and proved before Tietze's theorem, because the proof of Tietze's theorem for presentations with symbols in common renames generators, and renaming is an elimination (statement 4).
2. *Tietze's theorem is stated with a supplement*: the moves can be chosen so that their move isomorphisms compose to any given isomorphism. The plan's gist has only the equivalence.
3. *Generator elimination has four statements* where the plan has one: the plan's statement (1), its realisation by moves for finite $R$ (2), the form "occurs exactly once" (3), and renaming (4). It has two proofs; the plan's slug `proof-two-tietze-moves` is kept for the proof by moves, which takes two moves for each relator, and a direct proof for arbitrary $R$ is added.
4. *Units added:* a second proof of the theorem on moves (`proof-kernel-of-the-substitution`); a separate proof of statements 2 to 4 of the trefoil theorem (`proof-models-in-z-and-s3`); statement 3 of the theorem on invariants (the formula for $C_p$); two false statements ([[grp.free.false-a-defined-generator-can-always-be-removed]], [[grp.free.false-equal-counts-on-a-few-groups-imply-isomorphic]]).
5. *The planned example "from $\langle x, y \mid xyx = yxy \rangle$ to $\langle a, b \mid a^2 = b^3 \rangle$, every move shown"* is not a separate unit: it is Proof A of the trefoil theorem.
6. *The planned non-example* says of $\langle a, b \mid aba^{-1} = b^2, bab^{-1} = a^2 \rangle$ that "no short sequence of moves is visible though one exists". The sequence is three steps long, and the lesson says so; the point made instead is that the first step adds a relator and nothing in the presentation points to it.
7. *The theorem on invariants* is stated for the counts of homomorphisms and for the largest abelian quotient as a presentation $\langle X \mid R \cup C \rangle$. Bringing that abelian presentation to a standard form in general is left to [[grp.abelian.smith-normal-form]]; here it is done only in instances.
8. *Techniques.* The plan lists `tech.eliminate-a-generator`, `tech.introduce-a-new-generator`, `tech.count-homs-to-a-finite-group`, `tech.exponent-sum` and `tech.separate-by-a-homomorphism`, none of which is in the registry. The lesson uses the registry's [[tech.change-the-presentation]] for the first two, [[tech.distinguish-by-an-invariant]] and [[tech.pin-down-a-map-by-generator-images]] for the third, [[tech.abelianise]] and [[tech.do-linear-algebra-over-fp]] for the fourth and [[tech.detect-in-a-concrete-model]] for the fifth. One technique is newly proposed, [[tech.sort-homomorphisms-by-image]].
9. *Exercise themes.* Not set as exercises: "prove each of the four moves preserves the group" (it is the theorem, proved twice); the Fibonacci presentation of $Q_8$ and the trivial group $\langle a, b \mid aba^{-1} = b^2, bab^{-1} = a^2 \rangle$ (both are examples); explicit moves for $C_2 \times C_2$ (only as Exercise 1(a)). Added beyond the themes: Exercises 2, 11, 12, 15, 16 and 17.
10. *Assumed units.* The `assumes` list is longer than the plan's six entries; each addition has its reason in the front matter.
11. *Level.* The plan's `hard` flag is false; one exercise (17) is set at level 4.
