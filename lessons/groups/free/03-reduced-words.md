---
id: lesson.grp.free.reduced-words
title: Reduced words and why the reduced form is unique
cluster: grp.free
state: draft
assumes:
  - id: grp.free.word
    reason: Letters, formal inverses of letters and of words, and the value of a word in a group are taken from there; the solutions of Exercises 14 and 16 compare values of words in S_3 and in a matrix group.
  - id: grp.free.normal-form-set
    reason: Free equivalence is the relation "joined by moves" of that definition for an empty set of relations, and the connection between reduced words and sets of normal forms is drawn in the definition of free equivalence and in Connections.
  - id: grp.foundations.monoid
    reason: The theorem on the word monoid says that words under concatenation form a monoid, and Exercise 17 builds a monoid that is not a group from a rewriting rule.
  - id: grp.foundations.invertible-element
    reason: Statement 3 of the theorem on the word monoid says which words are invertible; the solution of Exercise 17 finds an element with a right inverse and no left inverse.
  - id: grp.foundations.symmetric-group-of-set
    reason: The action proof of uniqueness makes each letter a permutation of the set of reduced words and composes these permutations; the solution of Exercise 14 computes in S_3.
  - id: grp.actions.action
    reason: Proof A remarks that its permutations of the set of reduced words become an action in the sense of that unit once the free group is available; the solution of Exercise 15 reads them so and shows that each of them preserves the tree of reduced words.
  - id: grp.foundations.group
    reason: The solutions of Exercises 14 and 16 compute values of words in a group, using only the group axioms.
  - id: grp.foundations.general-linear-group
    reason: Exercise 16 works with 2 x 2 integer matrices of determinant 1 under multiplication, and uses that they are invertible.
  - id: grp.free.cayley-graph
    reason: The theorem on the tree of reduced words and its proof use walks in a graph in the sense of that unit, traversed along labelled edges; the walk proof of uniqueness defines the walk of a word directly and draws it in that tree.
techniques: [tech.act-on-normal-forms, tech.induct-on-word-length, tech.strengthen-the-statement-to-induct, tech.choose-an-extremal-object, tech.count-by-successive-choices, tech.detect-in-a-concrete-model, tech.play-ping-pong, tech.track-a-parity-invariant, tech.take-a-minimal-counterexample]
connections:
  - from: grp.free.free-equivalence
    rel: specialises
    to: grp.free.normal-form-set
    reason: For an empty set of relations the only moves of that definition are insertions and deletions of a factor x x^-1 or x^-1 x, so "u can be turned into v by moves" is free equivalence; reduced words are then a set of normal forms in that sense, and the theorem on reduced forms adds that each word reaches only one of them.
  - from: grp.free.confluence-lemma
    rel: generalises
    to: grp.free.reduced-words
    reason: The removal system terminates, because every step shortens a word by two letters, and it is locally confluent by the diamond of the second proof; the lemma then gives the uniqueness of reduced forms, and it gives the normal forms a^m b^n of the sorting system and b^m a^n of Exercise 17 in the same way.
  - from: grp.free.reduced-words.proof-walk-in-the-tree
    rel: same-idea-as
    to: grp.free.reduced-words.proof-van-der-waerden-action
    reason: The walk proof lets each letter move a reduced word by appending at the right or cancelling the last letter, which is the action proof with the letters acting on the other side; the tree only draws it.
  - from: grp.free.reduced-words
    rel: same-idea-as
    to: grp.free.model-gives-lower-bound
    reason: Both show that different normal forms are different by finding a model in which they differ; in the action proof the model is the set of permutations of the reduced words, and in Exercise 16 it is a group of matrices.
  - from: grp.free.reduced-words-form-a-group
    rel: uses
    to: grp.free.reduced-words
    reason: Both bracketings of a product of three reduced words under concatenate-then-reduce are reduced forms of the one concatenation u v w, so they are equal by the uniqueness of reduced forms.
  - from: grp.free.cyclically-reduced-word
    rel: uses
    to: grp.free.reduced-product-length
    reason: Writing a reduced word as u c u^-1 with c cyclically reduced, and computing the length of its powers, is the cancellation at the junction applied to w times w.
  - from: grp.free.free-group-acts-freely-on-its-tree
    rel: uses
    to: grp.free.tree-of-reduced-words
    reason: The tree on which the free group acts by left multiplication is the tree of reduced words, and Exercise 15 shows that left multiplication by one letter is a graph automorphism of it with no fixed vertex.
checks:
  scripts: [checks/reduced_words.py]
  attack: {date: 2026-12-05, objections: 22, open: 0, note: "two rounds: round 1 read the whole lesson; round 2 the 14 units changed by the first fix or with an error or gap in round 1"}
---

# Reduced words and why the reduced form is unique

In any group, $x x^{-1} = e$, so a word containing the letters $x\, x^{-1}$ side by side can be shortened without changing its value. Deleting such pairs until none is left produces a *reduced* word. The free group of the next lesson is built on one fact: the reduced word at the end does not depend on which pairs were deleted first. This lesson proves that fact in four ways, and asks in general when rewriting a word by rules leads to one end result whatever choices are made.

Throughout, $X$ is a set. For each $x \in X$ take a new symbol $x^{-1}$, so that $X^{-1} = \lbrace x^{-1} : x \in X \rbrace$ is disjoint from $X$, and write $X^{\pm}$ for the union $X \cup X^{-1}$. Its members are the *letters* of [[grp.free.word]]. For a letter $y$, its formal inverse $y^{-1}$ is $x^{-1}$ if $y = x \in X$ and $x$ if $y = x^{-1}$; so $(y^{-1})^{-1} = y$, and no letter is its own formal inverse. In examples $X$ has the members $a$ and $b$ (and sometimes $c$).

## Two cases first

<!-- unit: kind=pair id=grp.free.pair-two-orders-of-cancelling check=attacked,script -->
**Two procedures that shorten words, each run in two orders.**

*Case 1: deleting inverse pairs.* Take the word $a\, b\, b^{-1} a^{-1} a\, b$ and delete, one at a time, two neighbouring letters of the form $y\, y^{-1}$, where $y$ is a letter. The word has two such places: $b\, b^{-1}$ (letters 2 and 3) and $a^{-1} a$ (letters 4 and 5).

- Delete $b\, b^{-1}$ first. This leaves $a\, a^{-1} a\, b$, which again has two such places, $a\, a^{-1}$ and $a^{-1} a$, sharing the letter $a^{-1}$. Deleting either leaves $a\, b$.
- Delete $a^{-1} a$ first. This leaves $a\, b\, b^{-1} b$, with two places $b\, b^{-1}$ and $b^{-1} b$ sharing the letter $b^{-1}$. Deleting either leaves $a\, b$.

There are four ways to proceed, and all four end at $a\, b$, where no deletion is possible.

*Case 2: two rules on words in $a$ and $b$.* Here words are made of the letters $a$ and $b$ only, with no inverses, and there are two rules: a factor $a\, b$ may be replaced by $a$, and a factor $b\, a$ may be replaced by $b$. Apply them to $a\, b\, a$.

- Replace the first two letters $a\, b$ by $a$. This leaves $a\, a$, which contains neither $a\, b$ nor $b\, a$: the procedure stops at $a\, a$.
- Replace the last two letters $b\, a$ by $b$. This leaves $a\, b$; replacing it by $a$ leaves $a$, and the procedure stops at $a$.

The same word ends at $a\, a$ or at $a$, depending on the first choice.

**Prompt.** Each procedure shortens the word at every step, so each must stop. Why does the end result depend on the choices in Case 2 and not in Case 1? Look at a word on which two different steps are possible, and ask whether the two results can be brought back to a common word.

<details>
<summary>What the two cases share, and where they differ</summary>

Both procedures stop, because each step shortens the word. They differ in what happens when two steps are possible on one word.

In Case 1 the two results can always be brought together again. If the two places share no letter, either deletion can still be made after the other, and both orders give the word with all four letters gone. If they share a letter, the word reads $\dots y\, y^{-1} y \dots$ there, and both deletions leave $\dots y \dots$: the two results are already equal. This happened twice above, at $a\, a^{-1} a$ and at $b\, b^{-1} b$.

In Case 2 the two rules overlap on $a\, b\, a$, and the two results $a\, a$ and $a\, b$ cannot be brought together: $a\, a$ admits no step, and $a\, b$ leads only to $a$.

The confluence lemma ([[grp.free.confluence-lemma]]) says that these two properties together, that every run stops and that any two one-step results can be rejoined, force one end result for every word. Case 2 shows that stopping alone is not enough, and the false statement [[grp.free.false-local-confluence-suffices]] shows that rejoining alone is not enough either.

</details>

## Statements

<!-- unit: kind=definition id=grp.free.words-over-an-alphabet check=attacked -->
**Definition (words over an alphabet; length, subwords, prefixes).** Let $A$ be a set, called the *alphabet*; its members are *letters*. A *word* over $A$ is a finite sequence $(a_1, \dots, a_n)$ of letters, $n \ge 0$, written $a_1 a_2 \cdots a_n$. Two words are equal when they have the same number of letters and the same letter in each place. The number $n$ is the *length* $\ell(w)$ of $w$. The *empty word*, with no letters, is written $\epsilon$; $\ell(\epsilon) = 0$. The set of all words over $A$ is written $A^\ast$.

- The *concatenation* of $u = a_1 \cdots a_m$ and $v = b_1 \cdots b_n$ is $uv = a_1 \cdots a_m b_1 \cdots b_n$.
- A word $v$ is a *subword* (or *factor*) of $w$ if $w = pvq$ for some words $p$ and $q$; so a subword is a block of consecutive letters of $w$. It is *proper* if $v \ne w$. The empty word is a subword of every word.
- $v$ is a *prefix* of $w$ if $w = vq$ for some word $q$, and a *suffix* if $w = pv$ for some word $p$.
- For a letter $y$ and $n \ge 0$, $y^n$ is the word $y\, y \cdots y$ with $n$ letters; $y^0 = \epsilon$.

In this lesson the alphabet is almost always $X^{\pm}$, and the set of all words over it is written $W(X) = (X^{\pm})^\ast$. These are the words of [[grp.free.word]]. For $x \in X$ and $n \ge 1$, $x^{-n}$ is the word $(x^{-1})^n$. The *formal inverse* of $w = y_1 \cdots y_n \in W(X)$ is $w^{-1} = y_n^{-1} \cdots y_1^{-1}$, with $\epsilon^{-1} = \epsilon$.

<!-- unit: kind=theorem id=grp.free.word-monoid check=attacked -->
**Proposition (the monoid of words).** Let $A$ be a set.

1. Concatenation is associative, and $\epsilon u = u \epsilon = u$ for every word $u$. So $A^\ast$ is a monoid ([[grp.foundations.monoid]]) with neutral element $\epsilon$. Moreover $\ell(uv) = \ell(u) + \ell(v)$.
2. If $A$ has at least two letters, concatenation is not commutative.
3. The only invertible element ([[grp.foundations.invertible-element]]) of $A^\ast$ is $\epsilon$.
4. Words can be cancelled: $uv = uv'$ implies $v = v'$, and $vu = v'u$ implies $v = v'$.
5. For words over $X^{\pm}$: $(uv)^{-1} = v^{-1} u^{-1}$ and $(w^{-1})^{-1} = w$.

<!-- unit: kind=definition id=grp.free.elementary-reduction check=attacked -->
**Definition (inverse pairs, removal steps, reduced words, reductions).** Let $u, v \in W(X)$.

- An *inverse pair* is a word $y\, y^{-1}$ with $y \in X^{\pm}$; that is, $x\, x^{-1}$ or $x^{-1} x$ for some $x \in X$.
- A word is *reduced* if no inverse pair is a subword of it: no two neighbouring letters are formal inverses of each other. The empty word and every word of length $1$ are reduced.
- A *removal step* (or *elementary reduction*) deletes one inverse pair from a word: it replaces $p\, y\, y^{-1} q$ by $pq$, for words $p, q$ and a letter $y$. We write $p\, y\, y^{-1} q \to pq$. A removal step is fixed by the place of the deleted pair; two different places may give the same word, as in $a\, a^{-1} a \to a$.
- A *removal sequence of length $n \ge 0$* from $u$ to $v$ is a list of words $u = w_0, w_1, \dots, w_n = v$ with $w_{i-1} \to w_i$ for each $i$, together with the place of each deletion. If one exists, $v$ is a *reduction* of $u$, or $u$ *reduces to* $v$, written $v \le u$. A word reduces to itself by the sequence of length $0$.

So a word is reduced exactly when no removal step can be applied to it.

<!-- unit: kind=definition id=grp.free.free-equivalence check=attacked -->
**Definition and proposition (insertion steps and free equivalence).** An *insertion step* replaces $pq$ by $p\, y\, y^{-1} q$, for words $p, q$ and a letter $y$: it is a removal step read backwards. Two words $u, v \in W(X)$ are *freely equivalent*, written $u \sim v$, if there is a finite list of words $u = w_0, w_1, \dots, w_n = v$ in which each $w_i$ comes from $w_{i-1}$ by a removal step or an insertion step.

Free equivalence is an equivalence relation on $W(X)$. It is reflexive, by the list with $n = 0$. It is symmetric: read the list backwards, and every removal step becomes an insertion step and every insertion step a removal step. It is transitive: a list from $u$ to $v$ followed by a list from $v$ to $w$ is a list from $u$ to $w$. So the classes of $\sim$ partition $W(X)$. If $v \le u$ then $u \sim v$, since a removal sequence is such a list.

In the language of [[grp.free.normal-form-set]], with the set of symbols $X$ and no relations, the moves are exactly the removal and insertion steps, and $u \sim v$ says that the relation $u = v$ is derived from no relations at all.

<!-- unit: kind=theorem id=grp.free.reduction-order check=attacked -->
**Proposition (reduction is a partial order).**

1. Reduction $\le$ is a partial order on $W(X)$: it is reflexive, antisymmetric and transitive.
2. If $v \le u$, then every removal sequence from $u$ to $v$ has exactly $(\ell(u) - \ell(v))/2$ steps. In particular $\ell(v) \le \ell(u)$, with equality only if $v = u$.
3. A word $w$ is *minimal* for $\le$ (that is, $v \le w$ implies $v = w$) if and only if $w$ is reduced.
4. Every word $w$ has a reduced word below it. Any removal sequence from $w$ can be continued, by deleting inverse pairs one at a time in any order, until a reduced word is reached, and this happens after at most $\ell(w)/2$ steps in all.

<!-- unit: kind=theorem id=grp.free.reduced-words check=attacked -->
**Theorem (uniqueness of the reduced form).** Every word $w \in W(X)$ reduces to exactly one reduced word. Equivalently: any two removal sequences that start at $w$ and end at reduced words end at the same word, so the order in which inverse pairs are deleted does not affect the result. This word is the *reduced form* of $w$, written $\rho(w)$.

So $\rho(w) \le w$, $\rho(w)$ is reduced, and $\rho(w) = w$ exactly when $w$ is reduced.

<!-- unit: kind=theorem id=grp.free.free-equivalence-by-reduced-form check=attacked -->
**Theorem (free equivalence is decided by the reduced form).**

1. If $w \sim \mu$ and $\mu$ is reduced, then $\mu \le w$: the word $w$ can be carried to $\mu$ by removal steps alone, with no insertions.
2. $u \sim v$ if and only if $\rho(u) = \rho(v)$. So whether two words are freely equivalent can be decided by reducing both.
3. Each class $E$ of free equivalence contains exactly one reduced word $\mu_E$, namely $\rho(w)$ for any $w \in E$. It is the least element of $E$ for $\le$ (that is, $\mu_E \le w$ for every $w \in E$), and it is the unique shortest word in $E$. Every $w \in E$ reaches $\mu_E$ by deleting inverse pairs in any order until none is left.

So the reduced words form a set of representatives for free equivalence, one in each class.

<!-- unit: kind=theorem id=grp.free.reduced-product-length check=attacked -->
**Theorem (cancellation happens at the junction).** Let $u$ and $v$ be reduced words. Among the words $c$ such that $u$ ends with $c$ and $v$ begins with $c^{-1}$ (the empty word is one), let $c$ be one of greatest length; it is the suffix of $u$ of that length, so it is unique. Write $u = u'c$ and $v = c^{-1} v'$. Then:

1. $uv$ reduces to $u'v'$ in $\ell(c)$ removal steps, and $u'v'$ is reduced;
2. $\rho(uv) = u'v'$, and $\ell(\rho(uv)) = \ell(u) + \ell(v) - 2\ell(c)$.

Statement 1 does not use the uniqueness of reduced forms; statement 2 is statement 1 together with it.

<!-- unit: kind=definition id=grp.free.rewriting-system check=attacked -->
**Definition (rewriting systems).** A *rewriting system* on a set $W$ is a relation $\to$ on $W$, read "rewrites in one step to". Write $u \to^\ast v$ if there is a chain $u = w_0 \to w_1 \to \dots \to w_n = v$ with $n \ge 0$.

- An element $w$ is *irreducible* if there is no $v$ with $w \to v$. An *irreducible form* of $w$ is an irreducible $t$ with $w \to^\ast t$.
- The system is *terminating* if there is no infinite chain $w_0 \to w_1 \to w_2 \to \cdots$.
- It is *locally confluent* if whenever $w \to u_1$ and $w \to u_2$ there is an $s$ with $u_1 \to^\ast s$ and $u_2 \to^\ast s$.

A set of *rules* $l_1 \to r_1, \dots, l_k \to r_k$, each a pair of words over an alphabet $A$, gives a rewriting system on $A^\ast$: $p\, l_i\, q \to p\, r_i\, q$ for all words $p, q$ and all $i$. The rules $y\, y^{-1} \to \epsilon$, one for each letter $y \in X^{\pm}$, give the *removal system* on $W(X)$, whose steps are the removal steps, whose relation $\to^\ast$ is $\ge$, and whose irreducible words are the reduced words.

<!-- unit: kind=theorem id=grp.free.confluence-lemma check=attacked -->
**Theorem (the confluence lemma).** In a rewriting system that is terminating and locally confluent, every element has exactly one irreducible form.

Both hypotheses are needed: [[grp.free.false-terminating-rewriting-has-unique-normal-forms]] drops local confluence and [[grp.free.false-local-confluence-suffices]] drops termination.

<!-- unit: kind=theorem id=grp.free.tree-of-reduced-words check=attacked -->
**Theorem (the tree of reduced words).** Let $T$ be the graph whose vertices are the reduced words in $W(X)$, in which two reduced words are joined by an edge when one is obtained from the other by adding one letter at the right-hand end: $r$ is joined to $ry$ whenever $ry$ is reduced. Call the edge from $r$ to $ry$ *labelled $y$*; traversed from $ry$ to $r$ it reads $y^{-1}$.

1. $T$ is a *tree*: it is connected, and it has no *cycle*, that is, no walk $v_0, v_1, \dots, v_k = v_0$ with $k \ge 3$, with $v_0, \dots, v_{k-1}$ distinct and each $v_i$ joined to $v_{i-1}$ by an edge. Every reduced word $r \ne \epsilon$ has exactly one neighbour shorter than itself, obtained by deleting its last letter. The *distance* in $T$ from $\epsilon$ to a reduced word $r$, the least number of steps of a walk joining them, is $\ell(r)$.
2. For a reduced word $r$ and a letter $y$, write $r \cdot y$ for $r'$ if $r = r' y^{-1}$, and for $ry$ otherwise. Then $r \cdot y = \rho(ry)$, and $r \cdot y$ is the neighbour of $r$ reached along the edge that reads $y$.
3. For every word $w = y_1 \cdots y_n$, the words $v_i = \rho(y_1 \cdots y_i)$ form a walk $v_0 = \epsilon, v_1, \dots, v_n$ in $T$ with $v_i = v_{i-1} \cdot y_i$, reading the letters of $w$ in order and ending at $\rho(w)$. The walk moves away from $\epsilon$ at every step, that is, $\ell(v_i) = i$ for every $i$, exactly when $w$ is reduced.

## Proofs

<!-- unit: kind=proof id=grp.free.word-monoid.proof-compare-letters of=grp.free.word-monoid check=attacked -->
**Proof of the proposition on the monoid of words.**

*Idea.* A word is a list, and each claim is a statement about which letter sits in which place.

*1.* For words $u, v, w$ of lengths $l, m, n$, both $(uv)w$ and $u(vw)$ are the word of length $l + m + n$ whose first $l$ letters are those of $u$, next $m$ those of $v$ and last $n$ those of $w$, in order. So they are equal. Concatenating with $\epsilon$ adds no letters, so $\epsilon u = u = u \epsilon$. The length of $uv$ is $\ell(u) + \ell(v)$ by the definition of concatenation.

*2.* Let $a \ne b$ be letters. The word $ab$ has first letter $a$ and $ba$ has first letter $b$, so $ab \ne ba$.

*3.* If $uv = \epsilon$, then $\ell(u) + \ell(v) = 0$, so $\ell(u) = \ell(v) = 0$ and $u = v = \epsilon$. So a word $u$ with a right inverse is $\epsilon$; and $\epsilon$ is its own inverse.

*4.* If $uv = uv'$, the two words have the same length, so $\ell(v) = \ell(v')$, and for each $i$ the letter in place $\ell(u) + i$ is the $i$-th letter of $v$ on one side and of $v'$ on the other. So $v = v'$. The other cancellation is the same with the places counted from the right-hand end.

*5.* If $u = y_1 \cdots y_m$ and $v = z_1 \cdots z_n$, then $(uv)^{-1} = z_n^{-1} \cdots z_1^{-1} y_m^{-1} \cdots y_1^{-1} = v^{-1} u^{-1}$. And $(w^{-1})^{-1}$ reverses the order of the letters twice and replaces each letter $y$ by $(y^{-1})^{-1} = y$, so it is $w$. $\blacksquare$

*Uses.* [[grp.foundations.monoid]], [[grp.foundations.invertible-element]], [[grp.free.words-over-an-alphabet]].
*Packaging.* Direct, part by part.

<!-- unit: kind=proof id=grp.free.reduction-order.proof-length-drops-by-two of=grp.free.reduction-order check=attacked -->
**Proof that reduction is a partial order.**

*Idea.* Every removal step shortens a word by exactly two letters, so the length counts the steps.

*2 first.* A removal step $p\, y\, y^{-1} q \to pq$ lowers the length by exactly $2$, by statement 1 of [[grp.free.word-monoid]]. So along a removal sequence of length $n$ from $u$ to $v$, $\ell(v) = \ell(u) - 2n$, that is, $n = (\ell(u) - \ell(v))/2$, whatever the sequence. In particular $\ell(v) \le \ell(u)$, and $\ell(v) = \ell(u)$ forces $n = 0$ and so $v = u$.

*1.* Reflexive: the sequence of length $0$ gives $u \le u$. Transitive: if $v \le u$ and $w \le v$, a removal sequence from $u$ to $v$ followed by one from $v$ to $w$ is a removal sequence from $u$ to $w$, so $w \le u$. Antisymmetric: if $v \le u$ and $u \le v$, then $\ell(v) \le \ell(u) \le \ell(v)$ by statement 2, so $\ell(u) = \ell(v)$, and statement 2 gives $u = v$.

*3.* If $w$ is reduced, no removal step applies to $w$, so the only removal sequence starting at $w$ is the one of length $0$, and $v \le w$ forces $v = w$. If $w$ is not reduced, it contains an inverse pair; deleting it gives $v \le w$ with $\ell(v) = \ell(w) - 2$, so $v \ne w$ and $w$ is not minimal.

*4.* Start from $w$, or from the end of a given removal sequence from $w$. While the current word is not reduced, delete any inverse pair in it. Each deletion lowers the length by $2$ and lengths are not negative, so after at most $\ell(w)/2$ deletions in all the current word is reduced, and it is a reduction of $w$ by transitivity. $\blacksquare$

*Uses.* [[grp.free.word-monoid]], [[grp.free.elementary-reduction]].
*Packaging.* Direct; statement 4 is a procedure that stops because a whole number decreases.

<!-- unit: kind=proof id=grp.free.reduced-words.proof-van-der-waerden-action of=grp.free.reduced-words check=attacked -->
**Proof A of uniqueness: let the letters act on the reduced words.**

*Idea.* Give every letter a permutation of the set of reduced words: put the letter in front, or cancel it against the first letter. A letter and its inverse give inverse permutations, so a word gives the same permutation as each of its reductions, and a reduced word carries $\epsilon$ to itself. So the permutation of $w$ names the reduced word below $w$.

Let $R$ be the set of reduced words. A subword of a reduced word is reduced, since an inverse pair in the subword would be an inverse pair in the word.

*The maps.* For a letter $y$ define $\sigma_y \colon R \to R$ by

$$\sigma_y(r) = \begin{cases} r' & \text{if } r = y^{-1} r' , \\ y\, r & \text{if } r \text{ does not begin with } y^{-1} . \end{cases}$$

In the first case $r'$ is a subword of $r$, so it is reduced. In the second case the only pair of neighbours in $y\,r$ that is not already in $r$ is $y$ followed by the first letter of $r$, which is not $y^{-1}$; so $y\,r$ is reduced. Hence $\sigma_y(r) \in R$.

*A letter and its inverse act inversely.* Let $r \in R$. If $r = y^{-1} r'$, then $\sigma_y(r) = r'$, and $r'$ does not begin with $y$, because $y^{-1} y$ would then be a subword of the reduced word $r$; so $\sigma_{y^{-1}}(r') = y^{-1} r' = r$, as the letter that $\sigma_{y^{-1}}$ cancels is $(y^{-1})^{-1} = y$. If $r$ does not begin with $y^{-1}$, then $\sigma_y(r) = y\, r$, which begins with $y = (y^{-1})^{-1}$, so $\sigma_{y^{-1}}(y\, r) = r$. So $\sigma_{y^{-1}} \circ \sigma_y$ is the identity of $R$. This holds for every letter, so also with $y^{-1}$ in place of $y$: $\sigma_y \circ \sigma_{y^{-1}}$ is the identity. Thus each $\sigma_y$ is a permutation of $R$ with inverse $\sigma_{y^{-1}}$, an element of the symmetric group of $R$ ([[grp.foundations.symmetric-group-of-set]]).

*Words.* For $w = y_1 \cdots y_n$ put $\sigma_w = \sigma_{y_1} \circ \sigma_{y_2} \circ \cdots \circ \sigma_{y_n}$, and $\sigma_\epsilon = \mathrm{id}_R$. Then $\sigma_{uv} = \sigma_u \circ \sigma_v$ for all words $u, v$, since both sides are the composite of the maps of the letters of $u$ followed by those of $v$, in order. If $w \to w'$ is a removal step, $w = p\, y\, y^{-1} q$ and $w' = pq$, then

$$\sigma_w = \sigma_p \circ \sigma_y \circ \sigma_{y^{-1}} \circ \sigma_q = \sigma_p \circ \sigma_q = \sigma_{w'} .$$

By induction on the length of a removal sequence, $\sigma_w = \sigma_v$ whenever $v \le w$.

*A reduced word carries $\epsilon$ to itself.* We show $\sigma_r(\epsilon) = r$ for $r \in R$, by induction on $\ell(r)$. For $r = \epsilon$, $\sigma_\epsilon(\epsilon) = \epsilon$. If $r = y_1 y_2 \cdots y_n$ with $n \ge 1$, put $r'' = y_2 \cdots y_n$, a reduced word of length $n - 1$. By induction $\sigma_{r''}(\epsilon) = r''$, so $\sigma_r(\epsilon) = \sigma_{y_1}(r'')$. The word $r''$ does not begin with $y_1^{-1}$: either it is empty, or its first letter $y_2$ is not $y_1^{-1}$ because $r$ is reduced. So $\sigma_{y_1}(r'') = y_1 r'' = r$.

*Conclusion.* By [[grp.free.reduction-order]] (statement 4), $w$ has at least one reduced word below it. If $\mu_1 \le w$ and $\mu_2 \le w$ with $\mu_1, \mu_2$ reduced, then $\sigma_{\mu_1} = \sigma_w = \sigma_{\mu_2}$, so

$$\mu_1 = \sigma_{\mu_1}(\epsilon) = \sigma_w(\epsilon) = \sigma_{\mu_2}(\epsilon) = \mu_2 . \qquad \blacksquare$$

The proof gives a formula as well: $\rho(w) = \sigma_w(\epsilon)$. Read from the right, it reduces $w$ in a single pass: start with $\epsilon$, and for each letter of $w$, from the last to the first, put it in front of the current word or cancel it against the current first letter.

*Uses.* [[grp.foundations.symmetric-group-of-set]], [[grp.free.reduction-order]], [[grp.free.elementary-reduction]]; the maps $\sigma_y$ are an action of the letters on $R$ in the sense of [[grp.actions.action]] once the free group of [[grp.free.free-group]] is available.
*Packaging.* Direct: an invariant of removal steps (the permutation $\sigma_w$) that can be read off a reduced word. The step $\sigma_r(\epsilon) = r$ is an induction on length.

<!-- unit: kind=proof id=grp.free.reduced-words.proof-diamond-lemma of=grp.free.reduced-words check=attacked -->
**Proof B of uniqueness: two deletions can always be rejoined.**

*Idea.* If two different inverse pairs of $w$ are deleted, the two results either are equal (the pairs overlap) or can both be brought to one word by deleting the other pair (the pairs are disjoint). Then induction on length lets the two reduced words below $w$ meet.

By [[grp.free.reduction-order]] (statement 4) every word has a reduced word below it, so it is enough to show that it has at most one. We prove by strong induction on $n$: for every word $w$ of length $n$, if $\mu_1 \le w$ and $\mu_2 \le w$ with $\mu_1, \mu_2$ reduced, then $\mu_1 = \mu_2$.

Let $w = y_1 \cdots y_n$, and suppose the claim holds for all shorter words. If $w$ is reduced, the only removal sequence from $w$ has length $0$, so $\mu_1 = w = \mu_2$. Otherwise neither $\mu_i$ equals $w$, so each removal sequence has a first step: $w \to w_1$ deleting the pair in places $i, i+1$, with $\mu_1 \le w_1$, and $w \to w_2$ deleting the pair in places $j, j+1$, with $\mu_2 \le w_2$. Renaming if necessary, $i \le j$. The words $w_1, w_2$ have length $n - 2$.

*Case $j = i$.* Then $w_1 = w_2$, and $\mu_1, \mu_2$ are reduced words below this word of length $n - 2$. By induction $\mu_1 = \mu_2$.

*Case $j = i + 1$: the pairs overlap.* Then $y_{i+1} = y_i^{-1}$ and $y_{i+2} = y_{i+1}^{-1} = y_i$, so $w = p\, y\, y^{-1} y\, q$ with $y = y_i$. Deleting $y\, y^{-1}$ leaves $p\, y\, q$, and deleting $y^{-1} y$ leaves $p\, y\, q$. So again $w_1 = w_2$, and induction gives $\mu_1 = \mu_2$.

*Case $j \ge i + 2$: the pairs are disjoint.* Then $w = p\, y\, y^{-1} m\, z\, z^{-1} q$ for words $p, m, q$ and letters $y, z$, and

$$w_1 = p\, m\, z\, z^{-1} q, \qquad w_2 = p\, y\, y^{-1} m\, q .$$

Deleting $z\, z^{-1}$ from $w_1$, or $y\, y^{-1}$ from $w_2$, gives the same word $w_{12} = p\, m\, q$. Let $t$ be a reduced word below $w_{12}$ ([[grp.free.reduction-order]], statement 4). Then $t \le w_1$ by transitivity. Both $t$ and $\mu_1$ are reduced words below $w_1$, which has length $n - 2$, so $t = \mu_1$ by induction. In the same way $t \le w_2$ and $\mu_2 \le w_2$ give $t = \mu_2$. So $\mu_1 = \mu_2$. $\blacksquare$

*Uses.* [[grp.free.reduction-order]], [[grp.free.elementary-reduction]].
*Packaging.* Strong induction on the length of $w$, with three cases for the relative position of the first two deletions. It is the confluence lemma ([[grp.free.confluence-lemma]]) for the removal system, with the general argument specialised: the length plays the part of termination, and the three cases are the local confluence.

<!-- unit: kind=proof id=grp.free.reduced-words.proof-cancel-the-last-insertion of=grp.free.reduced-words check=attacked -->
**Proof C of uniqueness: remove the insertions one at a time.**

*Idea.* Prove more: if $w \sim \mu$ and $\mu$ is reduced, then $w$ reaches $\mu$ by removals alone. Take a list of removals and insertions from $w$ to $\mu$ and look at the last insertion. Since $\mu$ is reduced, a later removal must destroy at least one of the two inserted letters, and whichever way it does so, the word that results is the one obtained by leaving out both the insertion and that removal. So the insertion can be cut out.

*The stronger claim.* Let $w \sim \mu$ with $\mu$ reduced. Then $\mu \le w$.

Take a list $w = w_0, w_1, \dots, w_n = \mu$ in which each step is a removal or an insertion, and argue by induction on the number $k$ of insertion steps in it. If $k = 0$, the list is a removal sequence and $\mu \le w$.

Let $k \ge 1$, and let the step from $w_{i-1}$ to $w_i$ be the last insertion: $w_{i-1} = pq$ and $w_i = p\, y\, y^{-1} q$. Call these two letters $y$ and $y^{-1}$ the *marked* letters. Every later step is a removal.

*While the marked letters survive, they stay together.* Suppose that the steps $i + 1, \dots, j - 1$ delete no marked letter. We claim $w_{j-1} = P\, y\, y^{-1} Q$ with the marked letters in the middle, where $P \le p$ and $Q \le q$, by removal sequences whose lengths add up to $j - 1 - i$. This holds for $j - 1 = i$ with $P = p$ and $Q = q$. If it holds for $w_{m-1}$ and the step to $w_m$ deletes no marked letter, that step deletes two neighbouring letters of $P\, y\, y^{-1} Q$, neither of them marked. The only pairs of neighbours that are not both in $P$ or both in $Q$ are (last letter of $P$, $y$), ($y$, $y^{-1}$) and ($y^{-1}$, first letter of $Q$), and each contains a marked letter. So the step deletes an inverse pair inside $P$ or inside $Q$, and the claim holds for $w_m$.

*Some removal destroys a marked letter.* If none of the steps $i + 1, \dots, n$ did, then $\mu = w_n = P\, y\, y^{-1} Q$ would contain the inverse pair $y\, y^{-1}$, which is impossible as $\mu$ is reduced. Let step $j$ be the first that deletes a marked letter. Then $w_{j-1} = P\, y\, y^{-1} Q$ as above, and the step deletes two neighbouring letters, at least one of them marked, that form an inverse pair. There are three possibilities.

- It deletes $y\, y^{-1}$. Then $w_j = PQ$.
- It deletes the last letter of $P$ together with $y$. These form an inverse pair, so the last letter of $P$ is $y^{-1}$: $P = P' y^{-1}$, and $w_j = P' y^{-1} Q = PQ$.
- It deletes $y^{-1}$ together with the first letter of $Q$. Then that letter is $y$: $Q = y\, Q'$, and $w_j = P\, y\, Q' = PQ$.

In every case $w_j = PQ$.

*Cut out the insertion.* Replace the steps $i, i+1, \dots, j$ of the list by the removal steps that carry $p$ to $P$, applied to the left-hand part of $pq$, followed by those that carry $q$ to $Q$, applied to the right-hand part. They lead from $w_{i-1} = pq$ to $PQ = w_j$. Then continue with the old steps $j + 1, \dots, n$. The new list goes from $w$ to $\mu$ and has $k - 1$ insertion steps, so $\mu \le w$ by the induction hypothesis.

*Uniqueness.* Every word has a reduced word below it ([[grp.free.reduction-order]], statement 4). If $\mu_1 \le w$ and $\mu_2 \le w$ are reduced, then $\mu_1 \sim w \sim \mu_2$ ([[grp.free.free-equivalence]]), so $\mu_1 \sim \mu_2$, and the stronger claim, applied to the word $\mu_1$ and the reduced word $\mu_2$, gives $\mu_2 \le \mu_1$. A reduced word is minimal for $\le$ ([[grp.free.reduction-order]], statement 3), so $\mu_2 = \mu_1$. $\blacksquare$

*Uses.* [[grp.free.elementary-reduction]], [[grp.free.free-equivalence]], [[grp.free.reduction-order]].
*Packaging.* A stronger statement, proved by induction on the number of insertion steps in a list, with an inner induction that tracks the two marked letters; then uniqueness as a corollary.

<!-- unit: kind=proof id=grp.free.reduced-words.proof-walk-in-the-tree of=grp.free.reduced-words check=attacked -->
**Proof D of uniqueness: a word is a walk, and a cancellation is a step out and back.**

*Idea.* Read a word letter by letter as a walk in the tree $T$ of [[grp.free.tree-of-reduced-words]], starting at $\epsilon$: each letter moves along the edge that reads it. Deleting an inverse pair from the word cuts a step out and straight back from the walk, which does not move its end. A reduced word walks straight out to itself.

For a reduced word $r$ and a letter $y$, let $r \cdot y$ be $r'$ if $r = r' y^{-1}$, and $ry$ otherwise. In the first case $r'$ is a prefix of $r$; in the second, $ry$ is reduced because the last letter of $r$ is not $y^{-1}$. Either way $r \cdot y$ is a reduced word joined to $r$ by an edge of $T$. (This uses only the definition of $T$, not the uniqueness being proved.)

*Going out and coming back.* For every reduced $r$ and letter $y$, $(r \cdot y) \cdot y^{-1} = r$. If $r = r' y^{-1}$, then $r \cdot y = r'$; the word $r'$ does not end with $y$, since $r$ is reduced, so $r' \cdot y^{-1} = r' y^{-1} = r$. Otherwise $r \cdot y = ry$, which ends with $y = (y^{-1})^{-1}$, so $(ry) \cdot y^{-1} = r$.

*The walk of a word.* For $w = y_1 \cdots y_n$ let $v_0 = \epsilon$ and $v_i = v_{i-1} \cdot y_i$, and let $E(w) = v_n$ be the end of this walk.

- If $w$ is reduced, then $v_i = y_1 \cdots y_i$ for each $i$, by induction on $i$: the word $v_{i-1} = y_1 \cdots y_{i-1}$ does not end with $y_i^{-1}$, since $y_{i-1} y_i$ is not an inverse pair, so the step appends $y_i$. Hence $E(w) = w$: the walk goes straight out along $w$.
- If $w = p\, y\, y^{-1} q$, the walk of $w$ follows the walk of $p$ to $v = E(p)$, steps to $v \cdot y$, and steps back to $(v \cdot y) \cdot y^{-1} = v$. After that it applies the letters of $q$ starting from $v$, exactly as the walk of $pq$ does after reaching $E(p)$. So $E(w) = E(pq)$.

So $E$ is unchanged by removal steps, and $E(w) = E(v)$ whenever $v \le w$. If $\mu_1 \le w$ and $\mu_2 \le w$ are reduced, then $\mu_1 = E(\mu_1) = E(w) = E(\mu_2) = \mu_2$. Existence is [[grp.free.reduction-order]], statement 4. $\blacksquare$

*Uses.* [[grp.free.tree-of-reduced-words]] (only the graph, for the picture), [[grp.free.reduction-order]].
*Packaging.* Direct: an invariant of removal steps (the end of the walk) that a reduced word displays.

**Comparing the four proofs.** Three ideas are at work.

- *Proofs A and D* find an invariant of removal steps that can be read off a reduced word: the permutation $\sigma_w$ in Proof A, the end of the walk in Proof D. They are one idea: Proof D lets the letters act at the right-hand end instead of the left, and draws the action as moves in the tree. This idea needs a model to be built (the set of reduced words with letters acting on it), but once built the model does more: in the next lesson the same permutations show that the reduced words form a group, with associativity inherited from composition of maps ([[grp.free.reduced-words-form-a-group]]). The same move proves the normal form for free products ([[grp.free.free-product]]).
- *Proof B* uses no model. It looks only at what two different steps do to one word, and it is the confluence lemma in a special case. It generalises to every terminating rewriting system whose overlaps can be rejoined, such as the sorting system [[grp.free.eg-sorting-system]] and the monoid of Exercise 17, where no group and no action is in sight.
- *Proof C* shows more than uniqueness: a word freely equivalent to a reduced word reaches it without insertions. It is the only one of the four that handles insertions directly, and it is the argument to reach for when a chain of moves goes up and down in length and has to be straightened. Its cost is the bookkeeping of the marked letters.

Proofs A, B and D give the stronger statement of Proof C only together with [[grp.free.free-equivalence-by-reduced-form]].

<!-- unit: kind=proof id=grp.free.confluence-lemma.proof-induction-along-rewriting of=grp.free.confluence-lemma check=attacked -->
**Proof of the confluence lemma.**

*Idea.* Induction along the rewriting relation: assume the claim for everything $w$ rewrites to in one step. Two irreducible forms of $w$ start with two first steps; local confluence joins the two first results, and the hypothesis, applied to each of them, glues the pieces together.

*Existence.* Let $w \in W$. If $w$ is irreducible, it is an irreducible form of itself. Otherwise choose $w_1$ with $w \to w_1$; if $w_1$ is not irreducible, choose $w_2$ with $w_1 \to w_2$; and so on. If this never stopped it would give an infinite chain, which termination forbids. So it stops at an irreducible $t$ with $w \to^\ast t$.

*An induction principle.* Call $w$ *good* if it has at most one irreducible form. Suppose we show: (H) every $w$ whose one-step rewrites are all good is good. Then every element is good. For if some element were not good, then by (H) each element that is not good rewrites in one step to an element that is not good; starting from one and repeatedly taking such a step would give an infinite chain, which termination forbids.

*Proof of (H).* Let every one-step rewrite of $w$ be good, and let $t_1, t_2$ be irreducible forms of $w$. If $w$ is irreducible, the only chain starting at $w$ is the one of length $0$, so $t_1 = w = t_2$. Otherwise neither $t_i$ equals $w$, so the two chains have first steps: $w \to u_1 \to^\ast t_1$ and $w \to u_2 \to^\ast t_2$. By local confluence there is an $s$ with $u_1 \to^\ast s$ and $u_2 \to^\ast s$, and by existence $s$ has an irreducible form $t$. Now $t_1$ and $t$ are both irreducible forms of $u_1$ (the second through $s$), and $u_1$ is good, so $t_1 = t$. In the same way $t_2$ and $t$ are irreducible forms of the good element $u_2$, so $t_2 = t$. Hence $t_1 = t_2$, and $w$ is good. $\blacksquare$

*Uses.* [[grp.free.rewriting-system]] and nothing else.
*Packaging.* Induction along a terminating relation (well-founded induction), justified by producing an infinite chain from a counterexample. When the system has a measure that drops at every step, such as the length of a word, this is an ordinary strong induction on the measure. Exercise 9 puts the lines of the same argument, written as a minimal counterexample, in order.

<!-- unit: kind=proof id=grp.free.free-equivalence-by-reduced-form.proof-insertion-is-undone-by-reduction of=grp.free.free-equivalence-by-reduced-form check=attacked -->
**Proof that the reduced form decides free equivalence.**

*Idea.* A removal does not change the reduced form, since the reduced form of the shorter word lies below the longer one too; an insertion is a removal read backwards. So the reduced form is constant on each class.

*One step.* Let $v$ come from $u$ by a removal step, so $v \le u$. Then $\rho(v) \le v \le u$, so $\rho(v)$ is a reduced word below $u$, and by [[grp.free.reduced-words]] it is $\rho(u)$. If instead $v$ comes from $u$ by an insertion step, then $u$ comes from $v$ by a removal step, and again $\rho(u) = \rho(v)$.

*2.* If $u \sim v$, apply the one-step fact along a list of steps from $u$ to $v$: $\rho(u) = \rho(v)$. Conversely, if $\rho(u) = \rho(v)$, then $u \sim \rho(u)$ and $\rho(v) \sim v$, because a word is freely equivalent to every reduction of it ([[grp.free.free-equivalence]]); so $u \sim v$ by transitivity.

*1.* If $w \sim \mu$ with $\mu$ reduced, then $\rho(w) = \rho(\mu) = \mu$ by statement 2 and [[grp.free.reduced-words]], so $\mu = \rho(w) \le w$.

*3.* Let $E$ be a class and $w \in E$. Then $\rho(w) \sim w$, so $\rho(w) \in E$, and it is reduced. If $\mu \in E$ is reduced, then $\mu \sim w$, so $\mu \le w$ by statement 1, and $\mu = \rho(w)$ by [[grp.free.reduced-words]]. So $\mu_E = \rho(w)$ is the only reduced word in $E$, and it does not depend on the choice of $w$. Statement 1 gives $\mu_E \le w$ for every $w \in E$. By [[grp.free.reduction-order]] (statement 2), $\ell(\mu_E) \le \ell(w)$, with equality only if $w = \mu_E$; so $\mu_E$ is the unique shortest word of $E$. Finally, deleting inverse pairs from $w$ in any order until none is left ends, by [[grp.free.reduction-order]] (statement 4), at a reduced word below $w$, which is $\rho(w) = \mu_E$. $\blacksquare$

*Uses.* [[grp.free.reduced-words]], [[grp.free.free-equivalence]], [[grp.free.reduction-order]].
*Packaging.* Direct: the reduced form is an invariant of each step, so of each class.

<!-- unit: kind=proof id=grp.free.reduced-product-length.proof-cancel-at-the-junction of=grp.free.reduced-product-length check=attacked -->
**Proof that cancellation happens at the junction.**

*Idea.* Inside $u$ and inside $v$ nothing cancels, since both are reduced, so all cancellation in $uv$ happens where they meet. Cancel the longest possible block there; the two letters that then meet are not inverse, or the block could have been longer.

The words $c$ with $u = u'c$ and $v = c^{-1}v'$ for some $u'$ and $v'$ include $\epsilon$, and each has length at most $\ell(u)$, so one of greatest length exists. A suffix of $u$ is fixed by its length, so $c$ is unique, and $u'$ and $v'$ are then fixed by cancellation ([[grp.free.word-monoid]], statement 4).

*$uv$ reduces to $u'v'$ in $\ell(c)$ steps.* By induction on $\ell(c)$ we show $c\, c^{-1} \ge \epsilon$ in $\ell(c)$ steps. If $c = \epsilon$ there is nothing to do. If $c = d\, z$ with $z$ a letter, then $c^{-1} = z^{-1} d^{-1}$ ([[grp.free.word-monoid]], statement 5), and $c\, c^{-1} = d\, z\, z^{-1} d^{-1} \to d\, d^{-1}$, which reduces to $\epsilon$ in $\ell(d) = \ell(c) - 1$ further steps. Applying these steps in the middle of $u'\, c\, c^{-1} v'$ gives a removal sequence from $uv$ to $u'v'$ with $\ell(c)$ steps.

*$u'v'$ is reduced.* Two neighbouring letters of $u'v'$ are both in $u'$, or both in $v'$, or they are the last letter $z$ of $u'$ and the first letter $z'$ of $v'$. In the first case they are neighbours in $u$, since $u'$ is a prefix of $u$, so they are not an inverse pair; likewise in the second case, with $v$. In the third case suppose $z' = z^{-1}$. Then $u = u''\, z\, c$ and $v = c^{-1} z^{-1} v''$ for some $u''$ and $v''$, and $c^{-1} z^{-1} = (z\, c)^{-1}$. So $u$ ends with $zc$ and $v$ begins with $(zc)^{-1}$, and $zc$ is longer than $c$, against the choice of $c$. So $z' \ne z^{-1}$, and $u'v'$ is reduced. This proves statement 1, without using the uniqueness of reduced forms.

*Statement 2.* $u'v'$ is a reduced word below $uv$, so it is $\rho(uv)$ by [[grp.free.reduced-words]], and its length is $(\ell(u) - \ell(c)) + (\ell(v) - \ell(c))$. $\blacksquare$

*Uses.* [[grp.free.word-monoid]], [[grp.free.elementary-reduction]], and for statement 2 [[grp.free.reduced-words]].
*Packaging.* Direct, with an extremal choice (the longest $c$) and a contradiction with that choice.

<!-- unit: kind=proof id=grp.free.tree-of-reduced-words.proof-unique-shorter-neighbour of=grp.free.tree-of-reduced-words check=attacked -->
**Proof that the reduced words form a tree.**

*Idea.* Every reduced word is joined to $\epsilon$ through its prefixes, and every non-empty one has exactly one shorter neighbour. On a cycle, a vertex of greatest length would need two different shorter neighbours.

*Edges change the length by one.* An edge joins $r$ and $ry$, whose lengths differ by exactly $1$.

*Connected.* Let $r = y_1 \cdots y_n$ be reduced. Its prefixes $y_1 \cdots y_i$ are subwords of $r$, hence reduced, and each is joined to the next by the edge labelled $y_{i+1}$. So $\epsilon, y_1, y_1 y_2, \dots, r$ is a walk from $\epsilon$ to $r$. Any two vertices are joined by a walk through $\epsilon$.

*Distance from $\epsilon$.* The walk through the prefixes of $r$ has $\ell(r)$ steps. A walk from $\epsilon$ to $r$ with $k$ steps changes the length by $1$ at each step, so $\ell(r) \le k$. So the distance from $\epsilon$ to $r$ is $\ell(r)$.

*One shorter neighbour.* A neighbour $s$ of $r$ with $\ell(s) < \ell(r)$ satisfies $r = s\, y$ for a letter $y$, so $s$ is $r$ with its last letter deleted. That word is reduced (a prefix of $r$) and is joined to $r$. So a non-empty reduced word has exactly one shorter neighbour, and $\epsilon$ has none.

*No cycle.* Suppose $v_0, v_1, \dots, v_k = v_0$ were a cycle, $k \ge 3$. Indices are taken modulo $k$. Choose $m$ with $\ell(v_m)$ as large as possible. The vertices $v_{m-1}$ and $v_{m+1}$ are neighbours of $v_m$, of length at most $\ell(v_m)$; as lengths of neighbours differ by $1$, both have length $\ell(v_m) - 1$. So both are the unique shorter neighbour of $v_m$, and $v_{m-1} = v_{m+1}$. But $m - 1$ and $m + 1$ are different modulo $k$, because $k \ge 3$, and the vertices $v_0, \dots, v_{k-1}$ are distinct. This contradiction shows that $T$ has no cycle. This proves statement 1.

*Statement 2.* If $r = r' y^{-1}$, then $ry = r' y^{-1} y \to r'$, and $r'$ is reduced, so $\rho(ry) = r'$ by [[grp.free.reduced-words]]; the edge from $r'$ to $r = r' y^{-1}$ is labelled $y^{-1}$ and reads $y$ when traversed from $r$ to $r'$. Otherwise $r$ is empty or its last letter is not $y^{-1}$, so $ry$ is reduced: its only pair of neighbours not already in the reduced word $r$ is the last letter of $r$ followed by $y$. So $\rho(ry) = ry$, and the edge from $r$ to $ry$ is labelled $y$. (This is also [[grp.free.reduced-product-length]] with $v = y$.)

This edge is the only edge at $r$ that reads $y$ when traversed from $r$. The edges at $r$ are the edges to longer words $rz$, which read $z$, and, if $r \ne \epsilon$, the one edge to the shorter neighbour $s$ with $r = s\, z$ (statement 1), which reads $z^{-1}$. If $r$ ends with $y^{-1}$, then $ry$ is not reduced, so no edge to a longer word reads $y$, and the edge to the shorter neighbour reads $(y^{-1})^{-1} = y$. Otherwise the edge to the shorter neighbour (if any) reads the inverse of the last letter of $r$, which is not $y$, and among the edges to longer words only the one to $ry$ reads $y$.

*Statement 3.* By induction on $i$. The word $y_1 \cdots y_i = (y_1 \cdots y_{i-1})\, y_i$ reduces to $v_{i-1}\, y_i$, by the removal steps that reduce the prefix. So $\rho(y_1 \cdots y_i) = \rho(v_{i-1} y_i)$, because the reduced form of $v_{i-1} y_i$ is a reduced word below $y_1 \cdots y_i$ ([[grp.free.reduced-words]]). By statement 2 this is $v_{i-1} \cdot y_i$, a neighbour of $v_{i-1}$. So the $v_i$ form a walk, reading $y_1, \dots, y_n$ in turn, and it ends at $v_n = \rho(w)$. By statement 1 the distance from $\epsilon$ is the length, and each step changes the length by $1$, so the walk moves away from $\epsilon$ at every step exactly when $\ell(v_i) = i$ for all $i$, that is, when $\ell(\rho(w)) = n = \ell(w)$, which by [[grp.free.reduction-order]] (statement 2) happens exactly when $w = \rho(w)$ is reduced. $\blacksquare$

*Uses.* [[grp.free.reduced-words]], [[grp.free.reduction-order]], [[grp.free.cayley-graph]] for the language of walks.
*Packaging.* Statement 1: direct for connectedness; for the absence of cycles, a contradiction from a vertex of greatest length. Statements 2 and 3: direct, the second by induction on $i$.

## Examples and false neighbours

<!-- unit: kind=example id=grp.free.eg-all-removal-sequences check=attacked,script -->
**Example (every way to reduce one word).** Let $w = a^{-1} b\, b^{-1} a\, a\, b^{-1} b$, of length $7$. Its inverse pairs are $b\, b^{-1}$ (letters 2, 3) and $b^{-1} b$ (letters 6, 7). The words reachable from $w$ by removal steps, with the steps between them, are:

$$\begin{aligned} & a^{-1} b\, b^{-1} a\, a\, b^{-1} b \;\to\; a^{-1} a\, a\, b^{-1} b \quad (\text{delete } b\, b^{-1}), \qquad a^{-1} b\, b^{-1} a\, a\, b^{-1} b \;\to\; a^{-1} b\, b^{-1} a\, a \quad (\text{delete } b^{-1} b), \\ & a^{-1} a\, a\, b^{-1} b \;\to\; a\, b^{-1} b, \qquad a^{-1} a\, a\, b^{-1} b \;\to\; a^{-1} a\, a, \qquad a^{-1} b\, b^{-1} a\, a \;\to\; a^{-1} a\, a, \\ & a\, b^{-1} b \;\to\; a, \qquad a^{-1} a\, a \;\to\; a . \end{aligned}$$

So there are five words besides $w$ itself, three removal sequences from $w$ to a reduced word, and all three end at $a$, after $(7 - 1)/2 = 3$ steps each. The two sequences through $a^{-1} a\, a\, b^{-1} b$ show the disjoint case of Proof B: deleting $a^{-1} a$ and $b^{-1} b$ in either order reaches $a$.

<!-- unit: kind=example id=grp.free.eg-van-der-waerden-steps check=attacked,script -->
**Example (the permutations of Proof A, step by step).** Take $w = b\, a^{-1} a\, b^{-1} a$. Then $\sigma_w = \sigma_b \circ \sigma_{a^{-1}} \circ \sigma_a \circ \sigma_{b^{-1}} \circ \sigma_a$, and $\sigma_w(\epsilon)$ is computed from the right:

$$\epsilon \xrightarrow{\ \sigma_a\ } a \xrightarrow{\ \sigma_{b^{-1}}\ } b^{-1} a \xrightarrow{\ \sigma_a\ } a\, b^{-1} a \xrightarrow{\ \sigma_{a^{-1}}\ } b^{-1} a \xrightarrow{\ \sigma_b\ } a .$$

The fourth step cancels: $a\, b^{-1} a$ begins with $a = (a^{-1})^{-1}$, so $\sigma_{a^{-1}}$ deletes it. The fifth also cancels: $b^{-1} a$ begins with $b^{-1}$. So $\rho(w) = a$. Deleting pairs directly agrees: $b\, a^{-1} a\, b^{-1} a \to b\, b^{-1} a \to a$.

The same five maps applied to a different start show that $\sigma_w$ is not the identity: $\sigma_a(b) = a\, b$, then $\sigma_{b^{-1}}(a\, b) = b^{-1} a\, b$, $\sigma_a(b^{-1} a\, b) = a\, b^{-1} a\, b$, $\sigma_{a^{-1}}(a\, b^{-1} a\, b) = b^{-1} a\, b$ and $\sigma_b(b^{-1} a\, b) = a\, b$. So $\sigma_w(b) = a\, b = \rho(w)\, b$, as it should be: $\sigma_w = \sigma_{\rho(w)} = \sigma_a$.

<!-- unit: kind=example id=grp.free.eg-tree-on-two-letters check=attacked -->
**Example (the tree on two letters, to radius $3$).** Let $X$ have two members $a, b$, so there are four letters. In the tree $T$, the empty word has four neighbours, $a$, $a^{-1}$, $b$ and $b^{-1}$. A reduced word $r \ne \epsilon$ ending in the letter $z$ has one shorter neighbour and three longer ones, $r y$ for the three letters $y \ne z^{-1}$. So the numbers of vertices at distance $0, 1, 2, 3$ from $\epsilon$ are $1, 4, 12, 36$, and the ball of radius $3$ has $53$ vertices. In general, with $n$ symbols the number of reduced words of length $k \ge 1$ is $2n (2n - 1)^{k-1}$: there are $2n$ choices for the first letter and $2n - 1$ for each later one, every letter except the inverse of the one before.

The word $w = a\, b\, b^{-1} b^{-1} a$ walks in $T$ through

$$\epsilon,\quad a,\quad a\, b,\quad a,\quad a\, b^{-1},\quad a\, b^{-1} a .$$

The third step goes back along the edge it just used; deleting $b\, b^{-1}$ from $w$ removes that step out and back, and leaves the walk $\epsilon, a, a\, b^{-1}, a\, b^{-1} a$ of the reduced word $a\, b^{-1} a = \rho(w)$, which moves away from $\epsilon$ at every step.

<!-- unit: kind=example id=grp.free.eg-systems-without-unique-forms check=attacked -->
**Non-examples (two rewriting systems on words in $a$ and $b$).**

*The rules $a\, b \to a$ and $b\, a \to b$.* Every step shortens a word, so the system terminates. It is not locally confluent: $a\, b\, a \to a\, a$ and $a\, b\, a \to a\, b$, and the only chain from $a\, a$ has length $0$, while $a\, b$ reaches only $a\, b$ and $a$. So $a\, b\, a$ has two irreducible forms, $a\, a$ and $a$; this is the pair of the lesson.

*The rules $a\, b \to b\, a$ and $b\, a \to a\, b$.* Here $a\, b \to b\, a \to a\, b \to \cdots$, so the system does not terminate. Every step swaps two neighbouring different letters, so it keeps the number of $a$'s and of $b$'s, and from a word any rearrangement of its letters can be reached. The irreducible words are those with no $a$ next to a $b$, namely $a^m$ and $b^m$, $m \ge 0$. A word containing both letters has no irreducible form at all.

<!-- unit: kind=example id=grp.free.eg-sorting-system check=attacked -->
**Example (a second system with unique irreducible forms: sorting).** On words in $a$ and $b$ take the single rule $b\, a \to a\, b$. Each step moves an $a$ one place to the left past a $b$.

- *It terminates.* Count the pairs of places $i < j$ with a $b$ in place $i$ and an $a$ in place $j$. A step swaps the letters in two neighbouring places from $b\, a$ to $a\, b$; this removes exactly the pair formed by those two places and changes no other pair's status. So the count drops by $1$ at each step, and a chain from a word with count $N$ has at most $N$ steps.
- *It is locally confluent.* Two occurrences of $b\, a$ cannot share a place: that would need a place holding both $a$ (as the end of the first) and $b$ (as the start of the second). So two different steps on one word act on disjoint places, and each can still be made after the other, with the same result.

By the confluence lemma ([[grp.free.confluence-lemma]]), every word has exactly one irreducible form. The irreducible words are those with no $b$ before an $a$ in neighbouring places, which means every $a$ comes before every $b$: they are $a^m b^n$. So the irreducible form of a word with $m$ letters $a$ and $n$ letters $b$ is $a^m b^n$. Here there are no inverses and no group: the lemma is about rewriting alone.

<!-- unit: kind=false-statement id=grp.free.false-terminating-rewriting-has-unique-normal-forms check=attacked,script -->
**False: "if every chain of rewrites stops, the irreducible form of a word does not depend on the order of the steps."**

*Why it is tempting.* For deleting inverse pairs it is true, and termination is the property one checks first: each step shortens the word.

*Witness.* The rules $a\, b \to a$ and $b\, a \to b$ terminate, and $a\, b\, a$ has the two irreducible forms $a\, a$ and $a$ ([[grp.free.eg-systems-without-unique-forms]]).

*Where the argument fails.* In the proof of [[grp.free.confluence-lemma]], at the step that joins the two first results $u_1 = a\, a$ and $u_2 = a\, b$ to a common $s$. No such $s$ exists. In Proof B of uniqueness the corresponding step is the overlap case, where $y\, y^{-1} y$ gives the same word whichever pair is deleted; here the overlap $a\, b\, a$ gives two different words.

<!-- unit: kind=false-statement id=grp.free.false-local-confluence-suffices check=attacked,script -->
**False: "if any two one-step rewrites of an element can be rejoined, every element has at most one irreducible form"** (the hypothesis of termination, dropped).

*Why it is tempting.* Local confluence looks like a statement about all chains, cut into pieces of length one, and it is the hypothesis that carries the work in the proof.

*Witness.* Work with words in four letters $a, b, c, d$ and the rules $a \to b$, $b \to a$, $a \to c$, $b \to d$, each replacing a single letter. Two steps at different places of a word commute: each can still be made after the other, with the same result. Two different steps at the same place start from $a$ or from $b$: from $a$ they give $b$ and $c$, and $b \to a \to c$; from $b$ they give $a$ and $d$, and $a \to b \to d$. So the system is locally confluent. But the one-letter word $a$ has the irreducible forms $c$ (by $a \to c$) and $d$ (by $a \to b \to d$), and $c \ne d$.

*Where the argument fails.* At the induction principle in the proof of [[grp.free.confluence-lemma]]: the elements that are not good (here $a$ and $b$) rewrite into each other forever, $a \to b \to a \to \cdots$, and that infinite chain is exactly what termination excludes.

<!-- unit: kind=false-statement id=grp.free.false-length-is-additive check=attacked,script -->
**False: "for reduced words $u$ and $v$, the reduced form of $uv$ has length $\ell(u) + \ell(v)$."**

*Why it is tempting.* Each of $u$ and $v$ is already as short as possible, so it seems nothing can be cancelled.

*Witness.* $u = a$, $v = a^{-1}$: both reduced, but $\rho(uv) = \epsilon$, of length $0$, not $2$.

*Where the argument fails.* The two words can cancel against each other at the junction: [[grp.free.reduced-product-length]] gives $\ell(u) + \ell(v) - 2\ell(c)$, which is $\ell(u) + \ell(v)$ only when $u$ or $v$ is empty, or the last letter of $u$ is not the inverse of the first letter of $v$.

<!-- unit: kind=false-statement id=grp.free.false-length-of-a-power check=attacked,script -->
**False: "for a reduced word $w$ and $n \ge 1$, the reduced form of $w^n$ has length $n \, \ell(w)$."**

*Why it is tempting.* It holds whenever the last letter of $w$ is not the inverse of its first letter, as for $w = a\, b$.

*Witness.* $w = a\, b\, a^{-1}$. Then $w^2 = a\, b\, a^{-1} a\, b\, a^{-1} \to a\, b\, b\, a^{-1}$, which is reduced, of length $4$, not $6$.

*Where the argument fails.* $w$ ends with $a^{-1}$ and begins with $a$, so the junction between consecutive copies of $w$ cancels. Writing $w = u\, c\, u^{-1}$ with the middle $c$ as in [[grp.free.cyclically-reduced-word]], the reduced form of $w^n$ is $u\, c^n u^{-1}$, here $a\, b^n a^{-1}$, of length $n + 2$.

<!-- unit: kind=false-statement id=grp.free.false-substitution-preserves-reducedness check=attacked,script -->
**False: "substituting reduced words for the letters of a reduced word gives a reduced word."**

*Why it is tempting.* Nothing cancels inside the substituted words, and nothing cancelled in the original word.

*Witness.* In $a\, b$, which is reduced, substitute $x\, y$ for $a$ and $y^{-1}$ for $b$ (words in symbols $x, y$; both are reduced). The result $x\, y\, y^{-1}$ is not reduced.

*Where the argument fails.* Cancellation can occur at the junction of two substituted words, between the last letter of one and the first letter of the next, and nothing about the original word prevents it: $a$ and $b$ are unrelated letters, but the words put in their place need not be.

<!-- unit: kind=false-statement id=grp.free.false-overlapping-reduced-words check=attacked,script -->
**False: "if $uv$ and $vw$ are reduced, then $uvw$ is reduced."**

*Why it is tempting.* Every pair of neighbouring letters of $uvw$ seems to lie in $uv$ or in $vw$.

*Witness.* $v = \epsilon$, $u = a$, $w = a^{-1}$: $uv = a$ and $vw = a^{-1}$ are reduced, and $uvw = a\, a^{-1}$ is not.

*Where the argument fails.* The tempting argument is right when $v$ is not empty. Two neighbouring letters of $uvw$ either lie both in $uv$ or both in $vw$, unless one is the last letter of $u$ and the other the first letter of $w$; that happens only when $v = \epsilon$. So for non-empty $v$ the statement is true.

<!-- unit: kind=false-statement id=grp.free.false-junction-rule-for-any-words check=attacked,script -->
**False: "for any words $u$ and $v$, cancelling the longest block $c$ at the junction gives the reduced form of $uv$"** (the hypothesis that $u$ and $v$ are reduced, dropped).

*Why it is tempting.* The recipe of [[grp.free.reduced-product-length]] mentions only the junction.

*Witness.* $u = a\, a^{-1}$ and $v = b$. Here $u$ does not end with $b^{-1}$, so $c = \epsilon$ and the recipe returns $u v = a\, a^{-1} b$, which is not reduced; $\rho(uv) = b$.

*Where the argument fails.* At the step "two neighbours both in $u'$ are neighbours in $u$, so not an inverse pair", which needs $u$ to be reduced. Reducing $u$ and $v$ first and then applying the recipe does give $\rho(uv)$, because $\rho(uv) = \rho(\rho(u)\rho(v))$ (Exercise 11).

## Exercises

<!-- unit: kind=exercise id=x.grp.free.reduced-words.01 form=compute marking=rule level=1 check=attacked,script -->
**Exercise 1.** (a) Find the reduced forms of
$$a\, b\, b^{-1} a^{-1} b\, a, \qquad b^{-1} a^2 b\, b^{-1} a^{-3} b, \qquad a\, b\, a^{-1} b^{-1} b\, a\, b^{-1} a^{-1} .$$
(b) List every removal sequence from $a\, a^{-1} a\, b\, b^{-1}$ to a reduced word, recording which pair is deleted at each step. How many are there, and where do they end?

<details>
<summary>Solution</summary>

**Answer.** (a) $b\, a$; $b^{-1} a^{-1} b$; $\epsilon$. (b) Four sequences, all ending at $a$.

(a) In $a\, b\, b^{-1} a^{-1} b\, a$, delete $b\, b^{-1}$ to get $a\, a^{-1} b\, a$, then $a\, a^{-1}$ to get $b\, a$, which is reduced.

The second word is $b^{-1} a\, a\, b\, b^{-1} a^{-1} a^{-1} a^{-1} b$. Delete $b\, b^{-1}$: $b^{-1} a\, a\, a^{-1} a^{-1} a^{-1} b$. Delete the middle $a\, a^{-1}$ twice: $b^{-1} a^{-1} b$, which is reduced.

In $a\, b\, a^{-1} b^{-1} b\, a\, b^{-1} a^{-1}$, delete $b^{-1} b$: $a\, b\, a^{-1} a\, b^{-1} a^{-1}$; then $a^{-1} a$: $a\, b\, b^{-1} a^{-1}$; then $b\, b^{-1}$: $a\, a^{-1}$; then $a\, a^{-1}$: $\epsilon$.

By [[grp.free.reduced-words]] any other order gives the same answers.

(b) Number the letters of $a\, a^{-1} a\, b\, b^{-1}$ from $1$ to $5$. The inverse pairs are in places $1,2$ ($a\, a^{-1}$), $2,3$ ($a^{-1} a$) and $4,5$ ($b\, b^{-1}$).

1. Places $1,2$, giving $a\, b\, b^{-1}$; then $b\, b^{-1}$, giving $a$.
2. Places $2,3$, giving $a\, b\, b^{-1}$; then $b\, b^{-1}$, giving $a$.
3. Places $4,5$, giving $a\, a^{-1} a$; then $a\, a^{-1}$, giving $a$.
4. Places $4,5$, giving $a\, a^{-1} a$; then $a^{-1} a$, giving $a$.

Each has $(5 - 1)/2 = 2$ steps, and all end at $a$. Sequences 1 and 2 pass through the same words; they differ in the place of the first deletion, an overlap $a\, a^{-1} a$.

**Techniques.** None from the registry. The reductions apply the definition of a removal step, and the list in (b) is a search through all available steps.

**Where else.** Every removal sequence is counted in the same way in [[grp.free.eg-all-removal-sequences]]; the single-pass reduction of Proof A ([[grp.free.reduced-words.proof-van-der-waerden-action]]) finds the answer without choices.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.02 form=compute marking=rule level=2 check=attacked -->
**Exercise 2.** Let $X$ have $n \ge 1$ members.

(a) How many reduced words of length at most $k$ are there? Give a closed formula, treating $n = 1$ separately.
(b) For $n = 2$, how many of the $4^4 = 256$ words of length $4$ have reduced form $\epsilon$?

<details>
<summary>Solution</summary>

**Answer.** (a) $1 + \dfrac{n\left((2n-1)^k - 1\right)}{n - 1}$ for $n \ge 2$, and $2k + 1$ for $n = 1$. (b) $28$.

(a) For $j \ge 1$, a reduced word of length $j$ is built letter by letter: $2n$ choices for the first letter, and for each later letter any of the $2n$ letters except the inverse of the letter before it, which leaves $2n - 1$ choices; every such choice gives a reduced word, and different choices give different words. So there are $2n(2n-1)^{j-1}$ reduced words of length $j$, and $1$ of length $0$. Summing the geometric series, for $n \ge 2$,

$$1 + \sum_{j=1}^{k} 2n (2n-1)^{j-1} = 1 + 2n \cdot \frac{(2n-1)^k - 1}{(2n-1) - 1} = 1 + \frac{n\left((2n-1)^k - 1\right)}{n-1} .$$

For $n = 1$ each length $j \ge 1$ contributes $2$ words ($x^j$ and $x^{-j}$), so the total is $2k + 1$. For $n = 2$, $k = 3$ the formula gives $1 + 2 \cdot 26 = 53$, the ball of radius $3$ in [[grp.free.eg-tree-on-two-letters]].

(b) By [[grp.free.tree-of-reduced-words]] (statement 3), a word $y_1 y_2 y_3 y_4$ has reduced form $\epsilon$ exactly when its walk in the tree of reduced words, starting at $\epsilon$, ends at $\epsilon$. The walk changes length by $1$ at each step and must return to length $0$ after four steps, so its lengths are $0,1,2,1,0$ or $0,1,0,1,0$.

- Lengths $0,1,2,1,0$: the first step goes to one of $4$ neighbours, the second to one of the $3$ longer neighbours of that, and the last two steps are forced (each vertex other than $\epsilon$ has one shorter neighbour). $4 \cdot 3 = 12$ walks.
- Lengths $0,1,0,1,0$: out to one of $4$ neighbours and back, twice. $4 \cdot 4 = 16$ walks.

Words of length $4$ with reduced form $\epsilon$ and walks of four steps from $\epsilon$ back to $\epsilon$ correspond one to one. Different words give different walks, since the walk records each letter as the reading of the edge it traverses. And every such walk is the walk of a word: each step goes from a vertex $r$ to a neighbour $s$, and $s = r \cdot y$ for exactly one letter $y$ (if $s = r\, y$, this $y$; if $r = s\, z$, the letter $z^{-1}$), by statement 2 of [[grp.free.tree-of-reduced-words]]; the word of these letters has this walk and, by statement 3, reduced form $\epsilon$. So the count is $12 + 16 = 28$.

**Techniques.** [[tech.count-by-successive-choices]].

**Where else.** In [[grp.free.rank]] the homomorphisms from a free group on $n$ symbols to a finite group $G$ are counted as $|G|^n$ by choosing the image of each symbol in turn; in Exercise 15 the $2n$ neighbours of a vertex of the tree are counted by the same choices as in (a).

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.03 form=prove marking=judged level=1 check=attacked -->
**Exercise 3.** Let $X$ be finite, and let $w$ and $r$ be words with $r \le w$. Prove that among the removal sequences from $w$ to $r$ there is one with the least number of steps. Is it needed that $X$ is finite? Show also that all removal sequences from $w$ that end at a reduced word and cannot be continued have the same number of steps, and say what that number is.

<details>
<summary>Solution</summary>

Every removal step shortens a word by exactly $2$ letters ([[grp.free.reduction-order]], statement 2). So every removal sequence from $w$ to $r$ has exactly $(\ell(w) - \ell(r))/2$ steps: there is only one possible number of steps, and every such sequence is one of least length. A least one exists because at least one sequence exists, as $r \le w$. Finiteness of $X$ plays no part; neither does the number of sequences, which is finite anyway (each step chooses one of fewer than $\ell(w)$ places).

A removal sequence from $w$ that cannot be continued ends at a word to which no removal step applies, that is, at a reduced word. By [[grp.free.reduced-words]] that word is $\rho(w)$, whatever the sequence. So every such sequence has $(\ell(w) - \ell(\rho(w)))/2$ steps.

**Techniques.** None from the registry. The solution reads the number of steps off the lengths, which is statement 2 of [[grp.free.reduction-order]].

**Where else.** Applied to [[grp.free.eg-sorting-system]], where each step lowers the number of pairs out of order by exactly one and the irreducible words $a^m b^n$ have none, the same count shows that every way of sorting a word takes the same number of swaps, namely the number of pairs out of order (the example itself states only an upper bound); the number of steps to reduce a permutation to the identity by adjacent transpositions, each putting one pair in order, is counted the same way in [[grp.permutations.sign]].

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.04 form=compute marking=rule level=2 check=attacked -->
**Exercise 4.** Let $u = a\, b\, a^{-1} b^{-1} a$ and $v = a^{-1} b\, a\, b^{-1} a$, both reduced.

(a) Find the longest $c$ such that $u$ ends with $c$ and $v$ begins with $c^{-1}$, then $\rho(uv)$ and its length.
(b) Find $\rho(u^{-1} v)$ and $\rho(u v^{-1})$, with their lengths.
(c) Let $w = a\, b\, a\, b^{-1} a^{-1}$. Find $\rho(w^n)$ and its length for every $n \ge 1$.

<details>
<summary>Solution</summary>

**Answer.** (a) $c = b\, a^{-1} b^{-1} a$, $\rho(uv) = a^2$, of length $2$. (b) $\rho(u^{-1} v) = a^{-1} b\, a\, b^{-1} a^{-1} a^{-1} b\, a\, b^{-1} a$, of length $10$; $\rho(u v^{-1}) = a\, b\, a^{-2} b^{-1} a$, of length $6$. (c) $\rho(w^n) = a\, b\, a^n b^{-1} a^{-1}$, of length $n + 4$.

(a) Compare the end of $u$, read backwards and inverted, with the start of $v$. The last letters of $u$, from the right, are $a, b^{-1}, a^{-1}, b, a$; their inverses are $a^{-1}, b, a, b^{-1}, a^{-1}$. The letters of $v$ are $a^{-1}, b, a, b^{-1}, a$. They agree in the first four places and differ in the fifth. So $c$ is the suffix of $u$ of length $4$, $c = b\, a^{-1} b^{-1} a$, with $u' = a$ and $v' = a$. By [[grp.free.reduced-product-length]], $\rho(uv) = u'v' = a\, a$, of length $5 + 5 - 8 = 2$.

(b) $u^{-1} = a^{-1} b\, a\, b^{-1} a^{-1}$ ends with $a^{-1}$ and $v$ begins with $a^{-1}$, which is not its inverse. So $c = \epsilon$ and $u^{-1} v$ is already reduced, of length $10$.

$v^{-1} = a^{-1} b\, a^{-1} b^{-1} a$. The inverses of the last letters of $u$, read from the right, are $a^{-1}, b, a, \dots$ and $v^{-1}$ begins $a^{-1}, b, a^{-1}$: they agree in two places. So $c = b^{-1} a$, $u' = a\, b\, a^{-1}$, $v' = a^{-1} b^{-1} a$, and $\rho(uv^{-1}) = a\, b\, a^{-1} a^{-1} b^{-1} a$, of length $10 - 4 = 6$.

(c) $w = (a\, b)\, a\, (a\, b)^{-1}$. For $n = 1$ the claim is that $w$ is reduced, which holds. Suppose $\rho(w^n) = a\, b\, a^n b^{-1} a^{-1}$. Then $\rho(w^{n+1}) = \rho(\rho(w^n)\, w)$, since $w^{n+1} = w^n w$ reduces to $\rho(w^n)\, w$ and both have the same reduced form ([[grp.free.free-equivalence-by-reduced-form]]). In $\rho(w^n)\, w = a\, b\, a^n b^{-1} a^{-1} \cdot a\, b\, a\, b^{-1} a^{-1}$ the junction cancels $b^{-1} a^{-1}$ against $a\, b$ and stops at $a^n$ against $a$ (an $a$ meets an $a$, which is not its inverse). So $\rho(w^{n+1}) = a\, b\, a^n a\, b^{-1} a^{-1} = a\, b\, a^{n+1} b^{-1} a^{-1}$. Its length is $n + 4$.

**Techniques.** None from the registry. The solution applies [[grp.free.reduced-product-length]], finding $c$ by comparing letters across the junction until they fail to cancel; (c) adds an induction on $n$.

**Where else.** The same computation of the junction decides conjugacy and computes powers in [[grp.free.cyclically-reduced-word]] and [[grp.free.free-groups-torsion-free]]; the extremal choice of $c$ is the one in the proof [[grp.free.reduced-product-length.proof-cancel-at-the-junction]].

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.05 form=true-false marking=rule level=2 check=attacked -->
**Exercise 5.** True or false? Give a proof or a witness for each. Here $u, v$ are reduced words and $w, w'$ are any words.

(a) If the last letter of $u$ is not the inverse of the first letter of $v$, then $uv$ is reduced.
(b) $\rho(w^{-1}) = \rho(w)^{-1}$.
(c) If $\rho(uv) = \epsilon$, then $v = u^{-1}$.
(d) If $w \sim w'$, then $\ell(w)$ and $\ell(w')$ have the same parity.
(e) If, for every $x \in X$, $w$ and $w'$ have the same exponent sum in $x$ (the number of letters $x$ minus the number of letters $x^{-1}$), then $w \sim w'$.
(f) If $\ell(\rho(uv)) = \ell(u) + \ell(v)$, then $\ell(\rho(vu)) = \ell(v) + \ell(u)$.

<details>
<summary>Solution</summary>

**Answer.** (a) True. (b) True. (c) True. (d) True. (e) False. (f) False.

(a) The pairs of neighbours in $uv$ are pairs of neighbours in $u$, pairs of neighbours in $v$, and the last letter of $u$ with the first letter of $v$ (when both are non-empty). The first two kinds are not inverse pairs because $u$ and $v$ are reduced, and the third is not by hypothesis.

(b) If $w = p\, y\, y^{-1} q \to pq$, then $w^{-1} = q^{-1}\, y\, y^{-1} p^{-1} \to q^{-1} p^{-1} = (pq)^{-1}$, using $(y^{-1})^{-1} = y$ and [[grp.free.word-monoid]] (statement 5). So taking formal inverses turns a removal sequence from $w$ to $\rho(w)$ into one from $w^{-1}$ to $\rho(w)^{-1}$. And $\rho(w)^{-1}$ is reduced, since its pairs of neighbours are those of $\rho(w)$, inverted and swapped, and the inverted and swapped form of a pair $z, z'$ with $z' \ne z^{-1}$ is the pair $z'^{-1}, z^{-1}$, which again is not an inverse pair. By [[grp.free.reduced-words]], $\rho(w^{-1}) = \rho(w)^{-1}$.

(c) By [[grp.free.reduced-product-length]], $0 = \ell(u) + \ell(v) - 2\ell(c)$ with $\ell(c) \le \ell(u)$ and $\ell(c) \le \ell(v)$. So $\ell(u) = \ell(v) = \ell(c)$; then $u = c$ and $v = c^{-1}$, so $v = u^{-1}$.

(d) Every removal or insertion step changes the length by $2$.

(e) Witness: $w = a\, b\, a^{-1} b^{-1}$ and $w' = \epsilon$. All exponent sums are $0$ for both. But $w$ is reduced and $w \ne \epsilon$, so $\rho(w) = w \ne \epsilon = \rho(w')$, and $w \not\sim w'$ by [[grp.free.free-equivalence-by-reduced-form]]. (The converse of (e) is true: a step changes no exponent sum.)

(f) Witness: $u = a\, b$, $v = a^{-1}$. Then $uv = a\, b\, a^{-1}$ is reduced, of length $3 = 2 + 1$, but $vu = a^{-1} a\, b$ has reduced form $b$, of length $1$.

**Techniques.** None from the registry. Each part applies the definitions or [[grp.free.reduced-product-length]] directly, and (e) and (f) are settled by a small witness.

**Where else.** Part (e) shows that exponent sums, which free equivalence preserves, do not decide it; Exercise 14 separates the same two words through $S_3$, and [[grp.free.free-group-small-rank]] uses $S_3$ in the same way. Part (f) is the difference between reduced and cyclically reduced words in [[grp.free.cyclically-reduced-word]].

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.06 form=example-hunt marking=rule level=2 check=attacked -->
**Exercise 6.** Find reduced words with the stated properties, or show that none exist.

(a) $\ell(u) = 3$, $\ell(v) = 4$ and $\ell(\rho(uv)) = 1$.
(b) $\ell(u) = \ell(v) = 3$ and $\ell(\rho(uv)) = 3$.
(c) $u \ne \epsilon$ and $\ell(\rho(u^2)) \le \ell(u)$.

<details>
<summary>Solution</summary>

**Answer.** (a) For example $u = a\, b\, a$ and $v = a^{-1} b^{-1} a^{-1} b$. (b) None. (c) None.

(a) By [[grp.free.reduced-product-length]], $1 = 3 + 4 - 2\ell(c)$ forces $\ell(c) = 3$, so $c = u$ and $v = u^{-1} y$ for a letter $y$ that is not the inverse of the last letter of $u^{-1}$. With $u = a\, b\, a$, $u^{-1} = a^{-1} b^{-1} a^{-1}$, and $y = b$ works: $v = a^{-1} b^{-1} a^{-1} b$ is reduced and $\rho(uv) = b$.

(b) $\ell(\rho(uv)) = 3 + 3 - 2\ell(c)$ is even, so it is never $3$.

(c) Let $u = y_1 \cdots y_n$ with $n \ge 1$, and let $c$ be the longest block with $u = u'c$ and $u = c^{-1} v'$; put $k = \ell(c)$. Then $\ell(\rho(u^2)) = 2n - 2k$, which is at most $n$ exactly when $2k \ge n$. Suppose $2k \ge n$. Since $c = y_{n-k+1} \cdots y_n$ and $c^{-1} = y_1 \cdots y_k$, comparing letters gives $y_i = y_{n+1-i}^{-1}$ for $1 \le i \le k$. If $n = 2m$ is even, then $k \ge m$, and $i = m$ gives $y_m = y_{m+1}^{-1}$, an inverse pair in $u$. If $n = 2m + 1$ is odd, then $k \ge m + 1$, and $i = m + 1$ gives $y_{m+1} = y_{m+1}^{-1}$, but no letter is its own inverse. Both are impossible. So $2k \le n - 1$ and $\ell(\rho(u^2)) \ge n + 1 > \ell(u)$ for every non-empty reduced $u$.

**Techniques.** [[tech.track-a-parity-invariant]] in (b): the length formula changes the sum $\ell(u) + \ell(v)$ by the even number $2\ell(c)$, so the parity of the length is carried through the product. Parts (a) and (c) read the same formula of [[grp.free.reduced-product-length]]; (c) compares letters from the two ends of $u$.

**Where else.** Part (c) is the first step towards the fact that a free group has no elements of finite order other than $e$ ([[grp.free.free-groups-torsion-free]]); the parity in (b) is the homomorphism onto a group of order $2$ of Exercise 13.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.07 form=fill-step marking=rule level=1 check=attacked -->
**Exercise 7.** Here is part of a proof that two removal steps on one word can be rejoined. Supply the missing case.

*Let $w = y_1 \cdots y_n$, and let two removal steps delete the inverse pairs in places $i, i+1$ and $j, j+1$, with $i < j$, giving $w_1$ and $w_2$. If $j \ge i + 2$, the pairs share no place; deleting the second pair from $w_1$ and the first from $w_2$ gives the same word, so $w_1$ and $w_2$ both reach it in one step.* [Missing case: $j = i + 1$.] *In every case, then, $w_1$ and $w_2$ reach a common word.*

<details>
<summary>Solution</summary>

**Answer.** If $j = i + 1$, then $y_{i+1} = y_i^{-1}$ (the first pair is an inverse pair) and $y_{i+2} = y_{i+1}^{-1} = y_i$ (so is the second). So $w = p\, y\, y^{-1} y\, q$ with $y = y_i$, $p = y_1 \cdots y_{i-1}$ and $q = y_{i+3} \cdots y_n$. Deleting $y\, y^{-1}$ leaves $p\, y\, q$, and deleting $y^{-1} y$ leaves $p\, y\, q$. So $w_1 = w_2$, and they reach a common word in no steps.

**Techniques.** None from the registry. The case is settled by writing out the three letters involved.

**Where else.** This is the overlap case of Proof B, [[grp.free.reduced-words.proof-diamond-lemma]]; in the sorting system [[grp.free.eg-sorting-system]] overlaps cannot occur at all, and in [[grp.free.eg-systems-without-unique-forms]] the overlap $a\, b\, a$ is exactly where rejoining fails.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.08 form=find-flaw marking=rule level=2 check=attacked -->
**Exercise 8.** The following argument claims to prove that a word cannot reduce to two different reduced words. Exactly one step is wrong. Which, and why?

1. We use induction on $\ell(w)$. Let $\mu_1 \le w$ and $\mu_2 \le w$ be reduced.
2. If $w$ is reduced, then $\mu_1 = w = \mu_2$.
3. Otherwise the two removal sequences have first steps $w \to w_1$ and $w \to w_2$, deleting inverse pairs $P_1$ and $P_2$ of $w$, with $\mu_1 \le w_1$ and $\mu_2 \le w_2$.
4. If $P_1$ and $P_2$ are in the same places, then $w_1 = w_2$, and the induction hypothesis for $w_1$ gives $\mu_1 = \mu_2$.
5. Otherwise the pair $P_1$ is still a subword of $w_2$, in the places it had in $w$ less any shift caused by deleting $P_2$, and likewise $P_2$ is still a subword of $w_1$.
6. Deleting $P_1$ from $w_2$ and $P_2$ from $w_1$ gives the same word $w_{12}$: $w$ with the letters of both pairs deleted.
7. Let $t$ be a reduced word below $w_{12}$. Then $t \le w_1$ and $\mu_1 \le w_1$, so $t = \mu_1$ by the induction hypothesis; likewise $t = \mu_2$. So $\mu_1 = \mu_2$.

<details>
<summary>Solution</summary>

**Answer.** Step 5 is wrong.

When $P_1$ and $P_2$ are in different places they may still share a letter. Then $w$ reads $\dots y\, y^{-1} y \dots$ there, with $P_1 = y\, y^{-1}$ and $P_2 = y^{-1} y$, and deleting $P_2$ removes a letter of $P_1$: $P_1$ is no longer a subword of $w_2$ in those places, and step 6 has no meaning. For example, in $w = a\, a^{-1} a$, deleting $a^{-1} a$ leaves $a$, which contains no inverse pair at all. The rest of the argument is sound, and the gap is closed by a separate case: when the pairs overlap, $w_1 = w_2$ (both are $\dots y \dots$), and the induction hypothesis applies as in step 4. That is the overlap case of Proof B ([[grp.free.reduced-words.proof-diamond-lemma]]).

**Techniques.** None from the registry. The flaw is found by testing the claim of step 5 on the smallest word where two inverse pairs share a letter.

**Where else.** The same oversight, that one step can destroy the place where another would act, is where the system of [[grp.free.false-terminating-rewriting-has-unique-normal-forms]] breaks; the proof of associativity in [[grp.free.reduced-words-form-a-group]] must likewise allow for cancellation that runs through a whole middle factor and destroys the junction it started from.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.09 form=order-lines marking=rule level=2 check=attacked -->
**Exercise 9.** Here are lines of a proof that in a terminating, locally confluent rewriting system no element has two different irreducible forms. Put the lines that belong in order. Two lines do not belong.

- **A.** So $t_1 = t_2$, a contradiction; hence $N$ is empty.
- **B.** If every element of $N$ rewrote in one step to an element of $N$, then starting in $N$ and always stepping into $N$ would give an infinite chain of rewrites, which termination forbids. So some $w \in N$ has all its one-step rewrites outside $N$.
- **C.** Since $w$ rewrites in one step to $u_1$ and to $u_2$, and the system is locally confluent, $u_1 = u_2$.
- **D.** By local confluence there is an $s$ with $u_1 \to^\ast s$ and $u_2 \to^\ast s$, and by termination $s$ has an irreducible form $t$.
- **E.** Let $N$ be the set of elements with two different irreducible forms, and suppose $N$ is not empty.
- **F.** Now $u_1 \notin N$, and $u_1$ has the irreducible forms $t_1$ and $t$ (the second through $s$), so $t_1 = t$. In the same way $u_2 \notin N$ gives $t_2 = t$.
- **G.** For this $w$ take irreducible forms $t_1 \ne t_2$. An irreducible element has only itself as an irreducible form, so $w$ is not irreducible, and the chains to $t_1$ and $t_2$ have first steps $w \to u_1 \to^\ast t_1$ and $w \to u_2 \to^\ast t_2$.
- **H.** By induction on the length of $w$, the elements $u_1$ and $u_2$ have unique irreducible forms.

<details>
<summary>Solution</summary>

**Answer.** E, B, G, D, F, A. Lines C and H do not belong.

E sets up the set $N$ of bad elements, B picks a bad element all of whose one-step rewrites are good, G gives it two different irreducible forms and the first steps towards them, D joins the two first results, F uses that $u_1$ and $u_2$ are good, and A draws the contradiction. Line C is false: local confluence joins $u_1$ and $u_2$ further on, it does not make them equal (in the removal system, $w = a\, a^{-1} b\, b^{-1}$ has two different one-step rewrites, $b\, b^{-1}$ and $a\, a^{-1}$). Line H does not belong because an abstract rewriting system has no length; the role of an induction on length is played by line B, which needs only termination.

**Techniques.** [[tech.take-a-minimal-counterexample]]: line B chooses a counterexample all of whose one-step rewrites satisfy the statement, that is, a counterexample that is minimal with respect to the rewriting relation rather than with respect to a size such as the order of a group. The order of the lines is found by following which line introduces each symbol: the set $N$, then $w$, then $t_1, t_2, u_1, u_2$, then $s$ and $t$.

**Where else.** The same argument, with length in place of termination, is Proof B, [[grp.free.reduced-words.proof-diamond-lemma]]; the induction principle in the proof of [[grp.free.confluence-lemma]] makes the same choice, and [[grp.solvable.hall-existence]] takes a minimal counterexample by the order of the group.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.10 form=compute marking=rule level=2 check=attacked -->
**Exercise 10.** Each of the following is a set of rules on words in the letters $a$ and $b$ (no inverses). For each, say whether the rewriting system is terminating and whether it is locally confluent, and describe its irreducible words. For (i) and (iii), say also whether "$u \to^\ast v$" is a partial order on words.

(i) $a\, b \to b\, a$. (ii) $a\, a \to b$ and $b\, b \to a$. (iii) $a\, b \to b\, a$ and $b\, a \to a\, b$. (iv) $a\, b\, a \to b$.

<details>
<summary>Solution</summary>

**Answer.**

| System | Terminating | Locally confluent | Irreducible words |
|---|---|---|---|
| (i) | yes | yes | $b^m a^n$, $m, n \ge 0$ |
| (ii) | yes | no | the words with no two equal neighbouring letters |
| (iii) | no | yes | $a^m$ and $b^m$, $m \ge 0$ |
| (iv) | yes | no | the words with no subword $a\, b\, a$ |

In (i) "$\to^\ast$" is a partial order; in (iii) it is not.

(i) Each step moves a $b$ one place to the left past an $a$. The number of pairs of places $i < j$ with $a$ in place $i$ and $b$ in place $j$ drops by exactly $1$ at each step, as in [[grp.free.eg-sorting-system]] with the letters exchanged, so the system terminates. Two occurrences of $a\, b$ cannot share a place (the shared place would hold both $b$ and $a$), so two different steps act on disjoint places and commute: locally confluent. A word with no subword $a\, b$ has every $b$ before every $a$: it is $b^m a^n$. "$\to^\ast$" is reflexive and transitive by definition, and antisymmetric: if $u \to^\ast v$ and $v \to^\ast u$ then the count is at least as large at $v$ as at $u$ and conversely, so both chains have $0$ steps and $u = v$.

(ii) Each step shortens the word, so the system terminates. The word $a\, a\, a$ rewrites to $b\, a$ (first two letters) and to $a\, b$ (last two). Both are irreducible and different, so no $s$ joins them: not locally confluent. The irreducible words are those containing neither $a\, a$ nor $b\, b$: $\epsilon$ and the alternating words $a\, b\, a \cdots$ and $b\, a\, b \cdots$.

(iii) $a\, b \to b\, a \to a\, b \to \cdots$ is an infinite chain: not terminating. Every step swaps two neighbouring different letters, and adjacent swaps reach every rearrangement of a word's letters. Two one-step rewrites of $w$ are rearrangements of $w$, so each reaches the other: locally confluent. The irreducible words have no $a$ next to $b$: $a^m$ and $b^m$. "$\to^\ast$" is not antisymmetric: $a\, b \to^\ast b\, a$ and $b\, a \to^\ast a\, b$ with $a\, b \ne b\, a$. So it is not a partial order.

(iv) Each step shortens the word by $2$: terminating. The word $a\, b\, a\, b\, a$ rewrites to $b\, b\, a$ (first three letters) and to $a\, b\, b$ (last three). Neither contains $a\, b\, a$, so both are irreducible, and they are different: not locally confluent. The irreducible words are by definition those with no subword $a\, b\, a$.

**Techniques.** None from the registry. Each part checks the two hypotheses of [[grp.free.confluence-lemma]] directly: a measure that drops at every step for termination, and the overlaps of the left-hand sides for local confluence.

**Where else.** Overlaps of left-hand sides are where confluence was checked for the removal system in [[grp.free.reduced-words.proof-diamond-lemma]]; for a group given by a presentation, the word problem ([[grp.free.word-problem]]) asks for a procedure of this kind that decides which words have value $e$.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.11 form=prove marking=judged level=2 check=attacked -->
**Exercise 11.** Prove that free equivalence respects concatenation: if $u_1 \sim u_2$ and $v_1 \sim v_2$, then $u_1 v_1 \sim u_2 v_2$. Deduce that $\rho(uv) = \rho(\rho(u)\, \rho(v))$ for all words $u$ and $v$.

<details>
<summary>Solution</summary>

*A step on one factor is a step on the product.* If $u'$ comes from $u$ by a removal step, $u = p\, y\, y^{-1} q$ and $u' = pq$, then $uv = p\, y\, y^{-1} (qv)$ and $u'v = p\, (qv)$, so $u'v$ comes from $uv$ by a removal step. Likewise for an insertion step, and likewise for steps on the right-hand factor: if $v = p\, y\, y^{-1} q$ and $v' = pq$, then $uv = (up)\, y\, y^{-1} q$ and $uv' = (up)\, q$.

*The congruence.* Take a list of steps from $u_1$ to $u_2$ and apply each step to the left-hand factor of $u_1 v_1$: this is a list of steps from $u_1 v_1$ to $u_2 v_1$, so $u_1 v_1 \sim u_2 v_1$. In the same way a list from $v_1$ to $v_2$, applied to the right-hand factor, gives $u_2 v_1 \sim u_2 v_2$. By transitivity ([[grp.free.free-equivalence]]), $u_1 v_1 \sim u_2 v_2$.

*The formula.* $u \sim \rho(u)$ and $v \sim \rho(v)$, so $uv \sim \rho(u)\, \rho(v)$, and by [[grp.free.free-equivalence-by-reduced-form]] the two words have the same reduced form. $\blacksquare$

The formula says that "concatenate, then reduce" on reduced words computes the reduced form of the concatenation of any words representing them. That is the operation of the free group.

**Techniques.** None from the registry. The proof checks that each kind of step is compatible with concatenation and then chains the steps.

**Where else.** The formula is what makes the product of [[grp.free.reduced-words-form-a-group]] well defined on classes, and the same compatibility of moves with concatenation lets a presentation define a group in [[grp.free.presentation]].

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.12 form=prove marking=judged level=2 check=attacked -->
**Exercise 12.** For $x \in X$ and a non-zero integer $e$, write $x^e$ for the word $x\, x \cdots x$ ($e$ letters) if $e > 0$ and $x^{-1} \cdots x^{-1}$ ($-e$ letters) if $e < 0$. Prove that a non-empty word is reduced if and only if it can be written as

$$x_1^{e_1} x_2^{e_2} \cdots x_k^{e_k}$$

with $k \ge 1$, $x_1, \dots, x_k \in X$, $x_i \ne x_{i+1}$ for $1 \le i < k$, and every $e_i$ a non-zero integer. Show that this way of writing it is unique.

<details>
<summary>Solution</summary>

Call $x$ the *symbol* of the letters $x$ and $x^{-1}$.

*If.* Two neighbouring letters of $x_1^{e_1} \cdots x_k^{e_k}$ either lie in one block $x_i^{e_i}$, where they are equal, or are the last letter of one block and the first of the next, where they have the symbols $x_i \ne x_{i+1}$. An inverse pair $y\, y^{-1}$ consists of two different letters with the same symbol, so neither case gives one. The word is non-empty because $k \ge 1$ and $e_1 \ne 0$.

*Only if.* Let $w$ be non-empty and reduced. Cut $w$ into maximal blocks of consecutive letters with the same symbol; there is at least one block, and the symbols $x_1, \dots, x_k$ of consecutive blocks differ, by maximality. Inside a block all letters are $x_i$ or $x_i^{-1}$, and two neighbours in it are not $x_i\, x_i^{-1}$ or $x_i^{-1} x_i$, because $w$ is reduced; so neighbours in a block are equal, and the block is $x_i^{e_i}$ with $e_i \ne 0$ (positive if its letters are $x_i$, negative if they are $x_i^{-1}$).

*Uniqueness.* In any expression of the stated form the blocks $x_i^{e_i}$ are exactly the maximal blocks of letters with one symbol: inside a block the symbol is constant, and consecutive blocks have different symbols. So the blocks, and with them $k$, the $x_i$ and the $e_i$, are determined by the word. $\blacksquare$

**Techniques.** None from the registry. The proof cuts the word at the places where the symbol changes and reads off the definition of reduced.

**Where else.** The same block form, with the factors taken from two groups, is the normal form of [[grp.free.free-product-normal-form]]; it is the form in which the ping-pong argument reads a word, in [[grp.free.ping-pong]] and in Exercise 16.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.13 form=prove marking=judged level=1 check=attacked -->
**Exercise 13.** Let $R_{\mathrm{even}}$ be the set of reduced words of even length. Prove that if $u, v \in R_{\mathrm{even}}$ then $\rho(uv) \in R_{\mathrm{even}}$ and $u^{-1} \in R_{\mathrm{even}}$. Is the same true of the reduced words whose length is divisible by $3$?

<details>
<summary>Solution</summary>

By [[grp.free.reduced-product-length]], $\ell(\rho(uv)) = \ell(u) + \ell(v) - 2\ell(c)$, which has the parity of $\ell(u) + \ell(v)$, so it is even when $\ell(u)$ and $\ell(v)$ are. The word $u^{-1}$ has the same length as $u$, and it is reduced (Exercise 5(b), or directly: its pairs of neighbours are those of $u$, inverted and in the opposite order).

For lengths divisible by $3$, closure under inverses still holds, by the same argument: $u^{-1}$ is reduced and has the length of $u$. Closure under the product fails. Take $u = a\, b\, a$ and $v = a^{-1} b\, a$. The longest cancelling block is $c = a$, so $\rho(uv) = a\, b\, b\, a$, of length $3 + 3 - 2 = 4$.

**Techniques.** [[tech.track-a-parity-invariant]]: the parity of the length of a reduced word is carried through the product, since cancellation removes letters two at a time.

**Where else.** In the free group the words of even length form a subgroup, of index $2$ when $X$ is non-empty (for empty $X$ the free group is trivial and the index is $1$), the kernel of the homomorphism onto a group of order $2$ that sends every letter to the element other than $e$; the sign of a permutation is a parity of the same kind, in [[grp.permutations.sign]], and Exercise 6(b) uses the same parity.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.14 form=prove marking=judged level=2 check=attacked,script -->
**Exercise 14.** Without using the uniqueness of reduced forms, prove that

(a) $a\, b\, a^{-1} b^{-1}$ is not freely equivalent to $\epsilon$;
(b) $a\, b\, a^{-1}$ is not freely equivalent to $b$;
(c) $a^2$ is not freely equivalent to $a^{-2}$.

Explain why no choice of elements of an abelian group could settle (a).

<details>
<summary>Solution</summary>

*Freely equivalent words have equal values.* Let elements $a_G, b_G$ of a group $G$ be assigned to $a$ and $b$, and let words take values as in [[grp.free.word]]. The value of an inverse pair $y\, y^{-1}$ is $y_G y_G^{-1} = e$, so inserting or deleting one in a word $p\, q$ multiplies $p_G$ and $q_G$ around an extra factor $e$ and does not change the value. Hence $u \sim v$ implies that $u$ and $v$ have the same value, in every group and for every assignment.

*(a) and (b).* Work in $S_3$, with permutations composed right to left, and assign $a \mapsto \alpha = (1\,2)$ and $b \mapsto \beta = (1\,2\,3)$. Then $\alpha^{-1} = \alpha$ and $\beta^{-1} = (1\,3\,2)$. The value of $a\, b\, a^{-1}$ is $\alpha \beta \alpha = (1\,3\,2)$: it sends $1 \mapsto 2 \mapsto 3 \mapsto 3$, $3 \mapsto 3 \mapsto 1 \mapsto 2$, $2 \mapsto 1 \mapsto 2 \mapsto 1$. This is not $\beta$, which settles (b). The value of $a\, b\, a^{-1} b^{-1}$ is $(1\,3\,2) \beta^{-1} = (1\,3\,2)(1\,3\,2) = (1\,2\,3) \ne e$, while $\epsilon$ has value $e$; this settles (a).

*(c).* Assign $a \mapsto 1$ in the group of integers under addition (and $b \mapsto 0$). Then $a^2$ has value $2$ and $a^{-2}$ has value $-2$.

*Abelian groups.* In an abelian group the value of $a\, b\, a^{-1} b^{-1}$ is $a_G b_G a_G^{-1} b_G^{-1} = a_G a_G^{-1} b_G b_G^{-1} = e$, whatever $a_G$ and $b_G$ are. So it has the same value as $\epsilon$, and the test cannot tell them apart. $\blacksquare$

**Techniques.** [[tech.detect-in-a-concrete-model]].

**Where else.** The same test separates elements of groups given by presentations in [[grp.free.von-dyck]] and [[grp.free.presentation]]; with the free group in hand it shows that $F(a, b)$ is not abelian, in [[grp.free.free-group-small-rank]].

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.15 form=prove marking=judged level=3 check=attacked -->
**Exercise 15.** Let $X$ have $n$ members, and let $T$ be the tree of reduced words. For a letter $y$ define $\lambda_y(r) = \rho(y\, r)$ on reduced words $r$.

(a) Prove that every vertex of $T$ has exactly $2n$ neighbours.
(b) Prove that $\lambda_y$ is a bijection from the vertices of $T$ to themselves that carries neighbours to neighbours, and whose inverse does too.
(c) Prove that $\lambda_y$ fixes no vertex and carries no edge to itself.

<details>
<summary>Solution</summary>

(a) The neighbours of $\epsilon$ are the $2n$ words of one letter. Let $r \ne \epsilon$ end with the letter $z$. Its neighbours are its one shorter neighbour, $r$ less its last letter ([[grp.free.tree-of-reduced-words]], statement 1), and the words $r\, y$ that are reduced, which are those with $y \ne z^{-1}$: $2n - 1$ of them, all different and all longer than $r$. So $r$ has $1 + (2n - 1) = 2n$ neighbours.

(b) $\lambda_y$ is the map $\sigma_y$ of Proof A of uniqueness: if $r$ begins with $y^{-1}$, then $y\, r \to$ ($r$ less its first letter), which is reduced; otherwise $y\, r$ is reduced. So it is a permutation of the reduced words with inverse $\lambda_{y^{-1}}$ ([[grp.free.reduced-words.proof-van-der-waerden-action]]).

Let $r$ and $r\, z$ be neighbours, $r\, z$ reduced. By Exercise 11, $\rho(y\, r\, z) = \rho(\rho(y\, r)\, z) = \rho(s\, z)$ with $s = \lambda_y(r)$. By statement 2 of [[grp.free.tree-of-reduced-words]], $\rho(s\, z) = s \cdot z$ is a neighbour of $s$. So $\lambda_y(r\, z)$ is a neighbour of $\lambda_y(r)$. The same holds for $\lambda_{y^{-1}}$, the inverse.

(c) $\lambda_y(r) = \rho(y\, r)$ has length $\ell(r) + 1$ or $\ell(r) - 1$ by [[grp.free.reduced-product-length]] (with $c$ empty or a single letter), so $\lambda_y(r) \ne r$. Suppose $\lambda_y$ carried the edge with ends $r, s$ to itself. It moves every vertex, so $\lambda_y(r) = s$ and $\lambda_y(s) = r$, and then $\rho(y\, y\, r) = \rho(y\, \rho(y\, r)) = \lambda_y(s) = r$, using Exercise 11 for the first equality. So $y\, y\, r \sim r$. Concatenating with $r^{-1}$ on the right (Exercise 11 again) gives $y\, y\, r\, r^{-1} \sim r\, r^{-1}$. Now $r\, r^{-1} \sim \epsilon$ (it reduces to $\epsilon$ from the middle outwards), so by Exercise 11 once more $y\, y\, r\, r^{-1} \sim y\, y\, \epsilon = y\, y$. Chaining by transitivity, $y\, y \sim y\, y\, r\, r^{-1} \sim r\, r^{-1} \sim \epsilon$, so $y\, y \sim \epsilon$. But $y\, y$ is reduced and not empty, so it is not freely equivalent to $\epsilon$ ([[grp.free.free-equivalence-by-reduced-form]]). This contradiction shows that no edge is carried to itself. $\blacksquare$

**Techniques.** [[tech.act-on-normal-forms]]: the maps $\lambda_y$ are the action of the letters on the reduced words, and the solution checks that this action respects the tree.

**Where else.** This is the case of a single letter of the fact that, once the free group is available, it acts on its tree by automorphisms, freely and without inverting an edge ([[grp.free.free-group-acts-freely-on-its-tree]]). Only "by automorphisms" follows from the letters, by composing the maps $\lambda_y$; freeness and the absence of inversions need (c) for every non-empty reduced word $w$ in place of $y$. The argument of (c) carries over, with one change: in place of "$y\, y$ is reduced and not empty" it needs $\rho(w\, w) \ne \epsilon$, which holds because a non-empty reduced word is not equal to its formal inverse (it would have a letter equal to its own inverse in the middle, or an inverse pair there). The action of the whole group on its tree is the starting point of [[grp.free.nielsen-schreier]]; the tree is the Cayley graph of the free group, in the sense of [[grp.free.cayley-graph]].

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.16 form=explore marking=judged level=3 check=attacked -->
**Exercise 16.** Let $X$ have the two members $a, b$, and assign to them the integer matrices

$$A = \begin{pmatrix} 1 & 2 \\ 0 & 1 \end{pmatrix}, \qquad B = \begin{pmatrix} 1 & 0 \\ 2 & 1 \end{pmatrix} .$$

Write $M(w)$ for the value of a word $w$, a product of $A$, $B$ and their inverses. Matrices act on column vectors $(x, y)$ of real numbers.

(a) Compute $A^k$ and $B^k$ for every integer $k$.
(b) Let $P = \lbrace (x, y) : |x| > |y| \rbrace$ and $Q = \lbrace (x, y) : |x| < |y| \rbrace$. Show that for $k \ne 0$, $A^k$ carries $Q$ into $P$ and $B^k$ carries $P$ into $Q$.
(c) Deduce that $M(w) \ne I$ for every non-empty reduced word $w$.
(d) Deduce another proof that a word in $a$ and $b$ cannot reduce to two different reduced words.
(e) What goes wrong if $2$ is replaced by $1$ in $A$ and $B$?

<details>
<summary>Solution</summary>

(a) $A^k = \begin{pmatrix} 1 & 2k \\ 0 & 1 \end{pmatrix}$ and $B^k = \begin{pmatrix} 1 & 0 \\ 2k & 1 \end{pmatrix}$, for $k \ge 0$ by induction on $k$, multiplying by $A$ or $B$ once more; and for $k < 0$ because the matrix with $-2|k|$ is inverse to the one with $2|k|$ (their product is $I$).

(b) $A^k (x, y) = (x + 2ky, y)$. If $|x| < |y|$ and $|k| \ge 1$, then $|x + 2ky| \ge 2|k||y| - |x| > 2|y| - |y| = |y|$, so the image lies in $P$. In the same way $B^k (x, y) = (x, y + 2kx)$, and if $|y| < |x|$ then $|y + 2kx| > |x|$, so the image lies in $Q$.

(c) By Exercise 12, a non-empty reduced word is a product of blocks $a^{k}$ and $b^{k}$, $k \ne 0$, alternating between $a$ and $b$. Its value is the product of the corresponding powers of $A$ and $B$.

- If $w$ begins and ends with a block in $a$, take $v = (0, 1) \in Q$ and apply the blocks from the right. The last block $A^{k}$ carries $v$ into $P$, the next $B^{k'}$ carries that into $Q$, and so on, alternately; the first block is again a power of $A$, so $M(w) v \in P$. As $v \in Q$, $M(w) v \ne v$ and $M(w) \ne I$.
- If $w$ begins and ends with a block in $b$, the same with $v = (1, 0) \in P$ shows $M(w) v \in Q$, so $M(w) \ne I$.
- If $w = a^{k_1} \cdots b^{k_m}$ begins with $a$ and ends with $b$, choose an integer $t$ with $t \ne 0$ and $t \ne -k_1$. The word $a^{t} w\, a^{-t}$ reduces to $a^{t + k_1} \cdots b^{k_m} a^{-t}$, a reduced word that begins and ends with a block in $a$. A removal step does not change the value of a word (Exercise 14), so the value $A^t M(w) A^{-t}$ of $a^t w\, a^{-t}$ is the value of that reduced word, which is not $I$ by the first case. If $M(w)$ were $I$, this value would be $A^t A^{-t} = I$. So $M(w) \ne I$.
- If $w = b^{k_1} \cdots a^{k_m}$ begins with $b$ and ends with $a$, choose $t \ne 0$, $t \ne k_m$; then $a^t w\, a^{-t}$ reduces to $a^t b^{k_1} \cdots a^{k_m - t}$, and the argument is the same.

(d) Let a word $w$ reduce to reduced words $\mu_1$ and $\mu_2$. A removal step does not change the value (Exercise 14), so $M(\mu_1) = M(w) = M(\mu_2)$. Put $u = \mu_1$ and $v = \mu_2^{-1}$, which is reduced by the argument of Exercise 5(b) (its pairs of neighbours are those of $\mu_2$, inverted and in the opposite order), and write $u = u'c$, $v = c^{-1} v'$ with $c$ as long as possible. By statement 1 of [[grp.free.reduced-product-length]], which does not use uniqueness, $u'v'$ is reduced and $uv$ reduces to it, so $M(u'v') = M(uv) = M(\mu_1) M(\mu_2^{-1})$. If $\mu_2 = y_1 \cdots y_n$ and $g_i$ is the value of $y_i$, then $\mu_2^{-1} = y_n^{-1} \cdots y_1^{-1}$ has value $g_n^{-1} \cdots g_1^{-1} = (g_1 \cdots g_n)^{-1}$, so $M(\mu_2^{-1}) = M(\mu_2)^{-1}$, and $M(u'v') = M(\mu_1) M(\mu_2)^{-1} = I$. By (c), $u'v' = \epsilon$, so $u' = v' = \epsilon$. Then $\mu_1 = c$ and $\mu_2^{-1} = c^{-1}$, so $\mu_2 = c = \mu_1$.

(e) With $A_1 = \begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}$ and $B_1 = \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}$, (b) fails: $A_1 (1, -2) = (-1, -2)$ stays in $Q$. And (c) fails: $A_1 B_1^{-1} A_1 = \begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$, whose fourth power is $I$. So the non-empty reduced word $(a\, b^{-1} a)^4$, which written out is $a\, b^{-1} a^2 b^{-1} a^2 b^{-1} a^2 b^{-1} a$, has value $I$.

A reader might go on to find that the argument of (b) and (c) works with any real $m$, $|m| \ge 2$, in place of $2$, and that with $m = 1$ the two matrices generate the whole group of integer matrices of determinant $1$, in which many relations hold.

**Techniques.** [[tech.play-ping-pong]], [[tech.detect-in-a-concrete-model]].

**Where else.** The general form of (b) and (c) is [[grp.free.ping-pong]], and these matrices are the subject of [[grp.free.sanov-subgroup]]; Proof A of uniqueness ([[grp.free.reduced-words.proof-van-der-waerden-action]]) builds the model from the words themselves instead of finding it among matrices.

</details>

<!-- unit: kind=exercise id=x.grp.free.reduced-words.17 form=explore marking=judged level=3 check=attacked -->
**Exercise 17.** On words in the letters $a$ and $b$ (no inverses), take the single rule $a\, b \to \epsilon$. Call two words *equivalent* if a chain of steps and reversed steps joins them.

(a) Show that every word has exactly one irreducible form, and find the irreducible words.
(b) Show that two words are equivalent exactly when they have the same irreducible form, and that concatenation of words gives a well-defined product of equivalence classes, making the classes a monoid $M$.
(c) Find the product of the classes of $b^m a^n$ and $b^p a^q$.
(d) Show that in $M$ the class of $a$ has a right inverse but no left inverse. Is $M$ a group?
(e) What happens if the rule $b\, a \to \epsilon$ is added?

<details>
<summary>Solution</summary>

(a) Each step shortens a word by $2$, so the system terminates. Two occurrences of $a\, b$ cannot share a place (the shared place would hold $b$ and $a$), so two different steps act on disjoint places and commute: locally confluent. By [[grp.free.confluence-lemma]] every word has exactly one irreducible form. The irreducible words have no $a$ immediately followed by $b$, so every $b$ comes before every $a$: they are $b^m a^n$, $m, n \ge 0$.

(b) If $u \to v$, the irreducible form of $v$ is an irreducible form of $u$, so it is the irreducible form of $u$, by uniqueness. A reversed step is a step read backwards. So the irreducible form is constant along a chain, and equivalent words have the same one. Conversely a word is equivalent to its irreducible form, so words with the same irreducible form are equivalent. A step on $u$ is a step on $uv$, and likewise on $v$, exactly as in Exercise 11; so $u_1 \sim u_2$ and $v_1 \sim v_2$ give $u_1 v_1 \sim u_2 v_2$. Hence $[u][v] = [uv]$ is well defined. It is associative, and $[\epsilon]$ is neutral, because concatenation is ([[grp.free.word-monoid]]). So the classes form a monoid ([[grp.foundations.monoid]]).

(c) In $b^m a^n b^p a^q$ the only subwords $a\, b$ are at the junction of $a^n$ and $b^p$. Deleting $a\, b$ there $k = \min(n, p)$ times leaves $b^{m + p - k} a^{n + q - k}$, which is irreducible. So $[b^m a^n][b^p a^q] = [b^{m + p - \min(n,p)} a^{n + q - \min(n,p)}]$.

(d) $[a][b] = [a\, b] = [\epsilon]$, so $[b]$ is a right inverse of $[a]$. A left inverse would be a class $[b^m a^n]$ with $[b^m a^n][a] = [\epsilon]$; but $b^m a^{n+1}$ is irreducible and is not $\epsilon$, so by (b) it is not equivalent to $\epsilon$. So $[a]$ has no left inverse, it is not invertible ([[grp.foundations.invertible-element]]), and $M$ is not a group. In particular $[b][a] = [b\, a] \ne [\epsilon]$.

(e) With both rules the system still terminates (each step shortens by $2$). The overlaps are $a\, b\, a$, where $a\, b \to \epsilon$ and $b\, a \to \epsilon$ both leave $a$, and $b\, a\, b$, where both leave $b$; occurrences that do not overlap commute. So the system is locally confluent, and the irreducible words, with no $a$ next to $b$, are $a^n$ and $b^n$, $n \ge 0$. Now $[a][b] = [b][a] = [\epsilon]$, every class $[a^n]$ has inverse $[b^n]$, and $M$ is a group in which $[a^n] \mapsto n$, $[b^n] \mapsto -n$ is an isomorphism onto the integers: this is the removal system for one symbol, with $b$ in the part of $a^{-1}$.

A reader might also find, from (c), that the classes $[b^m a^m]$ are exactly the elements equal to their own square, and that the product of two of them is the one with the larger $m$.

**Techniques.** None from the registry. The solution checks the hypotheses of [[grp.free.confluence-lemma]] and computes with irreducible forms.

**Where else.** An element with a one-sided inverse that is not invertible is the subject of [[grp.foundations.false-one-sided-inverse-is-two-sided]]; normal forms from a terminating, locally confluent system reappear in [[grp.free.free-product-normal-form]].

</details>

## Techniques in this lesson

**[[tech.act-on-normal-forms]]: let the letters act on the normal forms.** To show that different reduced words are different, give each letter a permutation of the set of reduced words and check that a reduced word carries $\epsilon$ to itself. Used here in Proof A ([[grp.free.reduced-words.proof-van-der-waerden-action]]), in its right-handed form Proof D ([[grp.free.reduced-words.proof-walk-in-the-tree]]), and in Exercise 15, where the same action is shown to respect the tree. Where else: [[grp.free.reduced-words-form-a-group]], where the action gives associativity; [[grp.free.free-product-normal-form]].

**[[tech.induct-on-word-length]]: induct on the length of a word.** Used here in Proof A (a reduced word carries $\epsilon$ to itself, by adding one letter at a time) and in Proof B (strong induction on the length of the word being reduced). Where else: [[grp.free.free-product]]; [[grp.free.ping-pong]].

**[[tech.strengthen-the-statement-to-induct]]: prove more, so that the induction carries.** Proof C ([[grp.free.reduced-words.proof-cancel-the-last-insertion]]) proves that a word freely equivalent to a reduced word reduces to it, a statement about chains with insertions, because the induction on the number of insertions needs that generality; uniqueness follows. Where else: [[grp.free.commuting-elements]], whose proof by induction on total length must allow both words to change.

**[[tech.choose-an-extremal-object]]: choose the largest or smallest, and show nothing else is possible.** Used here for the longest cancelling block $c$ in [[grp.free.reduced-product-length.proof-cancel-at-the-junction]], and for a vertex of greatest length on a supposed cycle in [[grp.free.tree-of-reduced-words.proof-unique-shorter-neighbour]]. Where else: [[grp.free.cyclically-reduced-word]], where the conjugating part is taken as long as possible.

**[[tech.count-by-successive-choices]]: build the object one piece at a time and multiply the options.** Used here for the number $2n(2n-1)^{k-1}$ of reduced words of length $k$ ([[grp.free.eg-tree-on-two-letters]], Exercise 2). Where else: [[grp.free.rank]], where the count of homomorphisms from a free group to a finite group is a product of choices.

**[[tech.detect-in-a-concrete-model]]: map to a concrete group and compute.** Used here in Exercise 14 (values in $S_3$ and in the integers) and Exercise 16 (values in a group of matrices). Where else: [[grp.free.von-dyck]]; [[grp.free.presentation]].

**[[tech.play-ping-pong]]: find regions that each power throws into the other.** Used here in Exercise 16. Where else: [[grp.free.ping-pong]]; [[grp.free.sanov-subgroup]].

**[[tech.track-a-parity-invariant]]: track a parity that every step preserves or flips.** Used here in Exercise 13, where the parity of the length of a reduced word is carried through the product, and in Exercise 6(b). Where else: [[grp.permutations.sign]]; [[grp.permutations.alternating-group]].

**[[tech.take-a-minimal-counterexample]]: suppose the statement fails and take a smallest failure.** Used here in Exercise 9 (line B) and in the induction principle of the proof of [[grp.free.confluence-lemma]], where "smallest" means that every one-step rewrite satisfies the statement. Where else: [[grp.solvable.hall-existence]]; [[grp.sylow.existence]].

Three further moves of this lesson have no entry in the technique registry yet. *Rejoin two one-step results* (the diamond, or local confluence): check that any two single steps on one object can be brought back together, and conclude with termination that end results are unique; used in Proof B, in [[grp.free.confluence-lemma]], in the sorting system and in Exercises 7, 9, 10 and 17. *Cancel at the junction*: in a product of two reduced words all cancellation happens where they meet; used in [[grp.free.reduced-product-length]] and Exercises 4, 5(c), 6, 13, 15(c) and 16. *Read a word as a walk in a tree*: used in Proof D, in [[grp.free.tree-of-reduced-words]] and in Exercise 2(b).

Exercises 1, 3, 4, 5, 7, 8, 10, 11, 12 and 17 use none of the registered techniques above. Each says so in its solution, with what it uses in their place.

## Connections

- **What this lesson uses.** Only words and the definition of a removal step. The four proofs of uniqueness use, respectively, permutations of a set ([[grp.foundations.symmetric-group-of-set]]), induction on length, induction on the number of insertions, and the tree of reduced words. Free equivalence is the relation of [[grp.free.normal-form-set]] for an empty set of relations, and the reduced words are a set of normal forms in that sense with the extra property, proved here, that each word reaches only one of them.
- **What uses it.** The free group of the next lesson is the set of reduced words with the product $u, v \mapsto \rho(uv)$: Exercise 11 shows this computes the reduced form of any concatenation, and associativity follows from uniqueness ([[grp.free.reduced-words-form-a-group]]), or from the permutations of Proof A. The rule for cancellation at the junction ([[grp.free.reduced-product-length]]) is the tool of every later computation in a free group: cyclic reduction, conjugacy and roots ([[grp.free.cyclically-reduced-word]]). The tree of reduced words is the tree on which the free group acts ([[grp.free.free-group-acts-freely-on-its-tree]]), the start of the proof that subgroups of free groups are free ([[grp.free.nielsen-schreier]]).
- **What generalises it.** The confluence lemma ([[grp.free.confluence-lemma]]) is a statement about any rewriting system; deleting inverse pairs is one instance, sorting letters and the rule $a\, b \to \epsilon$ of Exercise 17 are others. Proof A is the model for the normal form of free products ([[grp.free.free-product-normal-form]]), where the letters come from two groups.
- **What it is the same idea as.** Proof A and Exercise 16 show that different normal forms are different by finding a model in which they differ, as [[grp.free.model-gives-lower-bound]] does for groups given by relations; in Proof A the model is built from the normal forms themselves.
- **What it is easily confused with.** A rewriting procedure that always stops need not have unique results, and one whose single steps can always be rejoined need not either; the two false statements on rewriting give witnesses. Lengths of reduced words are not additive, and powers can be shorter than expected; the false statements on lengths give witnesses.

## Check record

**Attack, round 1 (2026-12-05).** A second agent, given only the text, examined every unit: it re-derived each proof and solution and recomputed the pair, both worked examples, the witnesses of all seven false statements, Exercises 1, 2 (the count $28$), 4(a) to (c), 6(c) (no counterexample to length $7$), the values in $S_3$ of Exercise 14, Exercise 16(e) with its matrices and (c) to length $8$, and Exercise 17(c). It found no false mathematical statement. It raised fifteen objections; all fifteen were fixed, none was rejected, and none is open. Every unit is therefore marked `attacked`.

1. *Check record*, error. The record counted sixteen units marked `script`; there were fifteen. Fixed: after objection 2 the count is twelve, and the paragraph below says so.
2. *Exercises 5, 6, 13 and 14*, overclaim. They carried `script` while their general claims were checked only on instances or not at all, and the instance check of 6(c) was not recorded. Fixed: Exercises 5, 6 and 13, whose answers are general verdicts, lose `script` and are listed below among the instance checks, with 6(c) named. Exercise 14 keeps `script`: its concrete claims are the values in $S_3$ and the values $2$ and $-2$ of (c), now also asserted; its lemma that freely equivalent words have equal values and its remark on abelian groups are proofs, and the record says so.
3. *x.grp.free.reduced-words.15*, gap. In (c) the step from $y\, y\, r\, r^{-1} \sim r\, r^{-1}$ to $y\, y \sim \epsilon$ lacked the link $y\, y\, r\, r^{-1} \sim y\, y$. Fixed: it is derived from $r\, r^{-1} \sim \epsilon$ by Exercise 11, and the chain is written out.
4. *x.grp.free.reduced-words.16*, gap (minor). (d) used without warrant that $\mu_2^{-1}$ is reduced and that $M(\mu_2^{-1}) = M(\mu_2)^{-1}$. Fixed: the first cites the argument of Exercise 5(b), and the second is computed from $(g_1 \cdots g_n)^{-1} = g_n^{-1} \cdots g_1^{-1}$.
5. *x.grp.free.reduced-words.16*, unclear. (e) said that the already reduced word $(a\, b^{-1} a)^4$ "reduces to" its written-out form. Fixed: "which written out is".
6. *x.grp.free.reduced-words.13*, unclear. "For lengths divisible by $3$ it fails" did not say that only closure under the product fails. Fixed: closure under inverses is shown to hold, and the counterexample is for the product.
7. *x.grp.free.reduced-words.06, .09, .13*, nit. Their Techniques lines said "None from the registry" though registered moves were named in their Where else lines. Fixed: Exercises 6 and 13 are tagged [[tech.track-a-parity-invariant]] and Exercise 9 [[tech.take-a-minimal-counterexample]], with a sentence saying how the move is made; both techniques are added to the front matter and to the section on techniques, and the list of exercises that use no registered technique is corrected.
8. *x.grp.free.reduced-words.04*, nit. It was tagged [[tech.choose-an-extremal-object]], but the solution only compares letters at the junction; the extremal choice is made in the proof of the theorem it applies. Fixed: the tag is removed and the line says that the solution applies [[grp.free.reduced-product-length]]; the section on techniques no longer lists Exercise 4 there.
9. *x.grp.free.reduced-words.02*, gap (minor). (b) showed only that different words give different walks; the count needs a bijection. Fixed: every closed walk of four steps is shown to be the walk of exactly one word, by statement 2 of [[grp.free.tree-of-reduced-words]].
10. *x.grp.free.reduced-words.03*, unclear. Its Where else line said that sorting a permutation by adjacent transpositions takes a fixed number of steps, which holds only if each step puts one pair in order. Fixed: that condition is added.
11. *grp.free.false-terminating-rewriting-has-unique-normal-forms*, nit. "The property that is easy to see" is close to a forbidden phrase. Fixed: "the property one checks first".
12. *grp.free.false-length-is-additive*, nit. The account of where the argument fails omitted the case of an empty $u$ or $v$. Fixed.
13. *grp.free.tree-of-reduced-words*, nit. Statement 3 and its proof used "moves away from $\epsilon$" as "the length increases" without showing that distance from $\epsilon$ is length. Fixed: statement 1 now says that the distance from $\epsilon$ to $r$ is $\ell(r)$, the proof (unit [[grp.free.tree-of-reduced-words.proof-unique-shorter-neighbour]]) proves it, and statement 3 says $\ell(v_i) = i$ explicitly. This also supports the distances in [[grp.free.eg-tree-on-two-letters]].
14. *Front matter*, nit. The reason for [[grp.actions.action]] said that Proof A is an action, while Proof A's Uses line says only that its maps become one once the free group is available; the reason for [[grp.free.cayley-graph]] said that Proof D uses its walks, while Proof D defines its walk itself. Fixed: both reasons are reworded to match the proofs; no unit changed.
15. *Section on techniques*, nit. The list of exercises that cancel at the junction omitted Exercises 5(c) and 15(c). Fixed.

**Script.** `checks/reduced_words.py` represents a word as a string of letters, with upper case for formal inverses, and prints one line per unit. Twelve units are marked `script`, and the script asserts every concrete claim of each: the pair (the two places in $a\, b\, b^{-1} a^{-1} a\, b$, the four removal sequences ending at $a\, b$, and the two irreducible forms $a\, a$ and $a$ of $a\, b\, a$); the example of every removal sequence (the five words besides $w$, the seven steps, the three sequences of three steps ending at $a$); the example of the permutations of Proof A (both traces, and $\sigma_w = \sigma_a$ on the reduced words of length at most $5$); the witnesses of the seven false statements, including the local confluence of the four-letter system on all words of length at most $3$ and the two irreducible forms of $a$; the answers of Exercise 1; and the values of Exercise 14 (in $S_3$ and in the integers). The mark covers concrete claims only. General claims made inside these units are proved in the text and are at most checked on instances: the length $n + 2$ of the powers of $a\, b\, a^{-1}$ (to $n = 6$), the truth of the statement on overlapping reduced words for non-empty $v$ (words of length at most $3$), and the lemma of Exercise 14 that a removal step keeps the value (to length $4$).

It also checks instances of general claims in units not marked `script`: the uniqueness theorem (every removal sequence, on all words of length at most $6$ in two symbols, and invariance of the reduced form under each removal step to length $8$); the formula of [[grp.free.reduced-product-length]] on all pairs of reduced words of length at most $4$; the maps of Proof A on reduced words of length at most $5$ and $\sigma_w(\epsilon) = \rho(w)$ to length $6$; the counts and the walk of [[grp.free.eg-tree-on-two-letters]], with the formula $2n(2n-1)^{k-1}$ for $n \le 3$; statement 3 of [[grp.free.tree-of-reduced-words]] to length $6$; the swapping system and the sorting system of the examples; the formula of Exercise 2 for $n \le 3$ and the count $28$; Exercise 4 with part (c) for $n \le 8$; Exercise 5 (the witnesses of (e) and (f), and (a), (b), (c) on instances; (d) is not checked); Exercise 6 (the witness of (a), (b) for two symbols, and (c) on all reduced words of length at most $6$ in two symbols); the overlaps of Exercise 10 and the irreducible forms of its system (i) to length $6$; Exercise 13 (the counterexample, closure for even lengths to $4$ and under inverses for lengths divisible by $3$ to $6$); Exercise 16 (powers for $\lvert k \rvert \le 6$, every non-empty reduced word of length at most $8$, and part (e)); and Exercise 17 (irreducible forms to length $7$, the product formula for exponents up to $4$, and the system with both rules).

### Round 2

**Attack, round 2 (2026-12-05).** A second agent examined the fourteen units changed by the first fix or with an error or gap in round 1: [[grp.free.tree-of-reduced-words]] and its proof [[grp.free.tree-of-reduced-words.proof-unique-shorter-neighbour]], [[grp.free.false-terminating-rewriting-has-unique-normal-forms]], [[grp.free.false-length-is-additive]], and Exercises 2, 3, 4, 5, 6, 9, 13, 14 (with its script), 15 and 16. It re-derived every proof and solution in scope by hand and confirmed by its own brute force the formula of Exercise 2(a) for $n \le 3$ and $k \le 5$ and the count $28$; Exercise 4(a) to (c) for $n \le 11$; Exercise 6(a), and 6(c) on all reduced words of length at most $9$ in two symbols; the counterexample of Exercise 13; Exercise 15(a) to (c) on the ball of radius $4$; and Exercise 16(c) on all non-empty reduced words of length at most $10$, with the matrices of (e). It found no false mathematical statement, and found round-1 objections 3 to 13 resolved without new errors. It raised seven objections; all seven were fixed, none was rejected, and none is open. No unit is disputed, and every unit stays marked `attacked`; the `script` marks are unchanged, since no concrete claim changed.

16. *x.grp.free.reduced-words.09*, unclear. The set of bad elements was called $B$, the name of one of the lettered lines, so "line B" and "the set $B$" could not be told apart. Fixed: the set is renamed $N$ in lines A, B, E and F, in the solution and in the Techniques line.
17. *x.grp.free.reduced-words.15*, gap. The Where else line said that the exercise shows the free group acting on its tree freely and without inverting an edge; the exercise proves this only for the map of one letter, and freeness and the absence of inversions for the whole group do not follow from the generators. Fixed: the line now says that this is the case of a single letter, that only "by automorphisms" follows by composition, and that the general case needs (c) for every non-empty reduced word $w$, whose argument carries over once $\rho(w\, w) \ne \epsilon$ is known; it gives the reason for that (a non-empty reduced word is not its own formal inverse).
18. *grp.free.tree-of-reduced-words.proof-unique-shorter-neighbour*, nit. The proof of statement 2 did not say why $ry$ is reduced in the second case, and did not show that the edge reading $y$ is the only one, which statement 2 asserts and Exercise 2(b) uses. Fixed: the reason is given ($r$ is empty or does not end with $y^{-1}$), and a paragraph shows that exactly one edge at $r$ reads $y$, in each of the two cases.
19. *x.grp.free.reduced-words.16*, nit. Part (d) asked for "a second proof", though the lesson already has four. Fixed: "another proof".
20. *x.grp.free.reduced-words.03*, nit. The Where else line said that the sorting example shows that every way of sorting takes the same number of swaps; the example states only an upper bound. Fixed: the line says that the count of this exercise, applied to that example (each step lowers the number of pairs out of order by exactly one, and $a^m b^n$ has none), shows it, and notes that the example itself gives only the bound.
21. *x.grp.free.reduced-words.13*, nit. The Where else line said that the words of even length form a subgroup of index $2$, which needs $X$ non-empty. Fixed: the condition is added, with the index $1$ for empty $X$.
22. *x.grp.free.reduced-words.09*, nit. The Techniques line compared line B to "a minimal counterexample for the rewriting relation in place of the order of a group", though no group is involved. Fixed: it now says that the counterexample is minimal with respect to the rewriting relation rather than with respect to a size such as the order of a group.
