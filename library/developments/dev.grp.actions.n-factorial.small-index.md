---
id: dev.grp.actions.n-factorial.small-index
title: Why does a subgroup of small index force a normal subgroup?
status: draft
commission: the entry "factorial" in docs/vision/maps/coset-actions.md (inquiry "coset actions", issue 583, the spine)
checks: dev.grp.actions.n-factorial.small-index/checks/
purpose: >-
  For a reader who knows that the kernel of the action of G on the cosets of a subgroup H is the
  core of H: what follows when the index n of H is finite. The action is then a homomorphism into
  a group of order n!, so the index of the core is a multiple of n that divides n!, and a group
  that does not fit inside the symmetric group on n points has a normal subgroup inside H other
  than the trivial one. The reader sees the theorem proved from G and again from H, uses it on
  subgroups of index 3, and learns what it leaves open. Only the index of H need be finite.
assumes:
  - {atom: grp.actions.kernel-of-left-coset-action, capability: state}
  - {atom: grp.actions.coset-action, capability: state}
  - {atom: grp.homs.first-isomorphism, capability: apply}
  - {atom: grp.cosets.lagrange, capability: apply}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.homs.kernel-normal, capability: state}
  - {atom: grp.permutations.symmetric-group, capability: read}
  - {atom: grp.permutations.sym-depends-only-on-cardinality, capability: read}
  - {atom: grp.permutations.sign, capability: read}
  - {atom: grp.cosets.core, capability: read}
  - {atom: grp.cosets.normal-subgroup, capability: read}
  - {atom: grp.cosets.quotient-group, capability: read}
  - {atom: grp.homs.simple-group, capability: read}
  - {atom: grp.actions.left-coset-action-transitive, capability: read}
  - {atom: grp.actions.orbit-stabiliser-index, capability: read}
  - {atom: grp.actions.stabilisers-conjugate, capability: read}
---

A subgroup $H$ of a group $G$ gives $G$ something to act on: the set $G/H$ of the left cosets of $H$, with $g \cdot aH = gaH$. You know what this action forgets.

::atom grp.cosets.core

::atom grp.actions.kernel-of-left-coset-action

So the elements of $G$ that move no coset form a normal subgroup of $G$, and it lies inside $H$. That is a way of making normal subgroups out of subgroups, and it would be a very good one if we knew that what it makes is worth having. The sentences above do not say so. The core is the *largest* normal subgroup of $G$ inside $H$, but the largest may still be $\lbrace e \rbrace$, and then the action has forgotten nothing and has produced nothing.

This development is about one thing that can prevent that, which is a matter of size. If $H$ has finitely many cosets, $n$ of them, the action sends each element of $G$ to a permutation of $n$ things, and there are only $n!$ of those. A group with more than $n!$ elements cannot send different elements to different permutations. Something must be forgotten, and what is forgotten is a normal subgroup inside $H$ with more than one element. The question in the title has that short answer, and the work here is to make it exact: how large the core must be, what the hypotheses are, and how far the conclusion can be pushed.

## 1. Twelve elements and three cosets

Begin with a count that asks for no theory. Let $G$ be a group with twelve elements and $H$ a subgroup with four, so that $H$ has three left cosets. Each element of $G$ produces a permutation of the three cosets, and the elements that produce the identity permutation form the kernel $K$ of the action.

::check check-01

Here are two groups of order twelve, each with a subgroup of order four, worked through to the end. In the second the least value is attained.

::atom grp.actions.pair-twelve-elements-on-three-cosets

Three things in that answer will each become part of a theorem. The elements that leave every coset in place are the elements common to all the conjugates of the subgroup: this you knew. The number of permutations produced was a multiple of $3$ and a divisor of $3!$ in both cases. And the number of elements leaving every coset in place could not have been $1$, for no better reason than that twelve is more than six.

## 2. The theorem

Now let $H$ be any subgroup of any group, and write $N$ for its core.

::atom grp.actions.n-factorial

Part 1 is what you assumed, said a little more fully: the kernel is the core, and so $G$ with the core divided out is, up to isomorphism, the group of permutations of the cosets that $G$ produces. Nothing in it is counted. Part 2 is where the index enters. A set of $n$ cosets can be numbered, and then the permutations of it are the elements of $S_n$, a group whose order we know. Part 3 is part 2 with the factor $n$ removed, as the closing paragraph of the statement says.

::check check-02

The proof has little to do beyond putting three theorems you can already use in the right order.

::atom grp.actions.n-factorial.proof-act-on-cosets

Look at where Lagrange's theorem is applied in Step 6: to a subgroup of $S_n$, and not to a subgroup of $G$. That is why $G$ may be infinite. The finite group in this proof is the symmetric group, and it is finite because $H$ has finitely many cosets.

The two divisibilities of part 2 have different sources, and it is worth being able to say which is which. The index $[G:N]$ is a multiple of $n$ because $N$ lies inside $H$, which has index $n$: this is Step 7, and it would hold for any subgroup of $H$ of finite index in $G$, normal or not. The index $[G:N]$ divides $n!$ because $N$ is the kernel of a homomorphism into $S_n$: this is Steps 5 and 6, and it is the part that uses the action.

::check check-03

## 3. The same count, made inside $H$

Step 8 obtained "$[H:N]$ divides $(n-1)!$" by dividing an equation by $n$. But $(n-1)!$ is itself the order of a symmetric group, on $n - 1$ points, and that suggests looking for a subgroup of such a group whose order is $[H:N]$. There is one.

::atom grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets

::check check-04

The two proofs of part 3 do not show quite the same thing.

::atom grp.actions.n-factorial.proof-stabiliser-acts-on-the-other-cosets.comparison

Part 3 already has consequences. Take $n = 2$. Then $[H:N]$ divides $1! = 1$, so $H = N$, and $N$ is normal: a subgroup of index $2$ is normal. No finiteness of $G$ was used, because part 3 needs only that the index of $H$ is finite.

For larger $n$ part 3 alone does not make $H$ normal, as the group $D_6$ of section 1 shows with $n = 3$. But when $G$ is finite there is a second thing to say about $[H:N]$. The core $N$ is a subgroup of the finite group $H$, so by Lagrange's theorem $|H| = [H:N] \cdot |N|$, and $[H:N]$ divides $|H|$. So $[H:N]$ divides both $(n-1)!$ and $|H|$, and therefore divides their greatest common divisor.

::check check-05

In the third row of that table the two divisibilities leave only the value $1$. Then $H = N$, and $H$ is normal: every subgroup of order $25$ in a group of order $75$ is normal. In the last row they say nothing that Lagrange's theorem did not say already.

## 4. A group too large for $S_n$

Return to the remark that twelve is more than six. Part 2 turns it into a theorem. If the core of $H$ were $\lbrace e \rbrace$, the group $G/N$ of part 2 would be $G$ itself, up to isomorphism, and $G$ would be isomorphic to a subgroup of $S_n$. So a group that is not isomorphic to any subgroup of $S_n$ cannot have a subgroup of index $n$ with trivial core.

::atom grp.actions.core-nontrivial-criterion

::atom grp.actions.core-nontrivial-criterion.proof-an-embedding-would-force-divisibility

Notice the second of the two cases. An infinite group that has a proper subgroup of finite index has a normal subgroup other than $\lbrace e \rbrace$ and itself, and is not simple. There is no arithmetic in that case at all: an infinite group does not fit inside a finite one.

The first case is a test that can be made from two numbers.

::check check-06

When $|G|$ does divide $n!$ this test is silent, and silence is all it is. In $S_4$ the permutations that fix the point $4$ form a subgroup of index $4$ whose core is $\lbrace e \rbrace$; we shall meet it in section 5. In a cyclic group of order $24$ with generator $g$, the subgroup generated by $g^4$ has order $6$ and so also has index $4$; it is normal, because the group is abelian, so it equals each of its conjugates and is its own core. Both groups have order $24 = 4!$, so the test cannot tell them apart. (The criterion itself can: a subgroup of $S_4$ with $24$ elements is $S_4$, which is not abelian, so the cyclic group is not isomorphic to a subgroup of $S_4$.)

The criterion says that the core is not trivial. The theorem of section 2 often says more, and sometimes it gives the order of the core outright. Try it before reading the example that follows.

::check check-07

::atom grp.actions.eg-s4-on-cosets-of-d4

The first half of that example used very little about $S_4$. It used that $H$ has index $3$ and that $H$ is not normal, and from those two facts it found that $[G:N] = 6$ and that $G/N$ is isomorphic to $S_3$. The order of $G$ entered only to turn $[G:N] = 6$ into $|N| = 4$. So the conclusion about the quotient holds for every subgroup of index $3$ that is not normal, in any group.

::atom grp.actions.index-three

::atom grp.actions.index-three.proof-transitive-subgroups-of-s3

Steps 4 and 5 use the sign of a permutation, which is a homomorphism from $S_3$ onto $\lbrace 1, -1 \rbrace$. The normal subgroup of index $2$ that they produce is not the core. It contains the core, and it consists of the elements $g$ of $G$ for which $\psi(g)$ is an even permutation.

What has been done several times in this section is one move, and it has a name.

::atom tech.compare-the-order-with-n-factorial

The technique is written for more uses than ours. Besides the cosets of a subgroup it takes its $n$ points from the Sylow subgroups of a finite group, and for those it quotes theorems that this development does not assume. A reader who has not met them should pass over what is said of Sylow subgroups, the instance of order $48$ included, and in the instance of order $36$ should take on trust the one sentence that supplies a subgroup of order $9$. From that sentence on, the instance is the criterion of this section applied with $n = 4$.

## 5. What the theorem leaves open

The theorem confines $[G:N]$ between two divisibilities, and confines $[H:N]$ by one. It is natural to ask whether the bounds are the right ones, and whether a subgroup that is not normal must go all the way to the upper one.

::atom grp.actions.eg-bounds-and-hypotheses

The last two parts of that example concern a theorem about simple groups which this development does not take up. The first three are ours: neither factorial can be made smaller, the lower value $[G:N] = n$ belongs to the normal subgroups and to no others, and the criterion of section 4 needs its subgroup to be proper.

Since $n!$ is attained, one might hope that it always is.

::atom grp.actions.false-index-of-core-is-n-factorial

::atom grp.actions.false-index-of-core-is-n-factorial.witness

That witness is a normal subgroup, and for a normal subgroup $[G:N] = n$. So a more careful hope sets the normal subgroups aside.

::atom grp.actions.false-non-normal-index-n-gives-all-of-sn

::atom grp.actions.false-non-normal-index-n-gives-all-of-sn.witness

::check check-08

So the index of a subgroup decides a good deal about its core and not everything. It decides that the index of the core is finite, a multiple of $n$ and a divisor of $n!$. It decides that the core is not trivial whenever the group does not fit inside $S_n$. For $n = 2$ it decides that the subgroup is normal, and for $n = 3$ that the quotient by the core has order $3$ or is isomorphic to $S_3$. For $n = 4$ the quotient may have order $4$, $8$, $12$ or $24$, and to know which one must look at the subgroup itself.

## Work

The first problem is practice in finding a core and counting the permutations produced. The second asks for one line of the proof and its reason. The third uses the count of section 3 and asks for examples. The fourth asks which values the two divisibilities allow when $n = 4$, and whether each occurs. The last is about infinite groups.

::problem x.grp.actions.n-factorial.01

::problem x.grp.actions.n-factorial.02

::problem x.grp.actions.n-factorial.07

::problem x.grp.actions.n-factorial.10

::problem x.grp.actions.n-factorial.11
