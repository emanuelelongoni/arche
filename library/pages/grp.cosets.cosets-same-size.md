---
id: grp.cosets.cosets-same-size
status: draft
reading: dev.grp.cosets.lagrange.equal-cosets
needs: The *coset* $gH$ is the set of all $gh$ with $h \in H$.
techniques:
  - atom: tech.translate-by-an-element
    name: Compare by a move that can be undone
    says: To show that two sets have the same size, look for a move from one to the other that can be taken back.
      Nothing has to be counted, so it works for infinite sets too. The same thought shows that all non-empty
      fibres of a homomorphism are alike, and that every orbit of $G$ by left multiplication is a copy of $G$.
neighbours:
  stronger:
    note: |-
      ![overlap]
      In $\mathbb{Z}/4$: a set $S$ that is no subgroup, and its translate. Of one size, and they overlap.
    items:
      - name: $|gS| = |S|$ for every subset $S$
        says: The same proof gives this. The proposition is the case that is used most.
  elsewhere:
    items:
      - atom: grp.homs.fibres-of-homomorphism
        name: The non-empty fibres of a homomorphism have one size
        how: a case of this
        says: They are the cosets of the kernel.
      - name: Parallel lines look alike
        how: a case of this
        says: In $\mathbb{R}^n$ the move is a translation, which also keeps lengths and angles. A general group has
          neither. What $x \mapsto gx$ does keep in every group is the step $x^{-1}y$ from one element to
          another.
  confused:
    note: |-
      ![double]
      The double cosets of $H = \lbrace e, (1\,2) \rbrace$ in $S_3$.
    items:
      - atom: grp.cosets.conjugate-subgroup
        name: $gHg^{-1}$ also has the size of $H$
        says: for the same reason, used twice. But the $gHg^{-1}$ all contain $e$, so different ones overlap, and they
          do not cut $G$ unless $H = G$.
      - atom: grp.cosets.double-coset
        name: Double cosets
        says: $HgH$ need not all have one size. In $S_3$ with $H = \lbrace e, (1\,2) \rbrace$ they have $2$ and $4$
          elements.
  next:
    items:
      - atom: grp.cosets.lagrange
        name: Lagrange’s theorem
        says: needs this and also that cosets do not overlap. Neither half is enough alone.
---

## The proof, and what it does not use

:::note
![undo]
*A short page, for a short fact.* What deserves time is the hypothesis that is never used.
:::

Multiplying by $g$ is undone by multiplying by $g^{-1}$ on the same side: $g^{-1}(gh) = h$. So no two elements of $H$ go to the same place, and by definition every element of $gH$ is reached.

Look for the place where $H$ had to be a subgroup. There is none. For *any* subset $S$ the translates $gS$ have the size of $S$. What this proves is therefore less than it seems: it says nothing about whether the translates overlap.

::drills moves

## The technique

::techniques

## Its neighbours

::neighbours

## A problem

:::write fixed-set proof | A set that is carried onto itself
Let $S$ be a finite non-empty subset of a group, not necessarily a subgroup, and suppose that $gS = S$ for some $g$. Show that $g$ has finite order, and that this order divides $|S|$.
+++ hint
If $gS = S$, what is $g^2S$?
+++ hint
Take $s \in S$ and look at the set of all $g^is$.
+++
For $s \in S$ all the $g^is$ with $i \ge 0$ are in $S$. Since $S$ is finite, $g^is = g^js$ for some $i < j$, so $g^{j-i} = e$ and $g$ has a finite order $d$. Let $C = \lbrace e, g, \dots, g^{d-1} \rbrace$. With $s$, the whole right coset $Cs$ is in $S$. So $S$ is a union of right cosets of $C$. They do not overlap, and each has $d$ elements. Hence $d$ divides $|S|$.

![fixedset]
:::
