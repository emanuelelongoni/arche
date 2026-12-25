---
id: grp.cosets.coset-equality
status: draft
reading: dev.grp.cosets.lagrange.equal-cosets
needs: 'The *coset* $aH$ is the set of all $ah$ with $h \in H$, where $H$ is a subgroup: it contains $e$,
  products and inverses.'
techniques:
  - atom: tech.turn-coset-equality-into-membership
    name: Turn an equation between sets into a membership
    says: Reach for it whenever $aH = bH$ occurs in a hypothesis or in a goal. As a hypothesis it gives you an
      element of $H$ to work with. As a goal it leaves you one product to compute.
  - atom: tech.check-well-definedness
    name: Check that a rule on cosets is a rule
    says: If a map is given by $gH \mapsto f(g)$, suppose $a^{-1}b \in H$ and show $f(a) = f(b)$. The test is how
      the supposition enters.
  - atom: grp.order.kernel-of-a-map
    name: Read a coset as a fibre
    says: 'For any map, $a$ and $b$ are in one fibre exactly when $f(a) = f(b)$. That is true by definition and says
      nothing about cosets. The criterion is what identifies the fibres of $f(g) = gH$: the one over $aH$ is
      $\lbrace g : gH = aH \rbrace = aH$.'
neighbours:
  same:
    items:
      - atom: grp.cosets.left-cosets-partition
        name: Different left cosets do not meet
        says: Each follows quickly from the other. If different cosets do not meet and $b \in aH$, then $b$ is in $aH$
          and in $bH$, so these are equal. If the criterion holds and $x \in aH \cap bH$, then $aH = xH = bH$.
  elsewhere:
    note: >-
      ![where4]

      $S_4$ moves the numbers $1$ to $4$. Two permutations are in one coset of the stabiliser of $4$ when they
      send $4$ to the same place.
    items:
      - atom: grp.homs.fibres-of-homomorphism
        name: $f(a) = f(b)$ exactly when $a^{-1}b \in \ker f$
        how: a case of this
        says: for a homomorphism $f$, with $H = \ker f$.
      - atom: grp.actions.transporter-is-coset
        name: $a \cdot x = b \cdot x$ exactly when $a^{-1}b$ leaves $x$ alone
        how: a case of this
        says: 'for a group moving a set, with $H$ the stabiliser of $x$. And the proposition is a case of it in turn:
          let $G$ move its cosets and take $x = H$. So the two say the same in two languages.'
      - name: Two solutions of $Ax = b$ differ by a solution of $Ax = 0$
        how: a case of this
        says: for vectors under addition.
  confused:
    note: |-
      ![sides]
      $(1\,3)$ and $(1\,2\,3)$ are in one row, and on different lines.
    items:
      - name: $ab^{-1} \in H$
        says: 'tests $Ha = Hb$. In $S_3$, composed from right to left, with $H = \lbrace e, (1\,2) \rbrace$, $a =
          (1\,3)$, $b = (1\,2\,3)$: $a^{-1}b = (1\,2)$ is in $H$, and $ab^{-1} = (2\,3)$ is not.'
      - name: $ab \in H$
        says: does not in general test whether $aH = bH$. It says $a^{-1}H = bH$. (Where every element is its own
          inverse, the two are the same.)
---

## In use

:::note
![names]
A coset has as many names as elements. The test tells you when two names mean the same.
:::

Two sets, perhaps infinite, are compared by computing one element. In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$. Are $(1\,3)H$ and $(1\,2\,3)H$ the same? Compute, from right to left, $(1\,3)^{-1}(1\,2\,3) = (1\,2)$. It is in $H$, so they are. In $\mathbb{Z}$ with $H = 7\mathbb{Z}$, the test $-a + b \in 7\mathbb{Z}$ says that $a$ and $b$ leave the same remainder.

On which side does the inverse go? There is nothing to remember. To undo $aH$, multiply it on the left by $a^{-1}$: from $aH = bH$ comes $H = a^{-1}bH$. For $Ha = Hb$ one has to work from the right.

::drills test

The test also tells you what a coset is made of. Turn “$a^{-1}b \in H$” into words about $a$ and $b$ separately, and you have found what the elements of one coset share.

::drills share

## Why it is true

:::note
![steps]
From one element of a coset to another is a step in $H$, and steps can be taken back.
:::

If $aH = bH$, then $b = be$ is in $bH$, so it is in $aH$. This uses only that $e \in H$.

If $b \in aH$, say $b = ah$, then $a^{-1}b = h \in H$.

If $h = a^{-1}b$ is in $H$, then $b = ah$ and $bH = a(hH)$. Now $hH = H$: products stay in $H$, and each $k \in H$ is $h(h^{-1}k)$. So $bH = aH$. Here all of “subgroup” is used, products for one half and inverses for the other.

::drills fault

## Techniques

::techniques

::drills welldefined

## Its neighbours

::neighbours

## Problems

::problem x.grp.cosets.cosets.03

::problem x.grp.cosets.index.14
