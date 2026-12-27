---
id: dev.grp.cosets.product-formula.without-finiteness
title: What survives of the product formula without finiteness?
status: draft
commission: without-finiteness in docs/proposals/levels/designs/fibres.yaml
checks: dev.grp.cosets.product-formula.without-finiteness/checks/
proof_structure: dev.grp.cosets.product-formula.without-finiteness/proof-structure.yaml
purpose: >-
  For a reader who has cut HK into cosets of K: the matching of cosets in an arbitrary group, what it says about
  indices, and the two steps that can fail when sets are infinite: to divide sizes, and to conclude from equal sizes that an
  injective map misses nothing.
raised: 2026-12-27
assumes:
  - {atom: grp.cosets.index, capability: state}
  - {atom: grp.cosets.index-multiplicative, capability: apply}
  - {atom: grp.cosets.product-formula, capability: reconstruct}
  - {atom: grp.cosets.coset-equality, capability: apply}
---

For finite subgroups $H$ and $K$ of a group,

$$|HK| = \frac{|H| \cdot |K|}{|H \cap K|} .$$

Now try it in the integers, with $H = 6\mathbb{Z}$ and $K = 10\mathbb{Z}$. Every number in the formula becomes infinite, and to divide by an infinite number means nothing.

And yet there is something to see. The sums $h + k$ make up $2\mathbb{Z}$, and the intersection is $30\mathbb{Z}$. The sizes of these groups tell us nothing, for they are all equal. But we can count cosets.

::drills infinite-rows

In each row the first two numbers agree. This cannot be an accident, and it cannot come from the formula either.

## The part that needs no counting

Recall how the formula was proved. The set $HK$ is a union of cosets $hK$, one for each $h$ in $H$, and we asked when two elements $h$ and $h'$ name the same one. This was the case exactly when $h^{-1}h'$ lies in $H \cap K$. So $HK$ consists of as many cosets of $K$ as $H \cap K$ has in $H$. Only then did we bring in the sizes of the groups.

:::pause
Go through these steps for two subgroups of any group. Where is it used that something is finite?
+++
Nowhere up to that point. That $hK = h'K$ exactly when $h^{-1}h'$ lies in $K$ is true in every group, and $h^{-1}h'$ lies in $H$ in any case.

Finiteness is used afterwards, when the number of cosets is written as $|H| / |H \cap K|$. Infinite sizes cannot be divided: $2\mathbb{Z}$ and $3\mathbb{Z}$ are as large as $\mathbb{Z}$, but one has index $2$ and the other index $3$.
:::

So let us count cosets and leave the division out.

:::atom grp.cosets.index-of-intersection | The matching of cosets
Let $H$ and $K$ be subgroups of a group $G$. The rule

$$h\,(H \cap K) \longmapsto hK$$

sends different cosets of $H \cap K$ in $H$ to different cosets of $K$ in $G$. The cosets that it reaches are those that lie in $HK$.
:::

:::aloud
$6\mathbb{Z}$ | six Z
$h(H \cap K) \mapsto hK$ | the coset of h goes to the coset h K
:::

This explains the table: $6\mathbb{Z}$ is made of five cosets of $30\mathbb{Z}$, and so $2\mathbb{Z}$ is made of five cosets of $10\mathbb{Z}$. It is still worth trying where $HK$ is not a subgroup.

::live grp-cosets/indices

What was said about a single product survives too. If $g = hk$, then every way to write $g$ is $(hx)(x^{-1}k)$ for [exactly one $x$](/atom/grp.cosets.product-fibre-inverse) in $H \cap K$, in any group.

::drills not-a-subgroup

Does the rule reach every coset of $K$? The cosets of $K$ fill the group. So they all lie in $HK$ only if $HK$ is everything, and then they do.

:::atom grp.cosets.index-of-intersection-onto | When nothing is missed
The rule $h(H \cap K) \mapsto hK$ reaches every coset of $K$ in $G$ exactly when $HK = G$.
:::

## Equal in number

Different cosets of $H \cap K$ in $H$ go to different cosets of $K$ in $G$. So there are at most as many of the former as of the latter:

$$[H : H \cap K] \le [G : K] .$$

If $[G : K]$ is finite, this is an inequality between whole numbers. Suppose that the two are equal. Then the rule reaches every coset, for otherwise the first number would be smaller. So $HK = G$.

::drills as-many

One statement sounds like the others, but it is of another kind: that $HK = G$ as soon as there is *any* bijection between the two sets of cosets. The others speak about one map. This one begins with two sets of the same size, and wants to conclude something about that map.

:::atom grp.cosets.false-relative-index-equality-without-finiteness.witness | As many, and still not all
In $\mathbb{Z}$ let $H = 2\mathbb{Z}$ and $K = \lbrace 0 \rbrace$. Each coset of $K$ holds a single number, and we write the number for the coset. There are [as many even numbers as there are integers][^double]. But the rule sends each even number to itself, and [the odd numbers are missed][^missed].
:::

[^double]: Pair each integer $n$ with $2n$.

[^missed]: ![missed]
  Above, all the integers. Below, the even ones. Both rows go on without end. Read downwards, the broken lines take $n$ to $2n$, and in the full rows nothing is left over. At $0$ the two kinds of line fall together. Read upwards, the solid lines are our rule, and it misses the hollow points.

Take a map that sends different things to different things. Between two finite sets of the same size it reaches everything. Between infinite sets it need not. The matching itself has lost nothing.

And the infinite group around $H$ and $K$ does no harm if $H$ and $K$ themselves are finite. Then the old formula still counts $HK$.

:::atom grp.cosets.eg-product-in-the-infinite-dihedral-group | Two reflections of the line
Reflect the line of real numbers by $s(x) = -x$ and by $t(x) = 1 - x$. Each generates a subgroup of order two, and these meet only in $e$. Their product has $2 \cdot 2 / 1 = 4$ elements,

$$e, \quad s, \quad t, \quad st .$$

It is not a subgroup. For $st$ moves every point by one place to the left, and no two of its powers are equal.
:::

## Large subgroups

The order of a subgroup measures it from below. In an infinite group we measure from above: a subgroup is large if its index is small. What can we say about $H \cap K$ if both $H$ and $K$ are large?

Go down from $G$ to $H$, and from there to $H \cap K$. Indices multiply along the way, since every coset of $H$ is cut into the same number of cosets of $H \cap K$. And the second step is the one that we have just compared with $[G : K]$. So

$$[G : H \cap K] = [G : H] \cdot [H : H \cap K] \le [G : H] \cdot [G : K] .$$

If $H$ and $K$ have finite index, [so has their intersection][^poincare]. In an infinite group two subgroups of finite index can never meet in $e$ alone, for then $[G : H \cap K]$ would be infinite.

[^poincare]: This is [Poincaré's theorem](/atom/grp.cosets.poincare). We call the inequality Poincaré's inequality. For a finite group it says no more than $|HK| \le |G|$. In analysis the name stands for a different inequality.

One may also go down through $K$. So $[G : H \cap K]$ is a multiple of both indices.

::drills from-above

## A table of cosets

The bound can be seen at a glance. Every element $g$ lies in one coset of $H$ and in one coset of $K$. Enter it in a table, with a row for each coset of $H$ and a column for each coset of $K$.

:::atom grp.cosets.pair-4z-6z-and-3z-4z | Two tables of remainders
Sort the integers by their remainders modulo $4$ and modulo $6$. Two integers come into the same cell exactly when they differ by a multiple of $12$. So the twelve cosets of $12\mathbb{Z}$ fill [twelve of the $24$ cells][^half].

Do the same modulo $3$ and modulo $4$. There are again twelve cosets of $12\mathbb{Z}$, and now they [fill all twelve cells][^full].
:::

[^half]: ![half]
  A row for each remainder modulo $4$, a column for each modulo $6$. In a cell stands the one number from $0$ to $11$ that belongs there. Only cells with two even or two odd remainders are filled.

[^full]: ![full]
  The same for the remainders modulo $3$ and modulo $4$. Nothing is empty.

:::pause
In any group, two elements $g$ and $g'$ stand in the same cell exactly when $g^{-1}g'$ lies in $H \cap K$. When is the cell in the row of $aH$ and the column of $bK$ empty?
+++
Something stands in it if $ah = bk$ for some $h$ in $H$ and $k$ in $K$. Then $a^{-1}b = hk^{-1}$, which lies in $HK$. One can go back the same way. So the cell is empty exactly when $a^{-1}b$ does not lie in $HK$.
:::

So a cell that is not empty holds exactly one coset of $H \cap K$. There cannot be more of these cosets than cells, and this is the bound.

::live grp-cosets/residues m=4 n=6 x=5

::drills cells

No cell is empty exactly when $HK$ is the whole group. This is true in every group. If the numbers of rows and columns are finite, we can say it with numbers.

:::atom grp.cosets.index-of-intersection-equality | When the bound is reached
Let $H$ and $K$ have finite index in $G$. Then

$$[G : H \cap K] = [G : H] \cdot [G : K]$$

exactly when $HK = G$.
:::

Again the finite index is needed only to pass from "as many" to "all".

:::atom grp.cosets.false-equality-criterion-infinite-index.witness | A table with one filled diagonal
In $\mathbb{Z}$ let $H = K = \lbrace 0 \rbrace$. The table has a row and a column for every integer. There are as many cells as integers, and as many filled cells. But only the diagonal is filled.
:::

::drills when-equal

## What to take with you

- In a proof about sizes, find the part that matches things. It often holds where nothing can be counted.
- If a map keeps different things different, "as many" gives "all", but only for finite sets. In an infinite group look at the map itself, and ask what it misses.
- In an infinite group measure subgroups from above. If two have finite index, so has what they share.

:::write whole-proof proof | Finite index, with nothing in front of you
Let $H$ and $K$ be subgroups of finite index in a group $G$, which may be infinite. Prove that $H \cap K$ has finite index, and that $[G : H \cap K] \le [G : H] \cdot [G : K]$. You may use that indices multiply along a chain of subgroups.
+++ hint
Compare the cosets of $H \cap K$ in $H$ with the cosets of $K$ in $G$.
+++
Send the coset $h(H \cap K)$ to $hK$, for $h$ in $H$. If $h(H \cap K) = h'(H \cap K)$, then $h^{-1}h'$ lies in $K$, and so $hK = h'K$. The rule is well defined.

If $hK = h'K$, then $h^{-1}h'$ lies in $K$. It lies in $H$ too, so $h(H \cap K) = h'(H \cap K)$. Different cosets go to different cosets, and hence $[H : H \cap K] \le [G : K]$.

Along the chain $H \cap K \le H \le G$ indices multiply, so

$$[G : H \cap K] = [G : H] \cdot [H : H \cap K] \le [G : H] \cdot [G : K] .$$
:::

## Problems

::problem x.grp.cosets.poincare.04

::problem x.grp.cosets.poincare.07

::problem x.grp.cosets.poincare.05

::problem x.grp.cosets.poincare.15
