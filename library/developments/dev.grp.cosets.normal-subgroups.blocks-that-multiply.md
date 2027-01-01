---
id: dev.grp.cosets.normal-subgroups.blocks-that-multiply
title: When do blocks multiply?
status: draft
commission: blocks-that-multiply in docs/proposals/levels/designs/quotient-group.yaml
checks: dev.grp.cosets.normal-subgroups.blocks-that-multiply/checks/
purpose: >-
  For a reader who knows the partition of a group into cosets: the attempt to multiply cosets through their members,
  the condition that the attempt itself produces, which is normality, and the theorem that no other partition of a
  group has blocks that multiply.
raised: 2026-12-27
mathematics-changed: no
assumes:
  - {atom: grp.cosets.coset-equality, capability: apply}
  - {atom: grp.cosets.coset, capability: apply}
  - {atom: grp.foundations.subgroup, capability: apply}
---

Odd plus odd is even. We say this as if one could add *odd* to *odd*, although each of the two is a whole crowd of numbers. It makes sense because it does not matter which odd numbers one takes. The sum is always even.

So the integers are cut into two blocks, and the blocks can be added. Can the blocks of other groups be multiplied in this way?

In $S_3$ let $H = \lbrace e, (1\,2) \rbrace$, and take the left cosets of $H$ as blocks. The factor on the right moves first.

$$\begin{aligned} H &= \lbrace e, (1\,2) \rbrace \\ (1\,3)H &= \lbrace (1\,3), (1\,2\,3) \rbrace \\ (2\,3)H &= \lbrace (2\,3), (1\,3\,2) \rbrace \end{aligned}$$

To multiply two blocks, pick a member of each, multiply them, and see in which block the product lies. Let us multiply the second block by itself. With $(1\,3)$ and $(1\,3)$ we get $e$, which lies in $H$. With $(1\,2\,3)$ and $(1\,2\,3)$ we get $(1\,3\,2)$, which lies in $(2\,3)H$. We asked one question and got two answers.

[Here is the whole table][^bad] of $S_3$, coloured by blocks. If blocks could be multiplied, each of its nine squares would have one colour. For $\lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$ in place of $H$ there are four squares, and [each has one colour][^good].

[^bad]: ![bad]
  Rows and columns run through $H$, then $(1\,3)H$, then $(2\,3)H$. A cell shows the block of the product, row times column. Cells filled like the top left square are $H$, cells filled like the square below it are $(1\,3)H$, and empty cells are $(2\,3)H$.

[^good]: ![good]
  The same six elements in two blocks: the three even permutations, filled, then the three swaps, empty.

:::pause
Look at the first table once more, inside one of the nine squares. In which direction does the colour change, and in which does it not?
+++
Along a row the colour stays, and from one row to the other it may change. So it does no harm to pick another member of the second block. The harm comes from the first.
:::

::drills how-many-blocks

:::write guess short | A guess
What decides whether the blocks of a subgroup can be multiplied? And could it work for a cut whose blocks are not the cosets of any subgroup? Say what you expect.
:::

## What stands in the way

Let us see why the blocks failed to multiply. Let $H$ be any subgroup of any group. Pick two members of one block, $a$ and $an$ with $n$ in $H$, and two members of a second block, which may be the same one, $b$ and $bn'$ with $n'$ in $H$. Is the product $an \cdot bn'$ in the block of $ab$?

The element $n'$ stands on the right, and there it does no harm. But $n$ stands on the wrong side of $b$. To bring it to the right of $b$ [we have to pay][^carry]:

$$nb = b\,(b^{-1}nb) .$$

Then

$$an \cdot bn' = ab \cdot (b^{-1}nb)\,n' .$$

This lies in $abH$ exactly when $b^{-1}nb$ lies in $H$.

Every $n$ in $H$ and every $b$ in the group can occur here. So the blocks multiply exactly when $H$ contains $b^{-1}nb$ for all of them. And when $b$ runs through the group, so does its inverse. We may as well write $gng^{-1}$. Such an element is called a *conjugate* of $n$.

[^carry]: ![carry]
  Two ways from $e$ to $nb$. An arrow multiplies on the right by what stands beside it. If one goes along $b$ first, the second step is $b^{-1}nb$, which need not be $n$.

:::atom grp.cosets.normal-subgroup | The condition we have found
A subgroup $H$ of a group $G$ is *normal* if

$$ghg^{-1} \in H \quad\text{for all } g \in G \text{ and } h \in H .$$

One writes $H \trianglelefteq G$.
:::

:::aloud
$H \trianglelefteq G$ | H is normal in G
:::

Met without its history, this looks like one condition among many that one might put on a subgroup. We did not choose it. We wanted to multiply cosets, and the computation told us what we need for that.

:::atom grp.cosets.coset-multiplication-well-defined | When cosets multiply
Let $H$ be a subgroup of a group. The rule

$$(aH)(bH) = abH$$

gives the same answer for every choice of members exactly when $H$ is normal.

In fact $H$ is already normal if $ab$ and $a'b$ lie in the same block whenever $a$ and $a'$ are members of $H$ and $b$ is any element.
:::

The last sentence is worth a look. The products $eb$ and $hb$ lie in one block exactly when $b^{-1}hb$ lies in $H$. So these few cases already contain the whole condition.

::live grp-cosets/own-blocks

In an abelian group $ghg^{-1} = h$, so there every subgroup is normal. This is why nobody has to think about it with odd and even.

:::atom grp.cosets.pair-residues-quaternions-and-s3 | A group that is not abelian
In $Q_8 = \lbrace \pm 1, \pm i, \pm j, \pm k \rbrace$ take the blocks $\lbrace 1, -1 \rbrace$, $\lbrace i, -i \rbrace$, $\lbrace j, -j \rbrace$ and $\lbrace k, -k \rbrace$. Here $ij = k$ and $ji = -k$. A member of the second times a member of the third is $k$ or $-k$, and so lies in the fourth.

The subgroup $\lbrace 1, -1 \rbrace$ is normal, because $1$ and $-1$ commute with everything.
:::

A member of a coset is a name for it: $a$ is a name for $aH$. Many rules in mathematics are stated through a name, as ours was, and one can test them all in the same way. Give the thing another name, and see whether the answer changes.

::drills other-names

## The same condition in other clothes

If $H$ is normal, then $nb = b\,(b^{-1}nb)$ says that one may carry $n$ past $b$, and that what comes out on the other side is again in $H$. It need not be the same element.

::drills carry

So every $nb$ lies in $bH$, and by carrying in the other direction every $bn$ lies in $Hb$, the set of all $nb$ with $n$ in $H$. One calls $Hb$ a *right coset* of $H$. The two sets $Hb$ and $bH$ are the same, although a single element may be written in them with different members of $H$. Conversely, if $Hb = bH$ for every $b$, then each $nb$ is some $bn'$, and $b^{-1}nb$ lies in $H$. So this is another way to say that $H$ is normal, and there are more.

:::atom grp.cosets.normal-subgroup-equivalences | Ways to say that $H$ is normal
Let $H$ be a subgroup of $G$. Each of these says that $H$ is normal in $G$:

- $gHg^{-1} \subseteq H$ for every $g$ in $G$;
- $gHg^{-1} = H$ for every $g$ in $G$;
- $gH = Hg$ for every $g$ in $G$;
- every left coset of $H$ is a right coset of $H$;
- with each element $h$, $H$ contains all its conjugates $ghg^{-1}$;
- $ab$ lies in $H$ exactly when $ba$ does, for all $a$ and $b$ in $G$;
- if all members of one left coset are multiplied by all members of another, the products make up a left coset again.
:::

:::pause
The first line asks for an inclusion, and the second for an equality. Why is the first enough?
+++
Because it is asked for every $g$. So it holds for $g^{-1}$ too: $g^{-1}Hg \subseteq H$. Multiply by $g$ on the left and by $g^{-1}$ on the right, and this becomes $H \subseteq gHg^{-1}$.

For one single $g$ the inclusion [is not enough][^one-g].
:::

[^one-g]: Take the maps $q \mapsto \alpha q + \beta$ of $\mathbb{Q}$, with $\alpha$ and $\beta$ rational and $\alpha \ne 0$. Conjugating by $q \mapsto 2q$ sends the translations by integers to the translations by [even integers](/atom/grp.cosets.false-one-sided-containment). So there $gHg^{-1}$ is smaller than $H$.

:::pause
Why does the sixth line say the same as the first? Compare $ab$ with $ba$.
+++
They are conjugates: $ab = a\,(ba)\,a^{-1}$. So if $H$ is normal, it contains both or neither.

In the other direction, let $h$ lie in $H$, and take $a = gh$ and $b = g^{-1}$. Then $ba = h$ lies in $H$, and so must $ab = ghg^{-1}$.
:::

The fourth line looks weaker than the third. But $g$ lies in $gH$, and the only right coset that contains $g$ is $Hg$. And in the last line $ab$ is one of the products, so the left coset that they make up can only be $abH$. This says that the blocks multiply.

Which form should one use? The one that fits what one knows. To compute, take the first. If the cosets are at hand, compare left with right. If the conjugates are known, see whether $H$ takes each family of them whole or not at all.

::drills forms

## Any blocks at all

So far the blocks were cosets. But one could cut a group into pieces in many other ways. Perhaps some clever cut has blocks that multiply, and has nothing to do with a subgroup.

Take $\mathbb{Z}/3$, cut into $\lbrace 0 \rbrace$ and $\lbrace 1, 2 \rbrace$. The second block plus itself contains $1 + 1 = 2$ and $1 + 2 = 0$. This cut fails.

Let us suppose that we have a cut that works, in any group. Write $a \sim b$ if $a$ and $b$ lie in the same block. That blocks multiply means that

$$a \sim a' \ \text{ and } \ b \sim b' \quad\text{give}\quad ab \sim a'b' .$$

Every element $c$ lies in one block with itself. So if $a \sim b$, then also $ca \sim cb$ and $ac \sim bc$. We may multiply by whatever we like, on either side.

We were given no subgroup. If there is one, where should it be? A subgroup contains $e$. So look at the block of $e$, and call it $N$. If $x \sim e$ and $y \sim e$, then $xy \sim ee = e$. So $N$ is closed under products. The rest is yours.

::drills multiply-relations

The last step can be taken backwards. If $a^{-1}b$ lies in $N$, multiply $e \sim a^{-1}b$ by $a$ on the left, and $a \sim b$ comes out. So the block of $a$ is [the whole coset $aN$][^turned].

:::atom grp.cosets.compatible-partition-is-normal-cosets | There are no other blocks
Let a group be cut into blocks in such a way that the blocks multiply. Then the block of $e$ is a normal subgroup $N$, and the blocks are the cosets of $N$.

And the cosets of every normal subgroup are blocks that multiply.
:::

[^turned]: ![turned]
  The residues modulo $9$. The block of $0$ is $N = \lbrace 0, 3, 6 \rbrace$. Adding $1$ to its members gives the block of $1$, and adding $2$ the hollow one.

So one block knows all the others. If you want to cut a group into blocks that multiply, you only have to say what lies together with $e$.

:::recall guess
We looked for a condition on subgroups. Then we allowed any cut at all, and found no others that work.
:::

::drills cuts

::live grp-cosets/own-blocks show=any

Where did we use that we are in a group? We multiplied by $x^{-1}$, by $g^{-1}$ and by $a^{-1}$. Let us see what happens where one cannot do that.

:::pause yes
Cut the natural numbers $0, 1, 2, 3, \dots$ into $\lbrace 0 \rbrace$ and [all the others][^nat]. Can these two blocks be added?
+++
A sum of two natural numbers is $0$ only if both are $0$. So if we know in which blocks $a$ and $b$ lie, we know in which block $a + b$ lies.
:::

[^nat]: ![nat]
  Two blocks. The large one is not the small one moved along.

:::atom grp.cosets.false-compatible-partition-in-a-monoid | Too much to hope for
*"Wherever there is an associative multiplication with an identity, blocks that multiply are the translates of the block of the identity."*

The natural numbers with addition refute this. The blocks $\lbrace 0 \rbrace$ and $\lbrace 1, 2, 3, \dots \rbrace$ can be added, but the translates of $\lbrace 0 \rbrace$ are single points.
:::

The numbers $1$ and $2$ lie in one block. In a group we would multiply by an inverse and find this out from the block of the identity. Here there is no $-1$ to add, and the block of $0$ does not show it.

## What to take with you

- If a rule is stated through a name, change the name and see whether the answer changes.
- To find the right definition, write down what you want to be true and compute until you see what is missing. Give that a name.
- In a group, a cut whose blocks multiply can be read off from the block of $e$.

:::write whole-proof proof | A proof from memory
Let $H$ be a subgroup of a group $G$. Prove that the rule $(aH)(bH) = abH$ gives the same answer for every choice of members exactly when $H$ is normal in $G$.
+++ hint
In one direction, carry a member of $H$ past $b$. In the other direction, $eH = hH$ for each $h$ in $H$. Multiply this coset by $bH$ under both names.
+++
Let $H$ be normal. Take other members $an$ of $aH$ and $bn'$ of $bH$, with $n$ and $n'$ in $H$. Then
$$an \cdot bn' = ab\,(b^{-1}nb)\,n' .$$
Here $b^{-1}nb$ lies in $H$ because $H$ is normal, and so does its product with $n'$. So $an \cdot bn'$ lies in $abH$, and the answer is the same.

Now suppose that the answer never depends on the members. Let $h$ be in $H$ and $g$ in $G$, and put $b = g^{-1}$. As $eH = hH$, we get $ebH = hbH$. So $b^{-1}hb$ lies in $H$. This is $ghg^{-1}$. So $H$ is normal.
:::

The blocks can now be multiplied. Do they form a group? And if so, which one?

## Problems

::problem x.grp.cosets.normal-subgroups.01

::problem x.grp.cosets.quotient-group.06

::problem x.grp.cosets.quotient-group.05

::problem x.grp.cosets.quotient-group.21

::problem x.grp.cosets.quotient-group.23
