---
id: dev.grp.foundations.cayley-table-latin.each-once
title: Why does each element stand once in every row of a group table?
status: draft
commission: table in docs/proposals/levels/designs/group-laws.yaml
purpose: >-
  For a reader who knows what a group is: why equations have exactly one solution, what this says about the table of a
  group, how small groups are found from it, and what the table does not show at once.
assumes:
  - {atom: grp.foundations.group, capability: apply}
  - {atom: grp.foundations.inverse-of-product, capability: read}
---

A group has four elements $e$, $a$, $b$, $c$, and $e$ is the identity. We write its *table*: in the row of $x$ and the column of $y$ stands $xy$. The first row and the first column are known.

| | $e$ | $a$ | $b$ | $c$ |
|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $c$ |
| $a$ | $a$ | | | |
| $b$ | $b$ | | | |
| $c$ | $c$ | | | |

:::pause
Can the same symbol stand twice in the row of $a$? Suppose that $ab = ac$.
+++
Multiply by $a^{-1}$ from the left: $a^{-1}(ab) = a^{-1}(ac)$. By the law of brackets this is $(a^{-1}a)b = (a^{-1}a)c$, so $b = c$. But $b$ and $c$ are different. So no symbol stands twice.
:::

There are four places in the row and four symbols, and none stands twice. So each stands there exactly once.

:::pause
Let $aa = b$. Complete the table.
+++
In the row of $a$ the symbols $e$ and $c$ are missing. In the column of $c$ there is already a $c$. So $ac = e$ and $ab = c$. In the same way $ca = e$ and $ba = c$. Go on in this way:

| | $e$ | $a$ | $b$ | $c$ |
|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $c$ |
| $a$ | $a$ | $b$ | $c$ | $e$ |
| $b$ | $b$ | $c$ | $e$ | $a$ |
| $c$ | $c$ | $e$ | $a$ | $b$ |
:::

A single entry has decided everything. Is this always so? And does every table that is completed in this way belong to a group?

## Equations

:::atom grp.foundations.cancellation-solve-left | Solving an equation
In a group the equation $ax = b$ has exactly one solution, $x = a^{-1}b$.
:::

This says two things. If $ax = b$, then multiplying by $a^{-1}$ from the left gives $x = a^{-1}b$, so there is no other solution. And $a(a^{-1}b) = (aa^{-1})b = b$, so this one is a solution.

:::pause
Solve $ya = b$. Is the solution the same?
+++
Now multiply from the right: $y = ba^{-1}$. If the group is not abelian, this can be different from $a^{-1}b$.
:::

From the equation one gets two rules that are used all the time.

:::atom grp.foundations.cancellation-left | Cancelling
If $ax = ay$ in a group, then $x = y$. In the same way $xa = ya$ gives $x = y$.
:::

The factor must stand on the same side of both products. From $ax = ya$ nothing of this kind follows.

:::atom grp.foundations.idempotent-is-identity | How to recognise the identity
If $xx = x$ in a group, then $x = e$.
:::

For $xx = xe$, and $x$ can be cancelled.

## Multiplying moves the elements about

It is useful to look at a whole row at once. Fix $a$ and send each $x$ to $ax$. This is a map from the group to itself, the *left translation* by $a$. The row of $a$ is the list of its values.

:::atom grp.foundations.translations-are-bijections | Nothing is lost and nothing doubled
Let $a$ be an element of a group $G$. The map $x \mapsto ax$ is a bijection from $G$ to $G$. So is the map $x \mapsto xa$.
:::

:::atom grp.foundations.translations-are-bijections.proof-write-down-the-inverse-map | It can be undone
The map $x \mapsto a^{-1}x$ undoes $x \mapsto ax$, for $a^{-1}(ax) = x$ and $a(a^{-1}x) = x$. A map that can be undone is a bijection. For $x \mapsto xa$ use $x \mapsto xa^{-1}$.
:::

In the table with $aa = b$, multiplying by $a$ [moves the four elements round in a circle][^circle].

[^circle]: ![circle]
  The left translation by $a$ in the group with $aa = b$. Every element is reached by exactly one arrow.

:::atom grp.foundations.cayley-table-latin | Each once
In the table of a finite group, every row and every column contains each element exactly once.
:::

:::atom grp.foundations.cayley-table-latin.proof | Rows and columns are translations
The row of $a$ lists the values of $x \mapsto ax$, and the column of $a$ lists those of $x \mapsto xa$. Both maps are bijections.
:::

The table shows more. If the rows and the columns are written in the same order, we have this:

:::atom grp.foundations.cayley-table-symmetric | The mirror
A finite group is abelian exactly when its table does not change if it is reflected in the diagonal from the upper left to the lower right.
:::

For the reflection exchanges the entries $xy$ and $yx$.

## All groups with at most four elements

Complete the tables in every possible way. With one, two and three symbols, one of which is the identity, there is only one way.

:::pause
Show it for three symbols $e$, $a$, $b$. What is $aa$?
+++
In the row of $a$ there is already an $a$, so $aa$ is $e$ or $b$. If $aa = e$, then $b$ remains for $ab$. But there is already a $b$ in the column of $b$. So $aa = b$ and $ab = e$. The columns then give $ba = e$ and $bb = a$.
:::

:::atom grp.foundations.eg-tables-of-order-at-most-four | Four symbols
With four symbols, one of which is the identity, there are exactly four tables in which each symbol stands once in every row and column. In three of them exactly one symbol besides $e$ has the square $e$. In the fourth all three have it. All four are tables of groups.
:::

To find them, begin with $aa$. If $aa = b$ or $aa = c$, everything else is decided, as we have seen. If $aa = e$, the row of $a$ and the row of $b$ are decided up to one choice: $bb$ can be $e$ or $a$. So one entry is not always enough.

The three tables of the first kind differ only in the names. If one renames the residues $0$, $1$, $2$, $3$ of the addition modulo $4$ in a suitable way, one gets each of them. In the table above, $e$, $a$, $b$, $c$ stand for $0$, $1$, $2$, $3$. The fourth table belongs to the symmetries of a rectangle that is not a square: to do nothing, to reflect in one axis, to reflect in the other, and to turn by a half-turn.

What does it mean that two groups are the same up to names?

:::atom grp.foundations.isomorphic-groups | Isomorphic groups
An *isomorphism* from a group $G$ to a group $H$ is a bijection $f : G \to H$ with $f(xy) = f(x)f(y)$ for all $x$ and $y$ in $G$. If there is one, the groups are called *isomorphic*, written $G \cong H$.
:::

:::atom grp.foundations.same-table | One table for two groups
Two groups are isomorphic exactly when they can be written with one and the same table: when there is a table of labels that becomes the table of the one group, and also that of the other, if each label is replaced by the element that it names.
:::

:::atom grp.foundations.same-table.proof | From name to name
Let the labels name the elements of $G$ by a bijection $s$ and those of $H$ by a bijection $t$. That the table fits says that

$$s(xy) = s(x)s(y) \quad\text{and}\quad t(xy) = t(x)t(y) ,$$

where on the left $xy$ is the entry of the table of labels. Send the element of $G$ with the label $x$ to the element of $H$ with the same label. This is a bijection, and it sends the product $s(x)s(y) = s(xy)$ to $t(xy) = t(x)t(y)$. So it is an isomorphism.

Conversely, let $f$ be an isomorphism from $G$ to $H$. Take the elements of $G$ as labels, and let $x$ name the element $f(x)$ of $H$. Then the table of $G$ becomes the table of $H$.
:::

:::atom grp.foundations.false-same-order-isomorphic | Is the number of elements enough?
*"Two groups with the same number of elements are isomorphic."*

The residues modulo $4$ with addition and the symmetries of a rectangle both have four elements. In the rectangle every element has the square $e$. Modulo $4$ the element $1$ does not have it, since $1 + 1 = 2$. An isomorphism $f$ carries $e$ to $e$, for $f(e)f(e) = f(ee) = f(e)$. And it carries squares to squares. So there is none.
:::

## Five symbols

Up to four symbols every table with an identity in which each symbol stands once in every row and column belongs to a group. Here is one with five.

| | $e$ | $a$ | $b$ | $c$ | $d$ |
|---|---|---|---|---|---|
| $e$ | $e$ | $a$ | $b$ | $c$ | $d$ |
| $a$ | $a$ | $e$ | $c$ | $d$ | $b$ |
| $b$ | $b$ | $d$ | $e$ | $a$ | $c$ |
| $c$ | $c$ | $b$ | $d$ | $e$ | $a$ |
| $d$ | $d$ | $c$ | $a$ | $b$ | $e$ |

:::pause
Here $aa = e$. What would the law of brackets say about $a(ab)$? What does the table say?
+++
The law says that $a(ab) = (aa)b = eb = b$. In the table $ab = c$ and $ac = d$. So $a(ab) = d$.
:::

One can see it [without any calculation][^five]. If $aa = e$ in a group, the translation by $a$, done twice, changes nothing. So it exchanges elements in pairs. Here it moves $b$, $c$ and $d$ round in a circle.

[^five]: ![five]
  The left translation by $a$ in the table with five symbols. Done twice it does not bring $b$ back.

:::atom grp.foundations.false-latin-square-is-a-group-table | The square is not enough
*"If each symbol stands once in every row and column, and there is an identity, the table is that of a group."*

The table with five symbols refutes this. The rule on rows and columns says that equations have exactly one solution. It says nothing about brackets.
:::

With four symbols there were so few tables that this could not be noticed.

## What to take with you

- To solve an equation in a group, multiply by an inverse, and always on the same side of both members.
- To understand a product $ax$ for all $x$ at once, look at the map $x \mapsto ax$. Ask whether it can be undone.
- To show that two groups are not isomorphic, find something that does not depend on the names, such as the number of elements with the square $e$.
- If a rule holds in all small cases, ask whether there is a reason for it, or whether there were only few cases.

## Problems

In the first problem $S_3$ is the group of the permutations of $\lbrace 1, 2, 3 \rbrace$. Here $(1\,2)$ exchanges $1$ and $2$, and $(1\,2\,3)$ sends $1$ to $2$, $2$ to $3$ and $3$ to $1$. Products are read from right to left. In the last problem the *invertible* residues are those that have an inverse for multiplication.

::problem x.grp.foundations.mixed-sheet.04

::problem x.grp.foundations.first-consequences.10

::problem x.grp.foundations.first-consequences.04
