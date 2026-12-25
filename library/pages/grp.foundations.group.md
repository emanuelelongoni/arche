---
id: grp.foundations.group
status: draft
reading:
  - id: dev.grp.foundations.units-of-a-monoid.undo
    says: What adding, turning and shuffling have in common, and how the three laws come out of it.
  - id: dev.grp.foundations.one-sided-axioms.how-little
    says: How little one has to check.
  - id: dev.grp.foundations.generalised-associativity.any-bracketing
    says: Why brackets may be left out in products of any length.
  - id: dev.grp.foundations.cayley-table-latin.each-once
    says: What the laws mean for the table of a group.
  - id: dev.grp.order.every-set-a-group.some-operation
    says: Which sets can be made into groups.
says: |-
  A *group* is a set $G$ with a rule that makes of any two elements $a, b \in G$, in this order, an element $ab \in G$, such that

  - $(ab)c = a(bc)$ for all $a, b, c \in G$;
  - there is an element $e \in G$ with $ea = a = ae$ for all $a \in G$;
  - for each $a \in G$ there is an element $a^{-1} \in G$ with $aa^{-1} = e = a^{-1}a$.

  One calls $e$ the *identity* and $a^{-1}$ the *inverse* of $a$. There is only one of each.
needs: 'What a set is, and what it means to do one map after another. Where the elements are moves, $ab$ means: first $b$, then $a$.'
techniques:
  - atom: tech.insert-a-cancelling-pair
    name: Insert something and its inverse
    says: 'Write $a^{-1}a$ where nothing stands. It changes nothing, and now one can set brackets in another way.'
  - name: Recognise an element by what it does
    says: 'To show that $x$ is the inverse of $a$, show that $ax = e$. To show that $x$ is the identity, show that $xx = x$. In a group that is enough.'
  - atom: tech.check-on-generators
    name: Look at a few elements that make the others
    says: 'If every element is a product of some few and their inverses, many questions about the group can be decided on these.'
neighbours:
  same:
    items:
      - atom: grp.foundations.division-characterisation
        name: A non-empty set with an associative product in which one can divide
        says: 'That is, for all $a$ and $b$ there are $x$ and $y$ with $ax = b$ and $ya = b$. The identity need not be asked for. It comes by itself.'
      - atom: cat.group.one-object
        name: A category with one object in which every arrow can be undone
        says: The arrows are the elements, and composing them is the product.
  stronger:
    items:
      - atom: grp.foundations.monoid
        name: A monoid
        says: 'Associative and with an identity, but not every element need have an inverse: the numbers $0, 1, 2, \dots$ under addition, or all maps of a set to itself.'
      - atom: cat.maps.groupoid
        name: A groupoid
        says: 'Everything can be undone, but not any two things can be combined: a way from $x$ to $y$ can be followed only by a way that begins at $y$.'
  weaker:
    items:
      - atom: grp.foundations.abelian-group
        name: An abelian group
        says: 'One in which $ab = ba$ for all $a$ and $b$. It is often written with $+$.'
      - atom: grp.foundations.cyclic-group
        name: A cyclic group
        says: One that consists of the powers of one element.
  elsewhere:
    items:
      - atom: grp.permutations.cayley
        name: A set of permutations that contains, with any two, their composite, and with each its inverse
        how: every group is a copy of one
        says: 'If such a set is not empty, it is a group. And every group $G$ looks like one: let $a$ move the set $G$ by $x \mapsto ax$.'
      - atom: grp.foundations.units-of-a-monoid
        name: The elements that have an inverse, where not all have one
        how: a case of this
        says: 'Among the matrices of one size, or the numbers modulo $n$, under multiplication, those that can be inverted form a group.'
  confused:
    items:
      - atom: grp.foundations.false-latin-square-is-a-group-table
        name: A table in which each element stands once in each row and column
        says: 'Every group table is like this. But not every such table is a group, for brackets may matter.'
      - atom: grp.foundations.false-closed-subset-is-subgroup
        name: A part of a group that contains the products of its elements
        says: 'It need not be a group. The whole numbers from $1$ on contain all their sums, but not $0$.'
      - atom: grp.foundations.false-a-finite-set-is-a-group
        name: A set
        says: 'The rule belongs to the group. The same four things can be multiplied like the moves of a mattress, or like the remainders modulo $4$, and these are different groups.'
  next:
    items:
      - atom: grp.foundations.subgroup
        name: A subgroup
        says: A part of a group that is a group under the same rule.
      - atom: grp.homs.homomorphism
        name: A homomorphism
        says: A map from one group to another that respects products.
      - atom: grp.actions.action
        name: An action
        says: 'A group that moves something. This is where most groups come from, and what they are used for.'
---

## Turning the mattress

:::note
![mattress]
*Four positions.* The head of the bed is at the top. The mark is at one corner of the mattress, and it is hollow when it lies below. Each move also leads back, and $s$ exchanges the other two positions as well. (The question is Brian Hayes’s, who asked it in *American Scientist* in 2005.)
:::

One is told to turn a mattress every few months, so that it wears evenly. It can lie on its bed in four positions: either side can be up, and either end at the head. So one would like a simple rule: *always do the same thing*, and after four times the mattress has been in all four positions. What should one do?

There are three ways to move it, besides leaving it as it is. One can spin it by half a turn as it lies, call this $s$. One can roll it over sideways, $r$, so that the head stays at the head. Or one can tip it over lengthwise, $t$. If $s$ is done twice, the mattress lies as before. The same is true for $r$, and for $t$. So whichever one chooses, *always the same* visits two positions and no more. There is no such rule.

We have not tried anything out. We calculated, and what we calculated with was not numbers but moves: $ss = e$, $rr = e$, $tt = e$, where $e$ is “leave it”. One can also combine different ones. Spin it and then roll it, and it lies as if it had been tipped: $rs = t$. So here is a rule after all, if one can remember what one did last time: spin, roll, spin, roll, and so on.

:::write alternate short | Does it work?
Follow the mattress through spin, roll, spin, roll. Does it pass through all four positions? Would “spin, tip, spin, tip” do as well?
+++ hint
Write down which move carries the first position to each later one.
+++
The positions are reached from the first by $e$, then $s$, then $rs = t$, then $st = r$, then $rr = e$. All four occur. With “tip” the moves are $e$, $s$, $ts = r$, $sr = t$, and then $tt = e$, all four again. Any two different ones of the three moves will do, taken in turn.
:::

A group is a set of things with which one can calculate in this way. Any two can be combined, one of them does nothing, each can be undone, and brackets do not matter. Nothing is said about what the things are.

| The elements | $ab$ | $e$ | $a^{-1}$ |
| --- | --- | --- | --- |
| the whole numbers | $a + b$ | $0$ | $-a$ |
| the real numbers except $0$ | $a \cdot b$ | $1$ | $1/a$ |
| the remainders modulo $12$, the hours of a clock | add, and drop twelves | $0$ | $12 - a$, and $0$ for $0$ |
| the four moves of a mattress | first $b$, then $a$ | leave it | $a$ itself |
| the permutations of a set | first $b$, then $a$ | everything stays | send everything back |
| the invertible $n \times n$ matrices over a field | the matrix product | the identity matrix | the inverse matrix |

In the first four lines the order does not matter. In the fifth it does as soon as the set has three elements, and in the last as soon as $n \ge 2$.

::drills recognise

## What one can do with it

:::note
*From which side?* If the order matters, multiply both sides of an equation on the *same* side. From $ax = b$ one gets $x = a^{-1}b$, and in general not $ba^{-1}$.
:::

One can solve equations. That is almost all, and it is a lot.

:::claim solve | One solution, always
Let $a$ and $b$ be elements of a group. Then exactly one $x$ has $ax = b$, namely $a^{-1}b$, and exactly one $y$ has $ya = b$, namely $ba^{-1}$.
+++
If $ax = b$, multiply on the left by $a^{-1}$: $x = a^{-1}(ax) = a^{-1}b$. So there is no other solution. And this is one: $a(a^{-1}b) = (aa^{-1})b = b$. In the same way for $y$, on the right.
:::

Three consequences are used all the time.

- *One can cancel.* From $ax = ay$ follows $x = y$.
- *Half of a check is enough.* If $xx = x$, then $x = e$, for $x$ and $e$ both solve $xz = x$. If $ab = e$, then $b = a^{-1}$, and so $ba = e$ too.
- *The inverse of a product turns the order round.* $(ab)^{-1} = b^{-1}a^{-1}$, since $ab\,b^{-1}a^{-1} = e$. Who has put on socks and then shoes takes off the shoes first.

A proof that uses only the three laws holds in every line of the table at once, and in every group that nobody has thought of yet.

::drills calculate

## Why this is the right definition

:::write find-it line
Suppose you want every equation $ax = b$ and every equation $ya = b$ to have a solution. What do you need? Try to solve $ax = b$, and write down each thing you use.
:::

To get rid of $a$, one multiplies by something that undoes it. So there must be inverses, and something that they lead to, which does nothing. And in between one has written $a^{-1}(ax) = (a^{-1}a)x$. These are the three laws. Each is used, and in the other direction nothing else is needed: if the set is not empty, brackets do not matter and all these equations have solutions, then [there is an identity, and there are inverses](/atom/grp.foundations.division-characterisation). So a group is a non-empty set with an associative product in which one can always divide.

There is a second reason. Take any object, and all the ways to change it that can be undone and that keep what one cares about: the distances, the bed, the sum of two vectors. Doing one after another is again such a change, so is undoing one, and so is doing nothing. Brackets do not matter, since $(ab)c$ and $a(bc)$ both mean: first $c$, then $b$, then $a$. So the symmetries of anything form a group. And [every group arises in this way](/atom/grp.permutations.cayley).

Now change the laws one at a time.

| What is changed | What happens |
| --- | --- |
| Brackets may matter | Let $e$ do nothing, and let $aa = ab = ba = bb = e$. In this set of three elements $a$ has two inverses, $a$ and $b$. And $(aa)b = b$, but $a(ab) = a$ |
| Inverses are not asked for | The whole numbers under multiplication: $2x = 3$ has no solution, and $0x = 0y$ does not give $x = y$ |
| The laws only from the left: $ea = a$, and $a^{-1}a = e$ | Nothing is lost. [The other halves follow](/atom/grp.foundations.one-sided-axioms) |
| $ea = a$ from the left, but $aa^{-1} = e$ from the right | Too little. On a set with two elements let $ab = b$ always. Each element is a left identity, and one cannot cancel on the right |
| One more law: $ab = ba$ | The abelian groups. They are easier, but the permutations of three things are not among them |

::drills laws

## Techniques

::techniques

## Its neighbours

::neighbours

## Problems

:::write square-bed proof | A square bed
A square mattress has eight positions. (a) Is there a single move that, done again and again, takes it through all eight? (b) Find two moves which, done in turn, take it through all eight.
+++ hint
For (a): four of the moves turn it over. What happens when such a move is done twice?
+++ hint
For (b): take two moves that turn it over, about different lines. Which single move is the first followed by the second?
+++
(a) No. The turns come back after at most four steps, for four quarter turns make a whole one. The moves that turn it over come back after two. So no move passes through more than four positions.

(b) Let $x$ turn it over about a line through the middles of two opposite sides, and $y$ about a diagonal. The angle between the lines is an eighth of a full turn, and $q = yx$ is a turn by twice that angle, a quarter. Do $x$ and $y$ in turn. After an even number of steps the position is one of $e, q, q^2, q^3$, reached after $0$, $2$, $4$ and $6$ steps. In these the side that was up is up. After one more step $x$ it is one of $x, xq, xq^2, xq^3$, and these are four different positions with the other side up. So in eight steps all eight occur.
:::

:::write divide proof | Dividing is enough
Let $G$ be a non-empty set with an associative product. Suppose that for all $a, b \in G$ there are $x, y \in G$ with $ax = b$ and $ya = b$. Show that $G$ is a group.
+++ hint
Take one element $a$, and an $e$ with $ea = a$. Show that $eb = b$ for every $b$: write $b$ as $ax$.
+++ hint
Now every $b$ has a $c$ with $cb = e$, and $c$ has a $d$ with $dc = e$. Compute $bc$.
+++
Choose $a \in G$, and $e$ with $ea = a$. Let $b \in G$, and $x$ with $ax = b$. Then $eb = e(ax) = (ea)x = ax = b$. So $e$ does nothing from the left, to any element.

For $b \in G$ take $c$ with $cb = e$, and $d$ with $dc = e$. Then
$$bc = e(bc) = (dc)(bc) = d\big((cb)c\big) = d(ec) = dc = e .$$
So $c$ is an inverse of $b$ from both sides. And $be = b(cb) = (bc)b = eb = b$, so $e$ does nothing from the right either. All three laws hold.
:::

::problem x.grp.foundations.group-axioms.13
