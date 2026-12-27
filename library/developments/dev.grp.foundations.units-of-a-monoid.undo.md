---
id: dev.grp.foundations.units-of-a-monoid.undo
title: What do adding, shuffling and turning have in common?
status: draft
commission: doing-and-undoing in docs/proposals/levels/designs/group-laws.yaml
purpose: >-
  For a reader who begins with groups: what the three laws of a group say and where they come from, why the things that
  can be undone form a group, and how to find them among maps, matrices and residues.
raised: 2026-12-27
assumes: []
---

[Add five hours][^clock] to the time on a clock. Turn a square by a quarter turn. Shuffle a deck of cards by a fixed rule. Each of these is a step that can be followed by another step of its kind. And each can be undone: take five hours off, turn back, put the cards back.

:::pause
You put on your socks and then your shoes. How do you undo the two steps together?
+++
First take off the shoes, then the socks. The step that was done last is undone first.
:::

This is so for any two steps that can be undone. If $b$ is done first and then $a$, [one undoes $a$ first and then $b$][^back].

[^back]: ![back]
  Two steps, $b$ and then $a$. The step that undoes $a$ is written $a^{-1}$, and in the same way $b^{-1}$. The way back passes the same places in the opposite order.

What do hours, turns and shuffles have in common, and what can one say about all of them at once?

[^clock]: ![clock]
  Five hours after nine o'clock it is two o'clock.

:::write guess short | A guess
Every such step can be followed by another one, and it can be undone. What else do these steps share, whether they are hours, turns or shuffles? Write down one or two more properties that you would put into a definition.
:::

## Steps are maps

A step says for each place what the next place is. So it is a map from a set $X$ to itself. For the clock $X$ consists of the twelve hours. For the square it consists of the four corners. For a deck it consists of the $52$ places, and a shuffle says for the card in each place to which place it goes.

If $f$ and $g$ are maps from $X$ to $X$, the map $f \circ g$ sends $x$ to $f(g(x))$. So $g$ acts first and $f$ second: read from right to left. We write $fg$ for short, and call it the *product* of $f$ and $g$.

:::aloud
$f \circ g$ | f after g
$f(g(x))$ | f of g of x
$fg$ | f g
:::

::drills two-steps

Three steps make one step, in two ways: $(fg)h$ and $f(gh)$. Both send $x$ to $f(g(h(x)))$. So the brackets do not matter. And there is a step that changes nothing, the identity $\mathrm{id}$, with $\mathrm{id}\,f = f = f\,\mathrm{id}$.

But the order matters.

:::pause
Let $a$ exchange the cards in the places $1$ and $2$, and let $b$ exchange those in the places $2$ and $3$. Start with the cards $A, B, C$. What do you get if you do first $b$ and then $a$? And in the other order?
+++
First $b$ gives $A, C, B$, and then $a$ gives $C, A, B$. In the other order, $a$ gives $B, A, C$, and then $b$ gives [$B, C, A$][^cards].
:::

::live grp-foundations/own-steps

[^cards]: ![cards]
  Read from top to bottom. At the left $b$ is done first, at the right $a$. The dark line follows the card $A$.

Which maps can be undone? To undo $f$ is to find a map $g$ with $gf = \mathrm{id}$ and $fg = \mathrm{id}$.

:::atom grp.foundations.eg-bijections-of-a-set | Maps that can be undone
Let $X$ be a set. A map from $X$ to $X$ can be undone exactly when it is a *bijection*, that is, when every element of $X$ is the image of exactly one element.

The bijections of $\lbrace 1, \ldots, n \rbrace$ are called *permutations*. There are $n! = n(n-1) \cdots 1$ of them.
:::

If two elements have [the same image][^three], nobody can tell from the image where it came from. And if an element $y$ is not an image, then wherever the way back $g$ sends it, $f(g(y))$ is an image, and so it is not $y$. Otherwise send every element to the one it came from.

[^three]: ![three]
  Two maps from $\lbrace 1, 2, 3 \rbrace$ to itself. The first can be undone by turning the arrows round. The second cannot.

::live grp-foundations/own-steps show=undo

::drills undo-a-map

It does not matter what the elements of $X$ are called. Rename them, and rename them in the same way in the description of every step. Then a product of steps becomes the product of the renamed steps. A shuffle of three cards and a permutation of three numbers are the same thing with other names.

## The definition

We forget now that the steps were maps, and keep only what we have used.

:::atom grp.foundations.group | Group
A *group* is a set $G$ with an operation that makes of any two elements $a$ and $b$ an element $ab$ of $G$, such that:

1. $(ab)c = a(bc)$ for all $a$, $b$, $c$ in $G$;
2. there is an element $e$ with $ea = a$ and $ae = a$ for all $a$ in $G$;
3. for each $a$ in $G$ there is a $b$ in $G$ with $ab = e$ and $ba = e$.

The element $e$ is the *identity*, and $b$ is the *inverse* of $a$, written $a^{-1}$.
:::

An operation that satisfies the first law is called *associative*. We shall also say that brackets do not matter.

:::aloud
$a^{-1}$ | a inverse
$-a$ | minus a
:::

The number of elements of a finite group is its *order*. If $ab = ba$ for all elements, the group is *abelian*. Then the operation is often written as addition, with $0$ for the identity and $-a$ for the inverse.

:::recall guess
Which of your properties are in the list, and which are not?
:::

:::pause no
Do the rational numbers form a group with multiplication?
+++
The product of two rational numbers is rational, brackets do not matter, and $1$ is the identity. But $0 \cdot b = 0$ for every $b$, so $0$ has no inverse. Without $0$ they form a group.
:::

::drills test-the-laws

Is this the right list? One may ask whether more should be demanded, for instance that $ab = ba$. But the shuffles of three cards do not satisfy it, and we want to have them. One may ask whether less would do, and we shall come back to the third law. And one may ask whether the words "the identity" and "the inverse" are justified: could there not be two?

:::atom grp.foundations.neutral-element-unique | There is only one identity
For an operation on a set, suppose that $l$ satisfies $la = a$ for all $a$, and that $r$ satisfies $ar = a$ for all $a$. Then $l = r$. So there is at most one identity.
:::

:::atom grp.foundations.neutral-element-unique.proof-evaluate-the-product-of-the-two | Look at $lr$
As $l$ does nothing from the left, $lr = r$. As $r$ does nothing from the right, $lr = l$. So $l = r$.
:::

:::pause
Now let $b$ and $c$ satisfy $ba = e$ and $ac = e$. Show in the same way that $b = c$: put all three into one product.
+++
We compute [$bac$ in two ways][^meet]. We have $(ba)c = ec = c$ and $b(ac) = be = b$. By the first law the two are equal.
:::

[^meet]: ![meet]
  In the middle the product $bac$. Above, $b$ and $a$ are multiplied first, below, $a$ and $c$. A thin line leads to the factor that is left.

:::atom grp.foundations.inverse-in-a-monoid-unique | There is only one inverse
Let an operation satisfy the first two laws, with the identity $e$. If $ba = e$ and $ac = e$, then $b = c$. So an element has at most one inverse.
:::

The two proofs use the same idea. To show that two elements are equal, let them meet in one product, and compute it in two ways.

## The inverse of a product

:::atom grp.foundations.inverse-of-product | The last step is undone first
In a group $(ab)^{-1} = b^{-1}a^{-1}$ and $(a^{-1})^{-1} = a$.
:::

For $(ab)(b^{-1}a^{-1}) = a(bb^{-1})a^{-1} = aa^{-1} = e$, and in the same way in the other order. So $b^{-1}a^{-1}$ is an inverse of $ab$, and there is only one. And the equations that make $a^{-1}$ the inverse of $a$ also make $a$ the inverse of $a^{-1}$.

:::atom grp.foundations.false-inverse-of-product-keeps-the-order | The order kept
*"In every group $(ab)^{-1} = a^{-1}b^{-1}$."*

Take the exchanges $a$ and $b$ of the cards. Each is its own inverse. So $a^{-1}b^{-1} = ab$. But $(ab)^{-1} = b^{-1}a^{-1} = ba$, and we have seen that $ab \neq ba$. The rule holds for $a$ and $b$ exactly when $ab = ba$, for $a^{-1}b^{-1}$ is the inverse of $ba$.
:::

::live grp-foundations/own-steps show=back

With numbers one does not notice this, since for them $ab = ba$.

::drills in-the-other-order

## When not everything can be undone

A *monoid* is a set with an operation that satisfies the first two laws. So in a group everything can be undone, and in a monoid perhaps not.

:::atom grp.foundations.false-every-monoid-is-a-group | The third law does not follow
*"If the brackets do not matter and there is an identity, there are also inverses."*

The integers with multiplication refute this. The identity is $1$, but no integer $b$ satisfies $2b = 1$.
:::

:::pause
Which integers have an inverse for multiplication?
+++
Only $1$ and $-1$. Each of them is its own inverse. If $ab = 1$ for integers $a$ and $b$, neither is $0$, so $|a| \ge 1$ and $|b| \ge 1$, and $|a||b| = 1$. So $|a| = 1$. The two numbers $1$ and $-1$ form a group.
:::

That these two form a group is no accident.

:::atom grp.foundations.units-of-a-monoid | What can be undone forms a group
Let $M$ be a monoid. The elements of $M$ that have an inverse form a group with the operation of $M$.
:::

:::atom grp.foundations.units-of-a-monoid.proof-invertibles-are-closed | Check that nothing leads out
The identity is its own inverse. If $a$ and $b$ have the inverses $a'$ and $b'$, then $ab$ has the inverse $b'a'$, for

$$(ab)(b'a') = a\big(b(b'a')\big) = a\big((bb')a'\big) = aa' = e ,$$

and in the same way $(b'a')(ab) = e$. If $a$ has the inverse $a'$, then $a'$ has the inverse $a$. So the identity, products and inverses are again elements with an inverse. The first law holds for them because it holds in all of $M$.
:::

::drills leaves-the-set

So here is a way to find groups. Look for a set in which one can combine things without caring for brackets, and in which something changes nothing. Then take what can be undone. Among all maps from a set to itself one finds the bijections in this way.

:::atom grp.foundations.eg-invertible-matrices | Matrices
The real $n \times n$ matrices form a monoid with multiplication, and the identity matrix $I$ is the identity. The matrices with an inverse form a group, called $GL_n(\mathbb{R})$. For $n \ge 2$ it is not abelian.
:::

:::aloud
$GL_n(\mathbb{R})$ | G L n of R
$n \times n$ | n by n
:::

For $n = 2$ take these two matrices. To invert them, replace the $1$ outside the diagonal by $-1$.

$$\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix}\begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix} = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}, \qquad \begin{pmatrix} 1 & 0 \\ 1 & 1 \end{pmatrix}\begin{pmatrix} 1 & 1 \\ 0 & 1 \end{pmatrix} = \begin{pmatrix} 1 & 1 \\ 1 & 2 \end{pmatrix} .$$

For larger $n$ put them into the upper left corner of the identity matrix.

## The clock again

On a clock $9 + 5 = 2$. In general let $n \ge 1$, and say that two integers have the same *residue* modulo $n$ if their difference is a multiple of $n$. There are $n$ residues, those of $0, 1, \ldots, n - 1$. For every integer has the residue of its remainder on division by $n$, and two different numbers from $0$ to $n - 1$ differ by less than $n$, so their residues are different. We often write $a$ also for the residue of $a$. So $25 = 1$ modulo $12$.

:::atom grp.foundations.eg-residues-under-addition | Computing with residues
Residues are added and multiplied by adding and multiplying numbers that have them. The result does not depend on the numbers chosen. With addition, the residues modulo $n$ form an abelian group with $n$ elements.
:::

:::pause
Why does a product not depend on the numbers chosen? Take $a + kn$ and $b + ln$ instead of $a$ and $b$.
+++
The product $(a + kn)(b + ln) = ab + (al + kb + kln)n$ differs from $ab$ by a multiple of $n$. So it has the same residue. For the sum it is even easier: $(a + kn) + (b + ln) = (a + b) + (k + l)n$.
:::

The laws hold for residues because they hold for the integers that have them.

With multiplication, the residues form a monoid with the identity $1$. Which of them have an inverse? Modulo $12$ we have $5 \cdot 5 = 25 = 1$, so $5$ is its own inverse. In the same way $7 \cdot 7 = 49 = 1$ and $11 \cdot 11 = 121 = 1$. But the multiples of $4$ are only $0$, $4$, $8$, so $4$ has no inverse. The residues with an inverse are [$1$, $5$, $7$ and $11$][^units].

[^units]: ![units]
  The residues modulo $12$. The dark ones have an inverse. The other ones have a common divisor with $12$ that is greater than $1$.

To find the rule we need a fact about integers.

*If $a$ and $n$ have no common divisor except $1$ and $-1$, there are integers $x$ and $y$ with $ax + ny = 1$.* For look at all numbers $ax + ny$ with integers $x$ and $y$. There are positive ones, for example $n$. Let $d$ be the least positive one. Divide $a$ by $d$. The remainder is $a$ minus a multiple of $d$, so it is again a number of this kind. It is not negative and less than $d$, so it is $0$. So $d$ divides $a$, and in the same way it divides $n$. So $d = 1$.

:::atom grp.foundations.units-mod-n-form-a-group | The residues with an inverse
The residue of $a$ modulo $n$ has an inverse for multiplication exactly when $a$ and $n$ have no common divisor except $1$ and $-1$. These residues form an abelian group.
:::

:::atom grp.foundations.units-mod-n-form-a-group.proof-bezout | An inverse is an equation between integers
If $a$ and $n$ have no common divisor except $1$ and $-1$, there are $x$ and $y$ with $ax + ny = 1$. So $ax$ has the residue $1$, and $x$ gives the inverse.

Conversely, let $ab$ have the residue $1$. Then $ab - 1 = qn$ for some integer $q$. A common divisor of $a$ and $n$ divides $ab - qn = 1$.

That the residues with an inverse form a group is true in every monoid. It is abelian, since $ab = ba$ for integers.
:::

::live grp-foundations/inverses

:::pause
Find the inverse of $7$ modulo $30$.
+++
We look for $7x + 30y = 1$. As $30 = 4 \cdot 7 + 2$ and $7 = 3 \cdot 2 + 1$, we have $1 = 7 - 3 \cdot 2 = 7 - 3(30 - 4 \cdot 7) = 13 \cdot 7 - 3 \cdot 30$. So the inverse is $13$. Indeed $7 \cdot 13 = 91 = 1$ modulo $30$.
:::

::drills residues-with-inverse

## What to take with you

- To decide whether something is a group, ask first whether the operation stays inside the set. Then look at the brackets, the identity and the inverses, in this order.
- If two elements should be equal, look for a product in which both occur, and compute it in two ways.
- To undo several steps, undo the last one first.
- To find a group, take a set with an operation that satisfies the first two laws, and keep the elements that have an inverse.

:::write whole-proof proof | A proof from memory
A set $M$ has an operation with $(xy)z = x(yz)$ for all $x$, $y$, $z$ and an identity $e$. Prove that the elements of $M$ that have an inverse form a group with this operation.
+++ hint
Four things are to be shown. Does a product of two such elements have an inverse? Does $e$? Does the inverse of such an element? And why may brackets be moved?
+++
Let $a$ and $b$ have the inverses $a'$ and $b'$. Then $(ab)(b'a') = a(b(b'a')) = a((bb')a') = a(ea') = aa' = e$. In the same way $(b'a')(ab) = b'((a'a)b) = b'b = e$. So $ab$ has an inverse, and the operation does not lead out of the set. As $ee = e$, the identity has an inverse and lies in the set. The equations $aa' = e = a'a$ also say that $a$ is an inverse of $a'$, so $a'$ lies in the set. And brackets may be moved, since this is so for all elements of $M$.
:::

## Problems

In the first problem $[a]$ is the residue of $a$ modulo $n$, also called its class, and $\mathbb{Z}/n$ is the set of all residues. A *binary operation* on a set makes of any two of its elements an element of the set. Two integers are *coprime* if they have no common divisor except $1$ and $-1$. An operation on a set is *commutative* if $xy = yx$ for all $x$ and $y$. A *neutral element* is the same as an identity. A *left inverse* of $b$ is an $a$ with $ab = e$, and a *right inverse* of $b$ is a $c$ with $bc = e$.

::problem x.grp.foundations.group-axioms.09

::problem x.grp.foundations.group-axioms.14

::problem x.grp.foundations.binary-operations.13
