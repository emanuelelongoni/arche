---
id: dev.alg.corners.names.zero-inverse
title: Can one always find equations if one may name more operations?
status: draft
commission: the reading "which-names-help" of the inquiry "varieties" in docs/proposals/levels/designs/varieties.yaml
mathematics: dev.alg.corners.names.zero-inverse/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

There is a field with $2$ elements, one with $3$, one with $4$ and one with $5$. There is none with $6$.

Nobody has ever described the fields by equations. The trouble seems to be that $0$ has no inverse. So let us give it one, by convention: $0^{-1} = 0$. Now $x^{-1}$ is defined for every $x$. (It is only a convention. For $0$ the product $0 \cdot 0^{-1}$ is $0$ and not $1$.) And one can write down laws, for example

$$x \cdot x^{-1} \cdot x = x .$$

This holds for every $x$ in every field, also for $x = 0$.

:::write guess line
Will it work with this new operation and a few more laws? Or with another clever operation? And does it matter that there is no field with $6$ elements? Guess.
:::

Let us recall what is known. A [*law*][^law] says that two terms have the same value, whatever one puts in for the letters. If laws hold in some algebras, they also hold in their parts, in their images and in their products. So [whoever leaves a class in one of these three ways](/read/dev.alg.laws.preserved.none-and-some) has shown that no laws describe it. And if one can never leave it, [then laws do describe it](/read/dev.alg.closure.models-laws.two-lists). This is Birkhoff's theorem.

[^law]: Also called an identity, or simply an equation. A *part* is a subset that is closed under all operations. An *image* is what a homomorphism makes of the algebra. In a *product* one calculates in each place separately, and there may be infinitely many places.

But all this depends on which operations are named. *What if we name more?*

## A name that helps

Look at the groups in which every element has exactly one square root. The rational numbers with addition are such a group. There a "square root" of $x$ is a $y$ with $y + y = x$, and this is one half of $x$.

:::pause
The operations are those of a group: $+$, $0$ and $-x$. Leave the class by a part of $\mathbb{Q}$. Then leave it by an image: look at $\mathbb{Q}/\mathbb{Z}$, where numbers are equal if they differ by an integer.
+++
The part $\mathbb{Z}$ is a group, but $1$ has no half in it.

In $\mathbb{Q}/\mathbb{Z}$ every element has a half. But $0$ has two of them. The classes of $0$ and of $\frac12$ are different, and the double of each is the class of $0$.
:::

So no laws in these operations describe the class. Now we give the square root a name, $r$. Written as in any group, we ask for

$$r(x)\, r(x) = x \qquad \text{and} \qquad r(x x) = x .$$

:::pause
The first law says that $r(x)$ is a square root of $x$. Show that the second one makes it the only one.
+++
Let $y y = z z$. Then $y = r(y y) = r(z z) = z$. So two different elements never have the same square. Hence no $x$ has two square roots.
:::

Conversely, if every element has exactly one square root, let $r(x)$ be this root. Then both laws hold. [So the class is described by laws after all](/atom/alg.corners.eg-square-roots), the laws of groups and these two.

What has become of the two ways out? *They are closed.* A part must now be closed under $r$ as well, and $\mathbb{Z}$ is not, since [half of $1$ is missing][^boxes]. And $\mathbb{Q}/\mathbb{Z}$ is no image any more. For if one identifies $0$ with $1$, one must also identify $r(0) = 0$ with $r(1) = \frac12$, and these do not differ by an integer.

[^boxes]: ![boxes]
  The same numbers with two boxes of tools. With the first box one never leaves $\mathbb{Z}$. With the second one does.

:::note
*An equation cannot say that something exists. But it can speak of what has a name.*
:::

::drills roots

## The inverse of zero

With $0^{-1} = 0$ the inverse has a name too, and it is defined everywhere. So why should it not work?

:::atom alg.corners.false-more-names | Do names always help?
Give each field the operations $+$, $-$, $\cdot$, $0$, $1$ and $x \mapsto x^{-1}$, where $0^{-1} = 0$. Then every algebra with these operations and with more than one element in which all laws of the fields hold is a field.
:::

This is false. Take pairs $(a, b)$ with $a$ modulo $2$ and $b$ modulo $3$, and calculate in each place separately. Every law that holds in all fields holds in the first place and in the second, so it holds for the pairs. But

$$(1, 0) \cdot (0, 1) = (0, 0) .$$

In a field a product is $0$ only if a factor is. So these $6$ pairs are no field. It does not matter which laws one writes down, and how many.

Try it. Write a law of your own that holds in the fields with $2$, $3$ and $5$ elements. It will hold for the pairs.

::live alg-corners/fields

:::pause
What is $(1, 0)^{-1}$? And what is $(1, 0) \cdot (1, 0)^{-1}$? Say in one sentence why the name did not help here, although it helped with the square root.
+++
$(1, 0)^{-1} = (1, 0)$, since $1^{-1} = 1$ and $0^{-1} = 0$. The product is $(1, 0)$, which is neither $0$ nor $1$.

The axiom does not say "there is exactly one". It says "$x = 0$ *or* there is $y$ with $xy = 1$". In the pair $(1, 0)$ the first place fulfils only the second half, and the second place only the first half. So the pair fulfils neither.
:::

*A name can take the place of "exists". It cannot take the place of an "or" between two equations, if in one place of a product only the first is true and in another place only the second.*

## No name at all

Perhaps $x^{-1}$ was the wrong choice. There are many other things one could name, and one could name infinitely many. Can we exclude them all at once?

Yes, by counting. If a class is described by laws, whatever the operations are, it contains with two algebras also their product. If one has $m$ elements and the other $n$, the product has $mn$.

:::atom alg.corners.sizes | Sizes multiply
Let a class of algebras be described by laws, with any operations. Let $S$ be the set of all whole numbers $n \ge 1$ such that some member has exactly $n$ elements.

(a) $1$ belongs to $S$, and with $m$ and $n$ also $mn$ does.

(b) $S$ is not the set that consists of $1$ and the numbers of elements of the finite fields. So whatever operations one gives to the fields, they are never described by laws, not even if one admits the algebras with one element.
:::

For (b) we still owe a proof that no field has $6$ elements.

:::pause
Suppose that $K$ is a field with $6$ elements. Then $6x = 0$ for every $x$, since [the order of an element divides the order of the group](/read/dev.grp.foundations.order-divides-group-order.circles), here of $K$ with addition. Show that $1 + 1 = 0$ or $1 + 1 + 1 = 0$. Why are both impossible?
+++
$(1 + 1)(1 + 1 + 1) = 6 \cdot 1 = 0$, and in a field one of the factors must be $0$.

If $1 + 1 = 0$, then $x + x = 0$ for all $x$. [In a finite group in which this holds the number of elements is a power of $2$.][^cauchy] If $1 + 1 + 1 = 0$, it is a power of $3$ in the same way. But $6$ is neither.
:::

[^cauchy]: If a prime $p$ divides the number of elements, there is an element of order $p$. This is [Cauchy's theorem](/read/dev.grp.actions.cauchy.rotating-tuples). Here all elements except $0$ have order $2$, so $2$ is the only such prime.

:::recall guess
So the missing field with $6$ elements is not a detail. *It proves that no choice of operations will ever help.*
:::

The finite fields have the sizes $2, 3, 4, 5, 7, 8, 9, 11, 13, 16, \dots$, the powers $p^k$ of primes with $k \ge 1$. No other size is possible, by the same argument with Cauchy's theorem. And [each of these occurs](/atom/fld.power.one-field), which we only quote. A class that is described by laws and contains a member with $2$ elements and one with $3$ also has one with $6$ and one with $12$. And which sets of sizes do occur? [Exactly those that (a) allows.][^gratzer]

[^gratzer]: That is, for every set $S$ of whole numbers $n \ge 1$ that contains $1$ and with $m$ and $n$ also $mn$, there are operations and laws for which $S$ is the set of the finite sizes. George Grätzer proved this in $1967$. It is not proved here.

::drills sizes

## Which sentences can be bought with a name?

:::pause
A law passes to parts, images and products. [Other sentences lose one of the three](/read/dev.alg.laws.preserved.none-and-some): "there is" can be lost in a part, "if" in an image, "or" in a product. Which of these losses can a new name prevent?
+++
The first. If the partner has a name, a part must contain it. The second sometimes: with a name $r$ for the root the law $r(yy) = y$ says that from $yy = zz$ follows $y = z$. The third not, if the "or" stands between two equations, and in one place of a product only the first is true and in another only the second. For insert elements of the product for the letters. Then an equation is true for them exactly if it is true in each place, whatever is named.
:::

So one can sort the axioms.

- *Always the same.* This is a law already.
- *For each $x$ there is exactly one $y$ with $t(y) = x$*, where $t$ is a term, such as $yy$ above. The term may contain further letters, and then the name gets them too, as in $u y = x$ with $y = r(u, x)$. Give it a name $r(x)$ and write two laws: $t(r(x)) = x$ and $r(t(y)) = y$. If the condition on $y$ has another form, "every solution is equal to it" is in general a sentence with "if".
- *There is at least one $y$ with …* One can give a name to a chosen solution. But then the choice belongs to the algebra. The same group with two different choices counts as two algebras.
- *If …, then …*, with one equation on each side. Such a sentence passes to products and parts. It may fail in images, and then no laws describe the class. Sometimes a name and a law replace it, as with $r$: from $r(yy) = y$ one gets that $yy = zz$ implies $y = z$.
- *… or …*, with one equation on each side. If in one place of a product only the first is true and in another only the second, then neither is true in the product. Often one sees this already in the sizes.

:::pause
In a *chain* any two elements can be compared. Name the smaller of two elements $x \wedge y$ and the larger one $x \vee y$. There are chains of every size, so the sizes forbid nothing. Can some more names help to describe the chains by laws?
+++
No. Take the product of two chains with two elements $0 < 1$. Whatever else is named, $\wedge$ and $\vee$ work in each place. So $(0, 1) \wedge (1, 0) = (0, 0)$. This is neither of the two, so they cannot be compared. The guilty word is again "or": $x \wedge y = x$ *or* $x \wedge y = y$.
:::

::drills sort

:::write whole-proof proof | No operations for the fields
Prove that one cannot give operations to every field, of whatever kind, such that the algebras that arise, together with those isomorphic to them and those with one element, are exactly the algebras in which certain laws hold. You may use that there are fields with $2$ and with $3$ elements.
+++ hint
Which size must then occur?
+++
Suppose one can. Take the fields with $2$ and with $3$ elements, with the operations that they have received. The laws hold in both, so they hold in their product, which has $6$ elements. So the product is isomorphic to one of the algebras that come from fields, and there is a field $K$ with $6$ elements.

In the additive group of $K$ we have $6x = 0$ for all $x$. So $(1 + 1)(1 + 1 + 1) = 0$, and one factor is $0$. If $1 + 1 = 0$, then $x + x = x(1 + 1) = 0$ for all $x$. So every element other than $0$ has the additive order $2$. But by Cauchy's theorem a group with $6$ elements has an element of order $3$. If $1 + 1 + 1 = 0$, every element other than $0$ has the order $3$, and there should be one of order $2$. Both are contradictions.
:::

A class of algebras that is described by laws is called a *variety*.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Whether laws describe a class depends on which operations have a name.
- "For each $x$ there is exactly one $y$ with $t(y) = x$" can be replaced by a name and two laws. The new operation can exclude some parts and images, as $r$ does with $\mathbb{Z}$ and $\mathbb{Q}/\mathbb{Z}$.
- An "or" between two equations cannot be replaced, if in one place of a product only the first can be true and in another only the second.
- The finite sizes of a class that is described by laws can be multiplied. The sizes of the fields cannot, so no operations help.
:::

## Problems

::problem x.alg.corners.names

:::write cyclic-names proof | Cyclic groups
1. Let $S$ be the set of all numbers of elements of finite cyclic groups. Does the counting argument exclude that the cyclic groups are described by laws?
2. Show that no choice of further operations helps, if the operation of the group keeps its name.
3. The groups in which every element is a product of at most one square and one cube: are they described by laws in the operations of a group?
+++ hint
For the second part take a product of two groups with two elements.
+++ hint
For the third part try $x = y^2 z^3$ with powers of $x$.
+++
1. No. There is a cyclic group with $n$ elements for each $n \ge 1$, so $S$ contains all whole numbers $n \ge 1$. This set contains $1$ and all products.
2. Let the cyclic groups get further operations, and suppose that the algebras that arise, with those isomorphic to them, are described by laws. The cyclic group $C$ with two elements is one of them. So $C \times C$ is one too. But the operation of the group works in each place, so $C \times C$ is a group with four elements in which $x x = e$ for all $x$. A cyclic group with four elements has an element of order $4$. So $C \times C$ is not cyclic, a contradiction.
3. Yes, and it is the class of all groups. For $x = x^{-2} \cdot x^3 = (x^{-1})^2 \cdot x^3$ holds in every group. *Sometimes "there is" is no condition at all, because a term does it.*
:::

:::write no-fixed-point proof | Nothing stays where it is
Consider the sets with one operation $f$ such that $f(f(x)) = x$ for all $x$ and $f(x) \ne x$ for all $x$.

1. Which finite sizes occur?
2. Show that no further operations help to describe this class by laws, even though the product of two sizes is again a size.
3. Now take only the sets that are not empty. Which of these lead out of the class: parts that are not empty, images, products of at least one set, the product of no sets? Name every guilty one.
+++ hint
Which size belongs to every class that laws describe?
+++
1. The elements come in pairs $x, f(x)$. So the size is even, and every even size occurs. (The empty set would have size $0$.)
2. In an algebra with one element all laws hold, since any two terms have the same value. So an algebra with one element belongs to every class that laws describe. In it $f(x) = x$ for the only $x$. So the class cannot be described, whatever is named besides $f$.
3. The images and the product of no sets. A part that is not empty inherits both properties. In a product of at least one set $f(x) = x$ would mean that no place changes, but in each place something does. The product of no sets has one element, and $f$ leaves it where it is. So it leads out. An image can lead out: identify all elements, and one element is left.
:::
