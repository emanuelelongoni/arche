---
id: dev.alg.laws.preserved.none-and-some
title: Which statements pass from an algebra to its parts, images and products?
status: draft
commission: the reading "what-a-law-survives" of the inquiry "laws" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.alg.laws.preserved.none-and-some/checks/
mathematics: dev.alg.laws.preserved.none-and-some/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A shepherd cannot count. He knows two words for the size of a flock: *none* and *some*. But he can add. None and none is none, none and some is some, and some and some is some.

His arithmetic is not bad. $x + y = y + x$ is true for him, and $x + 0 = x$, if $0$ is his "none". It does not matter how he sets the brackets. One would think that all our rules hold for him too, only with fewer numbers.

One evening two flocks come home, and each is joined by a flock of the same size $z$. If we count and find the two equally large now, we know that they were equally large before: from $x + z = y + z$ follows $x = y$. The shepherd only sees that both are now *some*. If he concludes that they had the same name before, he can be wrong. *None* and some is some, and *some* and some is some.

::live alg-laws/shepherd

:::write guess line
The order and the brackets do not matter for him either. But this rule has not survived his ignorance. What distinguishes it from the others? Guess.
:::

## What is a law?

The shepherd's numbers are an *image* of ours. The [map][^fold] that sends $0$ to "none" and all other numbers to "some" respects $+$ and $0$. It is a homomorphism from $\mathbb{N} = \{0, 1, 2, \dots\}$ onto his algebra with two elements.

[^fold]: ![fold]
  The numbers $0, 1, 2, \dots$, folded onto "none" and "some".

Now let us say what we mean by a law. In $x + y = y + x$ there are two [terms][^terms], and the claim is that they have the same value, whatever one puts in for the variables.

[^terms]: A *term* is a formula built from variables and the symbols of the operations. It gets a value in an algebra as soon as each variable has one. [More about terms](/read/dev.alg.laws.unique-reading.open-places).

:::atom alg.universal.variety | Identities
An *identity*, or law, is a pair of terms, written $t \approx t'$. It *holds* in an algebra $A$ if $t$ and $t'$ have the same value for every choice of values in $A$ for the variables.

The class of all algebras of a signature in which each identity of a given set holds is called a *variety*.
:::

Groups form a variety, if the product, the inverse and $e$ are the keys, that is, the operations. Its identities are $(xy)z \approx x(yz)$, $ex \approx x$, $xe \approx x$, $x^{-1}x \approx e$ and $xx^{-1} \approx e$. An identity never says "there is", never "if", never "or", and never "not". It says "always the same".

::drills holds

## Three ways to get a new algebra

From algebras one gets new ones in three ways: one takes a [part, an image, or a product][^three]. Does a law come along?

[^three]: A *part* is a subalgebra, a subset that is closed under the operations. An *image* of $A$ is an algebra onto which a homomorphism leads from $A$, for instance a [quotient](/read/dev.alg.structures.quotient.what-one-may-forget). In a *product*, of any number of algebras, the operations work [in each component](/read/dev.alg.structures.two-factors.three-corners).

*In a part* there is nothing to do. The law speaks of all elements of $A$, so it speaks of those in the part.

*In a product* each component goes its own way. If both sides agree in every component, they agree.

*In an image* one has to think for a moment, for the elements are other ones.

:::pause
Let $f : A \to B$ be a homomorphism that is onto, and let $x + y \approx y + x$ hold in $A$. Show that it holds in $B$. Where do you use that $f$ is onto?
+++
Let $b$ and $c$ be elements of $B$. Since $f$ is onto, there are $a$ and $a'$ in $A$ with $f(a) = b$ and $f(a') = c$. Then
$$\begin{aligned} b + c &= f(a) + f(a') = f(a + a') \\ &= f(a' + a) = f(a') + f(a) \\ &= c + b . \end{aligned}$$
If $f$ is not onto, nothing is known about elements that are not values.
:::

One *lifts* the elements to $A$, uses the law there, and comes back. The same works for every pair of terms, since a homomorphism [respects not only the keys but all terms][^respects].

[^respects]: $f(t(a_1, \dots, a_n)) = t(f(a_1), \dots, f(a_n))$. Go up the tree of $t$: at each key $f$ can be moved past it.

:::atom alg.laws.preserved | Laws survive
If an identity holds in $A$, it holds in every subalgebra of $A$ and in every image of $A$. If it holds in all algebras of a family, it holds in their product.
:::

So one gets many laws for free. The functions from $\mathbb{R}$ to $\mathbb{R}$ are a product of copies of $\mathbb{R}$, one for each point $x$. Therefore they satisfy all the laws of a commutative ring, and nobody has to check them. The continuous ones are a part of this ring. And the remainders modulo $n$ are an image of $\mathbb{Z}$.

::drills pass

## The shepherd's mistake

:::atom alg.laws.false-implications | Too much to hope for
*"If in $A$ certain values are equal whenever certain others are, then this is so in every image of $A$."*

In $\mathbb{N}$ the rule holds that $x + z = y + z$ gives $x = y$. In the image $\{\text{none}, \text{some}\}$ it does not: $\text{none} + \text{some} = \text{some} + \text{some}$, but none is not some.
:::

Let us try the proof and see where it stops. Take $x$ = none, $y$ = some, $z$ = some, and lift them, say to $0$, $5$ and $2$. Now we should use the rule for $0$, $5$ and $2$. But the rule begins with "if $x + z = y + z$", and $0 + 2$ is not $5 + 2$. For the shepherd the two sums are equal, and for us they are not. No other choice is better, since only $0$ becomes "none". *One can always lift the elements. The hypothesis need not come along.*

A law has no hypothesis. That is what distinguishes it from this rule, and why it survives in every image.

:::recall guess
Is this what you guessed?
:::

Yet in *groups* one may always cancel, in every image of every group. How can this be, if the rule is so fragile?

:::pause
Explain it. Which keys has a group that $\mathbb{N}$ does not have?
+++
A group has the inverse among its keys. From $xz = yz$ one gets $(xz)z^{-1} = (yz)z^{-1}$, and the laws of a group turn the two sides into $x$ and $y$. So in groups the rule is a *consequence of laws*. The laws survive, and the rule comes with them.
:::

So it helps to give a name to what one knows to exist. In $\mathbb{Z}$ with the keys $+$ and $0$, each $x$ has a partner $y$ with $x + y = 0$. The part $\mathbb{N}$ has lost most of these partners. As soon as the change of sign is a key, $\mathbb{N}$ is no part any more, and the partner is described by the law $x + (-x) \approx 0$.

There are other kinds of statements too. Here is a list. Each "yes" is proved in one or two lines. A statement that speaks about all elements, and does not say that one exists, holds in a part too. In an image one lifts elements, and in a product one [looks at the components][^partners]. Try some of them.

| Statement | in parts | in images | in products |
|---|---|---|---|
| a law: always $t = t'$ | yes | yes | yes |
| a rule: if $p = q$, then $t = t'$ | yes | no | yes |
| existence: to each $x$ there is a $y$ with $t = t'$ | no | yes | yes |
| a choice: for all values $t = t'$ or $p = q$ | yes | yes | no |

[^partners]: For existence, let $x$ be an element of the product. Choose for each component of $x$ a partner in that component. Together the partners form an element $y$, and the equation holds in every component. For infinitely many factors this choice uses the axiom of choice.

A "no" means that the statement *can* be lost, not that it always is.

:::pause
Two of the three entries "no" you can explain with what we have seen. Which? For the third let the choice be "for all values $xy = x$ or $xy = y$", and find an example.
+++
- *A rule in an image:* the shepherd.
- *Existence in a part:* the partners $y$ with $x + y = 0$, which $\mathbb{Z}$ has and its part $\mathbb{N}$ has not.
- *A choice in a product:* let $xy$ be the smaller of two numbers. Then always $xy = x$ or $xy = y$. In a product of two such algebras the smaller of $(1, 2)$ and $(2, 1)$, component by component, is $(1, 1)$, and this is neither of them.
:::

::drills lost

## What no list of laws can say

Now turn the theorem round. If a class of algebras is described by laws, one can never leave it by taking parts, images and products. So *whoever finds one way out has shown that no list of laws describes the class*, not even an infinite one.

:::pause
Fields have the keys $+$, $-$, $0$, $\cdot$ and $1$. Show that no laws in these keys describe the fields among all algebras with these keys.
+++
Take the product $K \times K$ of a field with itself. It satisfies all laws that hold in $K$. But $(1, 0) \cdot (0, 1) = (0, 0)$, although neither factor is $(0, 0)$, and in a field a product is $0$ only if a factor is. So $K \times K$ is no field. It has left the class.
:::

This is why [no definition of a field consists of laws alone][^elsewhere]. The product of two fields is no field. One can also leave by way of a part: $\mathbb{Z}$ is a part of $\mathbb{Q}$. One way out is enough.

[^elsewhere]: The remainders modulo $6$ show it too. They are the product of those modulo $2$ and modulo $3$, two fields. Geometers say that near each of its two points this ring is a field. [What is left if one looks only near a prime ideal?](/read/dev.ring.points.near.around-a-prime)

The other way round is true as well, and much less expected: *a class that contains some algebra with at least one element, and that one cannot leave in any of the three ways, is described by laws.* Here products of infinitely many algebras count too. This is [a theorem of Birkhoff](/atom/alg.universal.birkhoff). We do not prove it here.

::drills describe

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A law says that two terms always have the same value. No "if", no "or", no "there is".
- Laws survive in parts, images and products. For images, lift the elements, calculate above, and come back.
- A rule with "if" can be lost in an image: elements can be lifted, hypotheses need not.
- What follows from laws survives with them. That is why one can cancel in every image of a group.
- To show that no laws describe a class, leave it by a part, an image or a product.
:::

:::write whole-proof proof | Laws survive in images, from memory
Let $f : A \to B$ be a surjective homomorphism, and let the identity $t \approx t'$ hold in $A$. Prove that it holds in $B$. Then say in one sentence at which point the same proof fails for a rule "if $p = q$, then $t = t'$".
+++ hint
You must begin with arbitrary elements of $B$, not of $A$.
+++
Let $x_1, \dots, x_n$ be the variables that occur, and let $b_1, \dots, b_n$ be any elements of $B$. As $f$ is onto, there are $a_i$ in $A$ with $f(a_i) = b_i$. A homomorphism respects all terms. So
$$\begin{aligned} t(b_1, \dots, b_n) &= f(t(a_1, \dots, a_n)) \\ &= f(t'(a_1, \dots, a_n)) \\ &= t'(b_1, \dots, b_n) . \end{aligned}$$
For a rule one would have to use it in $A$, and for this one needs $p(a_1, \dots, a_n) = q(a_1, \dots, a_n)$. But we only know that $f$ sends the two sides to the same element.
:::

## Problems

::problem x.alg.laws.which-classes

:::write functions proof | A ring of functions
Let $C$ be the set of all continuous functions from $\mathbb{R}$ to $\mathbb{R}$, with $+$, $-$ and $\cdot$ for functions, calculated at each point, and with the constant functions $0$ and $1$. So $1$ is the function that is $1$ everywhere.

1. Why does $C$ satisfy all laws of a commutative ring?
2. In $\mathbb{R}$ we have: if $xy = 0$, then $x = 0$ or $y = 0$. Show that this is lost in $C$.
3. In $\mathbb{R}$ we also have: if $x^2 = 0$, then $x = 0$. Is this lost in $C$?
4. In $\mathbb{R}$ there is to each $x \neq 0$ a $y$ with $xy = 1$. For which functions $f$ in $C$ is there such a $g$ in $C$?
+++ hint
$C$ is a part of a product of copies of $\mathbb{R}$. Which of these statements are rules with "if" and one equation at the end?
+++
1. All functions from $\mathbb{R}$ to $\mathbb{R}$ form a product of copies of $\mathbb{R}$, one for each place. The laws of a commutative ring hold in $\mathbb{R}$, so they hold in the product. Sums and products of continuous functions are continuous, and so are $-f$ and the functions $0$ and $1$. So $C$ is a part of this product, and the laws hold there too.
2. Let $f(x) = \max(x, 0)$ and $g(x) = \max(-x, 0)$. Both are continuous, neither is the function $0$, and $f(x) g(x) = 0$ for all $x$. The statement has an "or" in it, and this can be lost in a product.
3. No. It is a rule: if $f \cdot f = 0$, then $f = 0$. Rules survive in products and in parts. Directly: if $f(x)^2 = 0$ for all $x$, then $f(x) = 0$ for all $x$.
4. Exactly for those that are nowhere $0$. If $f(x) g(x) = 1$ for all $x$, no value $f(x)$ is $0$. Conversely, if $f$ is nowhere $0$, then $\frac{1}{f(x)}$ is continuous. So $f \neq 0$ is not enough: $f(x) = x$ is not the function $0$, and it has no such $g$.
:::
