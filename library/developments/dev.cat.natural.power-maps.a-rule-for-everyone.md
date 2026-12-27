---
id: dev.cat.natural.power-maps.a-rule-for-everyone
title: What is a rule that works for all groups alike?
status: draft
commission: the reading "what-natural" of the inquiry "same-everywhere" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.natural.power-maps.a-rule-for-everyone/checks/
mathematics: dev.cat.natural.power-maps.a-rule-for-everyone/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

You are to invent a rule. Somebody gives you a group and an element $x$ of it, and your rule answers with an element of the same group. It has to do this for every group and every element.

The rule may be as complicated as you like. It may count the elements of the group, look through all subgroups, and treat commutative groups in another way than the others. There is a single condition. It must agree with every homomorphism $f : G \to H$. If $x$ has the answer $y$, then $f(x)$ must have the answer $f(y)$.

"Answer with $x \cdot x$" is such a rule, because $f(x \cdot x) = f(x) \cdot f(x)$. "Always answer with the neutral element" is another one. How many are there?

:::write guess line
What do you think? A few, infinitely many, more than one could ever describe?
:::

## One question decides

The condition looks harmless. Try to use the freedom.

:::pause
"In a commutative group answer with $x$, in all other groups with the neutral element." Does this rule agree with every homomorphism?
+++
No. The three rotations of a triangle form a commutative group $A$. It lies in the group $S$ of all six symmetries, which is not commutative. Let $f : A \to S$ be the inclusion and $x$ a rotation that moves something. In $A$ the answer is $x$, so in $S$ the answer for $f(x) = x$ should be $x$ too. But there it is the neutral element.
:::

The rule has looked at the whole group, and this was its undoing. An answer for $x$ in one group already fixes the answer for $f(x)$, for every homomorphism $f$ from there to another group.

Now ask the rule one single question. Take the group $\mathbb{Z}$ of the integers with addition, and the element $1$. The answer is some integer $n$.

Then we know all other answers. Let $x$ be an element of any group $G$. There is a [homomorphism][^one] $h : \mathbb{Z} \to G$ with $h(1) = x$, namely $h(k) = x^k$. The answer for $1$ is $n$, so the answer for $x = h(1)$ must be $h(n) = x^n$.

Conversely each integer $n$ gives a rule, since $f(x^n) = f(x)^n$. And different integers give different rules, since they already answer differently for $1$ in $\mathbb{Z}$.

[^one]: A homomorphism that begins at the integers is known by its value at $1$, and this value can be any element. [More about it](/read/dev.grp.homs.maps-from-cyclic.one-choice).

:::atom cat.natural.power-maps | Only the powers
The rules that agree with all homomorphisms are the rules $x \mapsto x^n$, one for each integer $n$.

If one asks in addition that the rule is a homomorphism $G \to G$ for every group $G$, then only $x \mapsto x$ and $x \mapsto e$ are left.
:::

So there are infinitely many, but they stand in a single row, one for each integer. The second sentence is a problem at the end.

::drills rules

::live cat-natural/own-rule

:::pause
Now the rule gets *two* elements $x$ and $y$ of the same group, and answers with one. Again it has to agree with all homomorphisms. Which rules can you think of?
+++
For instance $x y$, or $y x$, or $x y x^{-1} y^{-1}$. In general one can take any word in $x$, $y$ and their inverses, since homomorphisms keep products and inverses.

There are no others. Instead of $\mathbb{Z}$ take the [free group][^free] with two generators $a$ and $b$, and ask the rule about these two. The answer is a word in $a$ and $b$. Then the answer for $x$ and $y$ has to be the same word in $x$ and $y$.
:::

[^free]: Its elements are the words in $a$, $b$, $a^{-1}$, $b^{-1}$, where neighbours that undo each other are cancelled. For any two elements $x$, $y$ of any group exactly one homomorphism sends $a$ to $x$ and $b$ to $y$.

## The square

A rule is a map from the elements of $G$ to the elements of $G$, one map for each group. So it goes from a [functor][^functor] to a functor. Here both are the same, the one that sends a group to the set of its elements. But the condition can be asked for any two.

[^functor]: A construction that works on objects and on arrows, and keeps identities and composites. [More about it](/read/dev.cat.natural.preserves.through-and-back).

:::atom cat.bidual.transformation | Natural transformations
Let $F, G : \mathcal C \to \mathcal D$ be functors. A *natural transformation* $\alpha$ from $F$ to $G$ gives for each object $X$ of $\mathcal C$ an arrow $\alpha_X : F(X) \to G(X)$, such that for each arrow $f : X \to Y$ of $\mathcal C$

$$G(f) \circ \alpha_X = \alpha_Y \circ F(f) .$$
:::

:::aloud
$\alpha_X$ | alpha X
$F(f)$ | F of f
:::

The arrow $\alpha_X$ is called the *component* at $X$. The equation says that [two ways round a square][^square] are the same: first $\alpha$ and then $f$, or first $f$ and then $\alpha$.

[^square]: ![square]
  From the upper left corner to the lower right one. Along the top and down, or down and along the bottom, the result is the same.

Many old friends pass this test. For each group $A$ there is the projection $A \to A^{\mathrm{ab}}$ onto its largest commutative quotient. A homomorphism $f : A \to B$ sends the class of $x$ to [the class of $f(x)$](/atom/cat.natural.abelianisation), and this is just what the square says.

:::aloud
$A^{\mathrm{ab}}$ | A ab
:::

The determinant is another one. It goes, for a fixed $n$, from the matrices with $n$ rows and $n$ columns over a commutative ring to the elements of the ring. Let $f$ be a homomorphism between two such rings with $f(1) = 1$. Whether one first computes the determinant of a matrix and then applies $f$, or first applies $f$ to all entries and then computes the determinant, the result is the same. For the determinant is made of sums, differences and products of the entries, and $f$ keeps these. So for a matrix of integers one may reduce modulo $7$ before or after computing the determinant.

Naturality is not a matter of taste. One proves it for an arbitrary arrow, or one refutes it with a single one.

::drills square

## Natural maps between actions

A group $G$ is a category with one object, and [an action of $G$ on a set](/read/dev.cat.natural.preserves.through-and-back) is a functor from it to the sets. What is a natural transformation between two of them?

:::atom cat.natural.equivariant | Maps that respect the action
Let $G$ act on $X$ and on $Y$. A natural transformation between the two functors is a map $\varphi : X \to Y$ with

$$\varphi(g \cdot x) = g \cdot \varphi(x) \quad \text{for all } g \text{ in } G \text{ and } x \text{ in } X .$$
:::

There is only one object, so there is only one component $\varphi$. And there is one square for each $g$. That is all. Such maps are called *equivariant*.

::drills actions

## As many, and still not the same

When are two functors the same for all practical purposes?

:::atom cat.bidual.iso | Natural isomorphisms
A *natural isomorphism* is a natural transformation all of whose components are isomorphisms.
:::

:::pause
If one replaces all the components $\alpha_X$ of a natural isomorphism by their inverses, does one get a natural transformation again? Or does one have to check this in each case?
+++
One always gets one. [Take the square](/atom/cat.bidual.undo) $G(f) \circ \alpha_X = \alpha_Y \circ F(f)$. Put $\alpha_Y^{-1}$ after both sides and $\alpha_X^{-1}$ before them. This gives $\alpha_Y^{-1} \circ G(f) = F(f) \circ \alpha_X^{-1}$, and this is the square for the inverses.
:::

Is so much needed? Perhaps it is enough that $F(X)$ and $G(X)$ are isomorphic for each $X$, and then one just chooses an isomorphism each time.

Take a set of three books. In how many ways can one put them in a row? In $6$. And how many rearrangements are there, that is, bijections from the set to itself? Also $6$. For $n$ books it is $n!$ both times.

:::atom cat.natural.false-pointwise | Rows and rearrangements
*"If $F(X)$ and $G(X)$ are isomorphic for every object $X$, then there is a natural isomorphism from $F$ to $G$."*

This is false. For a finite set $X$ let $S(X)$ be the set of its rearrangements, and $L(X)$ the set of the ways to put it in a row. Take the bijections as arrows. A bijection $f : X \to Y$ carries a row to the row of the images, and a rearrangement $\sigma$ to $f \circ \sigma \circ f^{-1}$, which does with the new names what $\sigma$ does with the old ones. $S(X)$ and $L(X)$ always have equally many elements. But there is no natural transformation from $S$ to $L$ at all.
:::

::drills unchanged

Suppose that there is one. It assigns a row to each rearrangement. Which row belongs to the rearrangement that changes nothing? Take two books, and [exchange them][^books]. The rearrangement that changes nothing is carried to itself: whatever the books are called, nothing is changed. So its row would have to be carried to itself as well. But if one exchanges the two books, each row becomes the other.

[^books]: ![books]
  Left the two rearrangements of the books $A$ and $B$, right the two rows. The curved arrows show what becomes of them if the names of the books are exchanged.

Among the rearrangements there is always one that stays in its place, the one that changes nothing. Among the rows of two or more books there is none. One gets from each row to each other one by exactly one rearrangement, but no row is the first one. This is [like points without an origin](/read/dev.grp.actions.torsor.points-without-origin). Whichever row one chooses, some rearrangement will change the choice.

:::write any-functor proof | One element decides
Let $U$ be the functor that sends a group to the set of its elements, and let $F$ be any functor from groups to sets. Show that the natural transformations from $U$ to $F$ correspond to the elements of the set $F(\mathbb{Z})$. Which case have we had?
+++ hint
Send $\alpha$ to $\alpha_{\mathbb{Z}}(1)$. For the way back let $u$ be in $F(\mathbb{Z})$. For $x$ in $G$ you have the homomorphism $h : \mathbb{Z} \to G$ with $h(1) = x$. What can you do with $F(h)$?
+++
For $x$ in a group $G$ let $h_x : \mathbb{Z} \to G$ be the homomorphism with $h_x(1) = x$. Let $\alpha$ be natural, and $u = \alpha_{\mathbb{Z}}(1)$. The square for $h_x$ gives $\alpha_G(x) = \alpha_G(h_x(1)) = F(h_x)(u)$. So $\alpha$ is known if $u$ is known.

Conversely let $u$ be any element of $F(\mathbb{Z})$, and define $\alpha_G(x) = F(h_x)(u)$. Is this natural? Let $f : G \to H$ be a homomorphism. Then $f \circ h_x$ sends $1$ to $f(x)$, so $f \circ h_x = h_{f(x)}$. So $F(f)(\alpha_G(x)) = F(f \circ h_x)(u) = F(h_{f(x)})(u) = \alpha_H(f(x))$. And $\alpha_{\mathbb{Z}}(1) = F(h_1)(u) = u$, since $h_1$ is the identity of $\mathbb{Z}$.

We have had the case $F = U$. There $u$ is an integer $n$, and $\alpha_G(x) = h_x(n) = x^n$.
:::

This is a famous argument. If a rule for all arrows into a thing agrees with composition, one [asks the identity](/read/dev.cat.maps.known-by-maps.ask-the-identity). Here it is the same with all arrows out of a thing. The elements of $G$ are the arrows from $\mathbb{Z}$ to $G$, and we have asked $1$ in $\mathbb{Z}$, which belongs to the identity of $\mathbb{Z}$. In any category one can put an object $A$ in the place of $\mathbb{Z}$, and the arrows from $A$ to $G$ in the place of the elements of $G$. Then it is called the *lemma of Yoneda*.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A family of maps is natural if it agrees with all arrows. This is an equation for each arrow, and one can check it.
- The condition is strong. A rule for all elements of all groups is known by its answer to one question, and only the powers are left.
- Between actions of a group the natural transformations are the equivariant maps.
- Two functors with isomorphic values need not be naturally isomorphic. To see it, look for something that is unchanged on one side, and ask what it could become on the other.
:::

## Problems

:::write heisenberg proof | Which powers are homomorphisms?
Let $n$ be an integer, and suppose that $x \mapsto x^n$ is a homomorphism for *every* group. Show that $n = 0$ or $n = 1$.

You may use the group of all triples of integers with $(a, b, c)(a', b', c') = (a + a', b + b', c + c' + a b')$. Its neutral element is $(0, 0, 0)$, and the inverse of $(a, b, c)$ is $(-a, -b, ab - c)$.
+++ hint
Take $x = (1, 0, 0)$ and $y = (0, 1, 0)$, and compare $(xy)^n$ with $x^n y^n$.
+++
We have $x^n = (n, 0, 0)$ and $y^n = (0, n, 0)$, so $x^n y^n = (n, n, n^2)$. And $xy = (1, 1, 1)$. If one multiplies $(k, k, c)$ on the right by $(1, 1, 1)$, one gets $(k + 1, k + 1, c + 1 + k)$. So $(xy)^n = (n, n, \frac{n(n+1)}{2})$, because the third entries satisfy $\frac{(n+1)(n+2)}{2} = \frac{n(n+1)}{2} + 1 + n$ for every integer $n$, and one can go from $0$ in both directions.

If the two are equal, then $n^2 = \frac{n(n + 1)}{2}$, so $n^2 = n$, and $n = 0$ or $n = 1$. Both are possible, for $x \mapsto e$ and $x \mapsto x$ are always homomorphisms.
:::

:::write rings proof | The same for rings
Now somebody gives you a *commutative ring* and an element $x$, and your rule answers with an element of the same ring. It has to agree with all homomorphisms of commutative rings that send $1$ to $1$. Find all rules.
+++ hint
Which ring takes the place of $\mathbb{Z}$? You need a ring with an element that can be sent anywhere, in exactly one way.
+++
Take the ring $\mathbb{Z}[t]$ of the polynomials with integer coefficients and its element $t$. For each element $x$ of a commutative ring $R$ there is exactly one homomorphism $\mathbb{Z}[t] \to R$ that sends $t$ to $x$. It puts $x$ in the place of $t$.

The answer for $t$ is a polynomial $p(t)$. So the answer for $x$ has to be $p(x)$. Conversely $x \mapsto p(x)$ is a rule for each $p$, since $f(p(x)) = p(f(x))$. Different polynomials give different rules, because they already give different answers for $t$. So the rules are the polynomials with integer coefficients.
:::
