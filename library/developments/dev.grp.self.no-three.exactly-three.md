---
id: dev.grp.self.no-three.exactly-three
title: Which symmetries does a group make by itself?
status: draft
commission: the reading "what-conjugations-contribute" of the inquiry "aut" in docs/proposals/levels
mathematics: dev.grp.self.no-three.exactly-three/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Rename the elements of a group so that the table of products stays correct. The usual name of such a renaming is *automorphism*. We say *symmetry* of the group. The one that changes nothing counts, too.

The group with two elements has one symmetry. $C_3$ has two and $C_5$ has four. For if $p$ is a prime number, a symmetry of the numbers modulo $p$ is known from the image $a$ of $1$: it is multiplication by $a$. Every $a$ except $0$ will do, because one can divide by it. And $S_3$ has six, as we shall see.

*Now look for a group with exactly three.*

:::write guess line
Is there one among the small groups? Among the large ones? Among the infinite ones?
:::

::live grp-aut/symmetries

You will not find one. But how can one know this about *all* groups? We have not even looked at them. We ask instead: which symmetries does a group give us for nothing, whatever group it is?

## The first gift

:::write own short | A group of your own
Choose one group that you know well, and keep it: a group of remainders, of a figure, of permutations, of matrices. Which symmetries of it can you name now?
:::

Choose an element $g$ and send every $x$ to $gxg^{-1}$. This respects products, because the inner $g^{-1}g$ cancels:
$$gxg^{-1} \cdot gyg^{-1} = g\,xy\,g^{-1} .$$
And it can be undone, with $g^{-1}$ in place of $g$. So it is a symmetry. It is called *conjugation by $g$*, and we write $c_g$. The symmetries of this kind come from inside the group, and in books they are the *inner* automorphisms.

:::pause
When do $g$ and $h$ give the same conjugation?
+++
If $gxg^{-1} = hxh^{-1}$ for all $x$, then $h^{-1}g\,x = x\,h^{-1}g$ for all $x$. So $h^{-1}g$ commutes with everything. The elements that do so form the *centre* $Z(G)$ of the group. The converse is the same calculation. So $g$ and $h$ give the same conjugation exactly if $gZ(G) = hZ(G)$.
:::

:::atom grp.homs.inner-automorphisms | The conjugations
The conjugations of $G$ form a group $\operatorname{Inn}(G)$. It is a copy of $G/Z(G)$. If $f$ is any symmetry of $G$, then
$$f\,c_a\,f^{-1} = c_{f(a)},$$
so $\operatorname{Inn}(G)$ is normal in the group $\operatorname{Aut}(G)$ of all symmetries.
:::

The first statement is the [theorem on homomorphisms](/read/dev.grp.homs.first-isomorphism.dividing-out-the-kernel) for $g \mapsto c_g$. For the second, apply both sides to $x$. The left side is $f\bigl(a\,f^{-1}(x)\,a^{-1}\bigr) = f(a)\,x\,f(a)^{-1}$.

In $S_3$ only $e$ commutes with everything. So there are six different conjugations, and there are no other symmetries. Perhaps all symmetries of all groups are conjugations?

:::atom grp.homs.false-every-automorphism-inner | Are all symmetries conjugations?
"Every symmetry of a group is a conjugation."

No. In a commutative group $gxg^{-1} = x$, so there conjugation changes nothing. But [every permutation of the three elements $a, b, c$ of $V_4$](/read/dev.grp.products.aut-of-product-factorwise.more-than-pairs) is a symmetry.
:::

So [$S_3$ and $V_4$ have six symmetries each](/atom/grp.homs.pair-s3-and-v4), and for opposite reasons. In $S_3$ all six come from inside. In $V_4$ only the identity does.

::drills inside

## If there were three

Let $G$ have exactly three symmetries. They form a group with three elements, so it is cyclic. The conjugations are a part of it. So they form a cyclic group, too. This is already too much.

:::atom grp.homs.inn-not-cyclic | Cyclic only if trivial
If the conjugations of $G$ form a cyclic group, then $G$ is commutative, and there is only the conjugation that changes nothing.
:::

Why? Let $c_a$ generate all conjugations. Take any $g$. Then $c_g = c_a^k = c_{a^k}$ for some $k$, so $g = a^kz$ with $z$ in the centre. So all elements of $G$ are powers of *one* element $a$, times something that commutes with everything. Two such elements commute with each other:
$$a^kz \cdot a^mw = a^{k+m}zw = a^mw \cdot a^kz .$$

So a group with exactly three symmetries is commutative. The first gift is empty, and we need another.

## The second gift

:::pause
Which symmetry does every commutative group have?
+++
$x \mapsto x^{-1}$. If all elements commute, then $(xy)^{-1} = y^{-1}x^{-1} = x^{-1}y^{-1}$. If they do not all commute, it is no symmetry.
:::

:::atom grp.homs.inversion-automorphism | Turning over
The map $x \mapsto x^{-1}$ is a symmetry of $G$ exactly if $G$ is commutative.
:::

If one turns over twice, everything is as before. So inversion has the order two, or it is the identity. But a group with three elements has no element of order two, because [$2$ does not divide $3$](/read/dev.grp.cosets.lagrange.equal-cosets). So here inversion changes nothing: $x = x^{-1}$ for all $x$. We write $G$ with a plus sign. Then $x + x = 0$ for all $x$.

## The third gift

Now both gifts are empty. What sort of group is left? In it $x + x = 0$. So one can multiply its elements by $0$ and by $1$, the numbers modulo two, and it is *a vector space over the field with two elements*. [So it has a basis](/atom/grp.order.basis-exists), and this is true for infinite groups as well.

If the basis has at most one element, then $G$ has at most two elements and only one symmetry. So there are two different elements $u$ and $v$ in the basis. *Push $v$ by $u$*, and leave the other elements of the basis alone:
$$\alpha(x) = x + \varphi(x)\,u,$$
where $\varphi(x)$ is $1$ if $v$ is needed to build $x$, and $0$ if not. [This is a shear][^shear].

[^shear]: ![shear]
  The plane spanned by $u$ and $v$ has four elements. The shear exchanges $v$ and $u + v$.

It respects sums, since $\varphi$ does. Adding $u$ does not change whether $v$ is needed. So if one does it twice, one adds $\varphi(x)u$ both times, together $0$. And $v$ does move, to $v + u$. So the shear is a symmetry of order two. That cannot be, if there are three symmetries. *So there is no group with exactly three symmetries.*

:::atom grp.self.no-three | Never three
Let $G$ be a group, finite or infinite. If $\operatorname{Aut}(G)$ is cyclic and has more than one element, then it is finite and has an even number of elements. So no group has exactly $p$ symmetries, if $p$ is an odd prime number.
:::

:::note
*An infinite basis.* That every vector space has a basis, however large, is proved with the axiom of choice. For finite groups one does not need it. There one takes elements one after the other, each of which cannot be built from those before it.
:::

::drills which-gift

:::recall own
This was your group. Which gift does it get? If two of its elements do not commute, conjugation by one of them is a symmetry that moves the other. If all commute and some $x$ is not its own inverse, it gets the inversion. If neither is so and it has at least four elements, it gets the shear. And if it gets nothing, it has at most two elements.
:::

:::recall guess
There is none, neither small nor infinite. A group with three symmetries would have to do without three gifts at the same time: conjugation, inversion and the shear.
:::

:::write whole-proof proof | No odd number, and no endless circle
Let $G$ be a group whose symmetries form a cyclic group with more than one element. Show that the number of symmetries is finite and even.
+++ hint
It is enough to find a symmetry of order two. Why?
+++ hint
Go through the three gifts in turn.
+++
*Enough.* An infinite cyclic group has no element of order two. In a finite group the order of an element divides the number of elements. So it is enough to find a symmetry of order two.

*Conjugation.* The conjugations are a subgroup of a cyclic group, so they are cyclic. Let $c_a$ generate them. For every $g$ there is a $k$ with $c_g = c_{a^k}$, so $g = a^kz$ with $z$ in the centre. Any two elements of this form commute. So $G$ is commutative, and we write it with a plus sign.

*Inversion.* The map $x \mapsto -x$ is a symmetry. If it is not the identity, it has order two, and we are done.

*Shear.* Otherwise $x + x = 0$ for all $x$, so $G$ is a vector space over the field with two elements. If it had a basis with at most one element, $G$ would have at most two elements, and the identity would be its only symmetry. So there are two different elements $u, v$ in a basis. Let $\varphi(x)$ be the coefficient of $v$ in $x$, and $\alpha(x) = x + \varphi(x)u$. Since $\varphi$ respects sums, so does $\alpha$. Since $\varphi(u) = 0$, we have $\varphi(\alpha(x)) = \varphi(x)$ and $\alpha(\alpha(x)) = x + \varphi(x)(u + u) = x$. And $\alpha(v) = v + u \ne v$. So $\alpha$ is a symmetry of order two.
:::

## What to take with you

- A symmetry of a group is a renaming that respects all products. Each element makes one, by conjugation.
- Two elements make the same conjugation exactly if they differ by an element of the centre.
- To show that something does not exist, ask what every candidate would have to bring with it.
- Conjugation, inversion and shears. If one of these gifts is empty, that is itself a strong statement on the group.

## Problems

:::write three-arrows proof | A figure with exactly three symmetries
No group has exactly three symmetries. A drawing can.

(a) Draw $n \ge 3$ points on a circle and an arrow from each to the next. A symmetry of the drawing is a permutation of the points that carries arrows to arrows. Show that there are exactly $n$.

(b) Now arrows are forbidden. A drawing consists of points and of lines between them, and a symmetry is a permutation of the points that carries lines to lines. Find a drawing with exactly three symmetries, and prove it.

(c) Where would the proof of this page fail for drawings?
+++ hint
For (b): begin with a circle of nine points. Hang something on some of them, so that one can see in which direction it runs.
+++
(a) Let the points be the numbers modulo $n$, with an arrow from $x$ to $x + 1$. If a symmetry $f$ sends $0$ to $b$, it sends $1$ to the only point to which an arrow leads from $b$, which is $b + 1$, and so on. So $f(x) = x + b$. These $n$ maps are symmetries.

(b) Take a circle of nine points $0, 1, \dots, 8$, each joined to the next. To the points $0, 3, 6$ hang one more point each. To the points $1, 4, 7$ hang a tail of two points each. The points $2, 5, 8$ stay as they are. The drawing contains only one closed circle, so every symmetry $f$ carries the nine points to themselves and neighbours to neighbours. A point with one more point goes to a point with one more point, one with a tail to one with a tail. So $f(0)$ is $0$, $3$ or $6$. The neighbour of $f(0)$ with a tail is $f(0) + 1$, so $f(1) = f(0) + 1$. As $f$ carries the circle to itself, $f(2)$ is the neighbour of $f(1)$ on the circle that is not $f(0)$, and so on. So $f(x) = x + f(0)$ on the circle, and the hanging points follow. All three are symmetries.

(c) At the first step already. The map $x \mapsto gxg^{-1}$ is made with the product and the inverse of the group, and so every group has these maps. In a drawing one only knows which points are joined. The drawing supplies no product and no inverse on its points with which one could form $gxg^{-1}$. So the first step cannot be used to conclude that anything commutes.
:::

::problem x.grp.homs.automorphisms.10
