---
id: dev.lin.tensors.rings.cube-and-tetrahedron
title: What changes over a ring?
status: draft
commission: the reading "what-changes-over-ring" of the inquiry "tensors" in docs/proposals/levels (issue 1297)
checks: dev.lin.tensors.rings.cube-and-tetrahedron/checks/
mathematics: dev.lin.tensors.rings.cube-and-tetrahedron/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Take two polygons with the same area. One can always cut the first with straight cuts into finitely many pieces and put the second together from them. This is an old theorem, and it is a good game with paper.

Is it the same in space? In 1900 [David Hilbert asked](https://en.wikisource.org/wiki/Mathematical_Problems) for two solids of the same volume for which it is impossible ([he wanted two tetrahedra][^hilbert]). In the same year [Max Dehn showed](https://gdz.sub.uni-goettingen.de/id/PPN252457811_1900) that there are such solids. We shall see it for a cube and [a regular tetrahedron][^tetrahedron]. Nobody will ever cut one with plane cuts into finitely many pieces that make the other.

[^hilbert]: With equal bases and equal heights. Euclid compared their volumes by a limit, and Hilbert wanted to know whether one can do without it.

[^tetrahedron]: ![tetrahedron]
  Four equal triangles. At each of the six edges two faces form the same angle $\alpha$. One measures it between two lines, one in each face, that are perpendicular to the edge.

How can one know that something is impossible, for all ways to cut at once? One has to find a quantity, other than the volume, that no cut changes.

:::write guess line | What does a cut do to an edge?
An edge of a solid has a length $l$, and the two faces that meet there form an angle $\theta$ inside the solid. Cut the solid with a plane into two pieces. What happens to $l$ and $\theta$ if the plane goes *across* the edge? What if it goes *along* the edge? Where do new edges arise, and with which angles?
:::

## Two groups, and no field

A length is a real number. An angle is a real number too, but we shall want a flat angle $\pi$ to count as $0$. So angles live in the quotient group $\mathbb{R} / \pi\mathbb{Z}$. This is an abelian group, and not a vector space over $\mathbb{R}$: "half of an angle" has no single meaning, since $0$ and $\pi$ are the same and their halves are not.

Can one form a tensor product of two abelian groups $A$ and $B$? The construction needs no change. Take formal sums of pairs $(a, b)$, now [with whole numbers as coefficients][^free], and set equal what must be equal:

$$\begin{aligned} (a + a') \otimes b &= a \otimes b + a' \otimes b , \\ a \otimes (b + b') &= a \otimes b + a \otimes b' . \end{aligned}$$

[^free]: The group of these formal sums has the pairs as a basis: each element is a combination of pairs with whole coefficients in exactly one way. Such a group is called *free abelian*.

The result is an abelian group $A \otimes B$, and its elements are sums of products $a \otimes b$. The universal property stays as well, with [the same proof](/read/dev.lin.tensors.universal.place-for-pairs): each map $f : A \times B \to G$ into an abelian group that is additive in each argument is $\sigma(a \otimes b)$ for exactly one homomorphism $\sigma : A \otimes B \to G$. And whole numbers may cross the sign without a rule of their own. For example, $2a \otimes b = a \otimes b + a \otimes b = a \otimes 2b$, and it is the same with $k$ summands. Also $0 \otimes b = 0$, so $(-a) \otimes b = -(a \otimes b) = a \otimes (-b)$.

So what changes? A vector space has a basis. An abelian group [need not have one](/read/dev.mod.free.basis.exactly-one-way).

:::atom lin.bilinear.false-nonzero | Is a tensor product of nonzero groups different from zero?
Let $M$ and $N$ be abelian groups with $M \ne 0$ and $N \ne 0$. Then $M \otimes_{\mathbb{Z}} N \ne 0$.
:::

(The sign $\otimes_{\mathbb{Z}}$ says that whole numbers may cross. It is our $\otimes$ for abelian groups.)

:::aloud
$\mathbb{R} / \pi\mathbb{Z}$ | R modulo pi Z
$M \otimes_{\mathbb{Z}} N$ | M tensor N over Z
:::

:::pause
Show that this is false: take the classes modulo $2$ and the classes modulo $3$. And what is $\mathbb{Q} \otimes \mathbb{Z}/n$ for $n \ge 1$?
+++
In $\mathbb{Z}/2 \otimes \mathbb{Z}/3$ we have $2(a \otimes b) = 2a \otimes b = 0$ and $3(a \otimes b) = a \otimes 3b = 0$. The difference is $a \otimes b = 0$. So all products are $0$, and they generate the group.

In $\mathbb{Q} \otimes \mathbb{Z}/n$ we have $x \otimes b = n\frac xn \otimes b = \frac xn \otimes nb = 0$. So this group is $0$ too. *Where one side can be divided by $n$ and the other is killed by $n$, nothing remains.*
:::

::drills groups

How much is left for other numbers?

::live lin-tensors/own-cyclic

## A quantity that no cut changes

Now we can say what Dehn did, in words that came later. For a solid $X$ with plane faces take the sum over all its edges

$$D(X) = \sum l \otimes \theta \quad \text{in} \quad \mathbb{R} \otimes (\mathbb{R}/\pi\mathbb{Z}) .$$

:::pause
A plane cuts $X$ into two pieces $X_1$ and $X_2$. Why is $D(X) = D(X_1) + D(X_2)$? Go through your answers to the first question.
+++
If the plane goes *across* an edge, the length is divided, $l = l_1 + l_2$, and both parts have the old angle. The rule for the first argument gives $l \otimes \theta = l_1 \otimes \theta + l_2 \otimes \theta$.

If the plane goes *along* an edge and into the solid, the angle is divided, $\theta = \theta_1 + \theta_2$, and both pieces have an edge of the old length. The rule for the second argument gives $l \otimes \theta = l \otimes \theta_1 + l \otimes \theta_2$. ([If $\theta > \pi$][^reentrant], one has to look more closely.)

New edges arise where the plane cuts through the inside of a face. Each piece gets an edge there, of the same length $l$, and the two angles add up to $\pi$. Together they give $l \otimes \pi = l \otimes 0 = 0$.

All other edges lie in one of the pieces and stay as they are.
:::

[^reentrant]: Then the solid is not convex. A part of the angle may be $\pi$, and there is no edge at that place. Or there are three parts. The sum is still right, because $l \otimes \pi = 0$.

*The rules of the tensor product are the rules of cutting.* Moving a piece changes no length and no angle.

What if the pieces do not arise by one cut after the other? Extend the planes of all faces of all pieces, and cut the whole solid along them, one after the other. This cuts each piece too. Whether one starts with the solid or with its pieces, one ends with the same small parts. So $D$ of the solid is the sum of the $D$ of its pieces in any case. *If one solid can be cut into finitely many pieces that make the other, then both have the same $D$.*

:::pause
Calculate $D$ for a cube with the edge $a$. All its angles are $\frac\pi2$.
+++
There are twelve edges, so $D = 12\,(a \otimes \frac\pi2)$. The number $12 = 6 \cdot 2$ may cross in parts: $D = 6a \otimes 2 \cdot \frac\pi2 = 6a \otimes \pi = 0$.
:::

For a tetrahedron with the edge $b$ one gets $D = 6\,(b \otimes \alpha)$, where [$\cos\alpha = \frac13$][^angle]. Is this $0$? By calculating with the rules one can show that something *is* $0$. To show that it is *not* $0$, one needs a map.

[^angle]: The foot of the height of the tetrahedron is the centre of the triangle below. It divides the height of that triangle in the ratio $1 : 2$. The height of a side face stands over the shorter part. All faces have the same height, so the cosine is $\frac13$.

:::pause
Suppose that $\alpha$ is not a rational multiple of $\pi$. Then $\pi$ and $\alpha$ are independent over $\mathbb{Q}$. Find a map $f(l, \theta)$ to $\mathbb{R}$ that is additive in each argument, does not notice when $\pi$ is added to $\theta$, and has $f(b, \alpha) \ne 0$.
+++
$\mathbb{R}$ is a vector space over $\mathbb{Q}$. There is a $\mathbb{Q}$-linear map $g : \mathbb{R} \to \mathbb{Q}$ with $g(\pi) = 0$ and $g(\alpha) = 1$, because [$\pi$ and $\alpha$ belong to a basis][^basis] and on a basis one may choose the values. Let $f(l, \theta) = l \cdot g(\theta)$. This is additive in each argument, and $g(\theta + \pi) = g(\theta)$. So there is a homomorphism $\sigma$ on $\mathbb{R} \otimes (\mathbb{R}/\pi\mathbb{Z})$ with $\sigma(b \otimes \alpha) = b$. And $\sigma(D) = 6b \ne 0$.
:::

[^basis]: A basis of $\mathbb{R}$ over $\mathbb{Q}$ exists by the axiom of choice, and nobody can write one down. One can avoid it, if one uses only the finitely many angles that occur in one attempt to cut.

::proofs no-way-to-cut

That $\alpha$ is not a rational multiple of $\pi$ is the last stone. You find it among the problems. Then the proof for the cube and the tetrahedron is complete.

::drills angles

The cube is not alone. Cut some upright columns.

::live lin-tensors/own-prism

## From the right of one to the left of the other

An abelian group is a module over the ring $\mathbb{Z}$. For [modules over any ring $R$](/read/dev.mod.first.action.what-a-ring-does) we want all elements of $R$ to cross the sign. Here is a trap, if the ring is not commutative.

:::pause
Let $R$ act on $M$ and on $N$ from the left, and suppose that $rm \otimes n = m \otimes rn$ for all $r \in R$. Move $rs$ across the sign in $rsm \otimes n$, once as a whole and once in two steps. What follows?
+++
As a whole: $rsm \otimes n = m \otimes rsn$. In two steps, first $r$ and then $s$: $r(sm) \otimes n = sm \otimes rn = m \otimes srn$. So $m \otimes (rs - sr)n = 0$ for all $r$ and $s$. If $rs \ne sr$, this destroys more than we want.
:::

The remedy is to let $R$ act on $M$ from the *right*. Then [$r$ stands between $m$ and $n$][^crossing], and it does not matter to which of them it belongs.

[^crossing]: ![crossing]
  The scalar goes from the right of $m$ to the left of $n$. The order of the letters does not change.

:::atom mod.tensor.balanced | Balanced maps
Let $R$ be a ring with $1$. Let $M$ be a right $R$-module and $N$ a left $R$-module. A map $\varphi : M \times N \to G$ into an abelian group is *$R$-balanced* if it is additive in each variable while the other is fixed, and

$$\varphi(mr, n) = \varphi(m, rn)$$

for all $m \in M$, $r \in R$, $n \in N$.
:::

:::atom mod.tensor.product | The tensor product over a ring
Let $F$ be the free abelian group with the pairs $(m, n) \in M \times N$ as a basis. Let $T$ be the subgroup of $F$ generated by all elements of the three forms

$$\begin{aligned} & (m + m', n) - (m, n) - (m', n), \\ & (m, n + n') - (m, n) - (m, n'), \\ & (mr, n) - (m, rn) . \end{aligned}$$

The *tensor product* of $M$ and $N$ over $R$ is the abelian group $M \otimes_R N = F / T$. The coset of the pair $(m, n)$ is written $m \otimes n$.
:::

As before, each balanced map comes from exactly one homomorphism on $M \otimes_R N$. For example, let $R$ be the ring of all real $n$ by $n$ matrices. It acts on the rows of length $n$ from the right and on the columns from the left. The product $xy$ of a row and a column is a number, and the map $(x, y) \mapsto xy$ is balanced, because $(xA)y = x(Ay)$. The associative law *is* the rule for crossing.

The construction gives only an abelian group. In general $R$ does not act on it any more, since $R$ was used up in the middle. But suppose that another ring $S$ acts on $N$ from the right, and that $(rn)s = r(ns)$. One calls $N$ then an *$(R, S)$-bimodule*, and the action of $S$ survives. We write $\operatorname{Hom}_S(N, P)$ for the group of all [additive maps $h : N \to P$ with $h(ns) = h(n)s$][^homs].

[^homs]: These are the linear maps between right $S$-modules. Addition is that of values.

:::atom mod.tensor.hom | Maps out of a tensor product of modules
Let $R$ and $S$ be rings with $1$. Let $M$ be a right $R$-module, $N$ an $(R, S)$-bimodule and $P$ a right $S$-module. Let $\operatorname{Hom}_S(N, P)$ have the right action $(hr)(n) = h(rn)$.

(a) $M \otimes_R N$ has a right $S$-module structure with $(m \otimes n)s = m \otimes (ns)$.

(b) With this structure, the map

$$\begin{aligned} & \Omega : \operatorname{Hom}_S(M \otimes_R N, P) \\ & \qquad \to \operatorname{Hom}_R\bigl(M, \operatorname{Hom}_S(N, P)\bigr) , \\ & \Omega(t)(m)(n) = t(m \otimes n), \end{aligned}$$

is an isomorphism of abelian groups.
:::

This is the rule of [two arguments, one after the other](/read/dev.lin.tensors.maps.in-and-out), with [the sides kept apart][^sides].

[^sides]: That $R$ acts here from the *right* is no accident: $((hr)r')(n) = (hr)(r'n) = h(rr'n)$, and this is $(h(rr'))(n)$.

:::atom mod.tensor.curry | Balanced maps, one argument at a time
In the same situation call a balanced map $\varphi : M \times N \to P$ *$S$-linear in $N$* if $\varphi(m, ns) = \varphi(m, n)s$. These maps form an abelian group, and it is isomorphic to $\operatorname{Hom}_R\bigl(M, \operatorname{Hom}_S(N, P)\bigr)$. The isomorphism $\Lambda$ is given by $\Lambda(\varphi)(m)(n) = \varphi(m, n)$.
:::

:::pause
This is $\Omega$ once more, because $S$-linear maps on $M \otimes_R N$ and balanced maps that are $S$-linear in $N$ correspond to each other. Which rule for $\varphi$ says that $\Lambda(\varphi)$ is linear over $R$, that is, $\Lambda(\varphi)(mr) = \Lambda(\varphi)(m)\,r$?
+++
Put in $n$. On the left stands $\varphi(mr, n)$, and on the right $\Lambda(\varphi)(m)(rn) = \varphi(m, rn)$. So it is the balancing rule. *A scalar that crosses the sign is a scalar that a linear map lets through.*
:::

::drills sides

:::write whole-proof proof | Maps out of a tensor product
Let $M$ be a right module and $N$ a left module over a ring $R$. Let $M \otimes_R N = F / T$ be constructed as above, and let $\varphi : M \times N \to G$ be a balanced map into an abelian group. Prove without looking back:

(a) There is exactly one homomorphism $\sigma : M \otimes_R N \to G$ with $\sigma(m \otimes n) = \varphi(m, n)$ for all $m, n$.

(b) If $R = \mathbb{Z}$, every map that is additive in each argument is balanced.

(c) $\mathbb{Z}/2 \otimes \mathbb{Z}/3 = 0$.
+++ hint
(a) First a homomorphism on $F$. What does it do to the three kinds of generators of $T$?
+++
(a) The pairs are a basis of $F$. So there is a homomorphism $h : F \to G$ that sends the basis element $(m, n)$ to $\varphi(m, n)$. It sends the generators of $T$ to $\varphi(m + m', n) - \varphi(m, n) - \varphi(m', n)$, to $\varphi(m, n + n') - \varphi(m, n) - \varphi(m, n')$ and to $\varphi(mr, n) - \varphi(m, rn)$. All are $0$, because $\varphi$ is balanced. So $h$ is $0$ on $T$, and $\sigma(z + T) = h(z)$ is well defined. There is only one $\sigma$, since the elements $m \otimes n$ generate $F / T$.

(b) Let $\varphi$ be additive in each argument. For $k \ge 1$ the element $mk$ is the sum of $k$ copies of $m$, so $\varphi(mk, n) = k\varphi(m, n) = \varphi(m, kn)$. For $k = 0$ both sides are $0$, and additive maps respect the sign.

(c) $a \otimes b = 3(a \otimes b) - 2(a \otimes b) = a \otimes 3b - 2a \otimes b = 0$, and these elements generate the group.
:::

:::recall guess
This was your guess about cutting an edge:
:::

And here is the answer once more. Across an edge the length is divided. Along an edge the angle is divided. On a face two new edges arise, and their angles add up to $\pi$.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The construction of the tensor product and its universal property work for modules over any ring, in particular for abelian groups.
- There may be no bases. A tensor product of two groups can be $0$, although neither of them is $0$.
- By the rules one shows that a tensor is $0$. To show that it is not $0$, one looks for a balanced map that notices it.
- If the ring is not commutative, a scalar crosses from the right of the first factor to the left of the second.
- Length $\otimes$ angle, added over all edges of all pieces, is not changed by cutting. It is $0$ for a cube, and not for a regular tetrahedron.
:::

## Problems

:::write angle proof | The angle of the tetrahedron
Let $\alpha$ be the angle with $0 < \alpha < \pi$ and $\cos\alpha = \frac13$.

(a) Show that $\cos((n + 1)\alpha) = \frac23\cos n\alpha - \cos((n - 1)\alpha)$. Calculate $\cos n\alpha$ for $n = 0, 1, 2, 3, 4$. What do you notice about the fractions?

(b) Show that $\alpha$ is not a rational multiple of $\pi$.

(c) A regular tetrahedron with the edge $2$ can be cut into four regular tetrahedra with the edge $1$, one at each corner, and a regular octahedron with the edge $1$. Why are the angles of the octahedron $\pi - \alpha$? Check that $D$ adds up.

(d) Can a regular octahedron be cut into pieces that make a cube?
+++ hint
(a) Add the formulas for $\cos(x + y)$ and $\cos(x - y)$. (b) Write $\cos n\alpha = \frac{a_n}{3^n}$. Can $3$ divide $a_n$? What is $\cos n\alpha$, if $n\alpha$ is a multiple of $\pi$?
+++
(a) $\cos(n\alpha + \alpha) + \cos(n\alpha - \alpha) = 2\cos n\alpha\cos\alpha$. This gives $1, \frac13, -\frac79, -\frac{23}{27}, \frac{17}{81}$. The denominators are $3^n$, and nothing cancels.

(b) Let $\cos n\alpha = \frac{a_n}{3^n}$. By (a) $a_{n+1} = 2a_n - 9a_{n-1}$, with $a_0 = a_1 = 1$. So all $a_n$ are whole numbers. For $n \ge 1$ the number $a_{n+1}$ has the same remainder modulo $3$ as $2a_n$. Since $3$ does not divide $a_1$, it divides no $a_n$ with $n \ge 1$. So $\cos n\alpha$ is not a whole number for $n \ge 1$. If $\alpha$ were $\frac kn\pi$ with whole numbers $k$ and $n \ge 1$, then $\cos n\alpha = \cos k\pi$ would be $1$ or $-1$.

(c) Each of the twelve edges of the octahedron lies inside a face of the large tetrahedron. There the octahedron and one small tetrahedron lie side by side, and their angles make up the flat angle $\pi$. The large tetrahedron has $D = 6\,(2 \otimes \alpha) = 12\,(1 \otimes \alpha)$. The four small ones have together $24\,(1 \otimes \alpha)$. The octahedron has $12\,(1 \otimes (\pi - \alpha)) = -12\,(1 \otimes \alpha)$. And $24 - 12 = 12$.

(d) No. For the edge $c$ its $D$ is $-12\,(c \otimes \alpha)$, and the map $\sigma$ sends it to $-12c \ne 0$. For the cube it is $0$.

*In 1965 Jean-Pierre Sydler [proved the converse](https://doi.org/10.1007/bf02564364): of two solids with the same volume and the same $D$, one can always be cut into pieces that make the other.*
:::

:::write rows proof | Rows and columns
Let $K$ be a field and $n \ge 1$. Let $R$ be the ring of all $n$ by $n$ matrices over $K$, let $M$ be the space of rows of length $n$, with $R$ acting from the right, and $N$ the space of columns, with $R$ acting from the left.

(a) Show that every element of $M \otimes_R N$ has the form $ce \otimes e'$ with $c \in K$, where $e = (1, 0, \dots, 0)$ and $e'$ is the same as a column.

(b) Show that $x \otimes y \mapsto xy$ gives an isomorphism of abelian groups $M \otimes_R N \to K$.

(c) Let $n \ge 2$. Over the field, $M \otimes_K N$ has the dimension $n^2$. Where have all the other dimensions gone?

(d) And in the other order, with $K$ in the middle: what is $N \otimes_K M$?
+++ hint
(a) Every row is $eA$ for some matrix $A$. What can you do with $A$? Then use a matrix with a single entry.
+++
(a) Let $x$ be a row. There is a matrix $A$ with the first row $x$, so $x = eA$ and $x \otimes y = eA \otimes y = e \otimes Ay$. So every product, and every sum of products, is $e \otimes z$ with a column $z$. Let $z$ have the first entry $c$, and let $E$ be the matrix with a single $1$ at the upper left. Then $e = eE$, so $e \otimes z = eE \otimes z = e \otimes Ez$, and $Ez$ is $ce'$. The multiple $c$ of the identity matrix can cross: $e \otimes ce' = ce \otimes e'$.

(b) $(x, y) \mapsto xy$ is balanced, since $(xA)y = x(Ay)$. So there is such a homomorphism. It sends $ce \otimes e'$ to $c$. So it is surjective, and by (a) it is also injective.

(c) Over the field only numbers cross. Over $R$ all matrices cross, and this sets many more tensors equal: $xA \otimes y = x \otimes Ay$. What remains is only the number $xy$. *A larger ring in the middle can make the product smaller, and never larger.*

(d) $y \otimes x$ corresponds to the matrix $yx$, a column times a row. The products of basis vectors go to the matrices with a single $1$, and these are a basis. So $N \otimes_K M$ is the space of all $n$ by $n$ matrices, that is, $R$ itself. Two products of the same two spaces: with the field in the middle one gets the ring, and with the ring in the middle the field.
:::

:::write cyclic proof | Two groups of the same size
Let $m, n \ge 1$, and let $d$ be the greatest common divisor of $m$ and $n$.

(a) Prove the pattern that you saw with numbers: $\mathbb{Z}/m \otimes \mathbb{Z}/n$ is cyclic with $d$ elements.

(b) Show that the group $\operatorname{Hom}(\mathbb{Z}/m, \mathbb{Z}/n)$ of all homomorphisms from $\mathbb{Z}/m$ to $\mathbb{Z}/n$ is cyclic with $d$ elements too.

(c) Describe all maps $f : \mathbb{Z}/m \times \mathbb{Z}/n \to \mathbb{Z}/k$ that are additive in each argument. How many are there?
+++ hint
(a) Write $d = um + vn$ with whole numbers $u$ and $v$. (b) A homomorphism is known, if one knows where the class of $1$ goes. Where may it go?
+++
(a) $a \otimes b = ab\,(1 \otimes 1)$, so $1 \otimes 1$ generates the group. Both $m$ and $n$ kill it, since they can cross to the side where they are $0$. So $d = um + vn$ kills it as well, and there are at most $d$ elements. The map $(a, b) \mapsto ab$ modulo $d$ is well defined, because $d$ divides $m$ and $n$. It is additive in each argument and sends $(1, 1)$ to $1$. So there is a homomorphism onto $\mathbb{Z}/d$, and there are at least $d$ elements.

(b) The class of $1$ may go to the class of $x$ exactly if $mx$ is $0$ in $\mathbb{Z}/n$, that is, if $n$ divides $mx$. The numbers $\frac md$ and $\frac nd$ have no common divisor except $1$ and $-1$. So this is the case exactly if $\frac nd$ divides $x$. These classes are the multiples of the class of $\frac nd$, and there are $d$ of them.

(c) They correspond to the homomorphisms from $\mathbb{Z}/m \otimes \mathbb{Z}/n$ to $\mathbb{Z}/k$. By (a) this is a cyclic group with $d$ elements, and by (b) there are as many homomorphisms as the greatest common divisor of $m$, $n$ and $k$ says. If $g$ is this divisor, they are $f(a, b) = \frac kg\,c\,ab$ with $c = 0, 1, \dots, g - 1$.

*The first construction makes $m$ equal to $0$ in $\mathbb{Z}/n$. The second collects what $m$ kills in $\mathbb{Z}/n$. In a finite cyclic group both have the same size.* With other groups this need not be so.
:::
