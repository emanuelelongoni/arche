---
id: dev.mod.free.basis.exactly-one-way
title: When does a module have a basis?
status: draft
commission: the reading "what-ring-has-a-basis" of the inquiry "ring-actions" in docs/proposals/levels/designs/ring-actions.yaml (issue 1293)
mathematics: dev.mod.free.basis.exactly-one-way/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

In a certain country there are only two kinds of coins, worth $2$ and $3$, and as many of each kind as one likes. Change is given, so one can pay every whole amount: $1$ is a $3$ minus a $2$. Neither kind can be spared, for with $2$ alone one never pays $1$, and with $3$ alone neither. But the amount does not tell how it was paid. A payment is one whole number for each kind of coin, namely how many are given, minus how many come back. [The amount $6$][^coins] is three coins of $2$, or two coins of $3$.

[^coins]: ![coins]
  The same amount, paid in two ways.

The next country has only the coins worth $2$. There each even amount, also a negative one, is paid in exactly one way. One cannot add another kind of coin without losing this. If the second kind is worth the integer $x$, then the payments $(x, 0)$ and $(0, 2)$ are different, and both are worth $2x$. This is so even if $x$ is $0$ or $2$. But the odd amounts cannot be paid at all.

Now suppose that amounts are arrows in the plane, and that one may take any real multiple of a coin. Then there could be neither of these two countries. If the coins pay everything and none of them can be spared, then everything is paid in only one way. And if every bill that can be paid is paid in only one way, and each new coin would destroy this, then everything can be paid. The proof of the first comes below, and that of the second in a question after it. What is it that whole numbers lack?

:::write guess line
Now let the amounts be pairs of integers, and let there be two coins, each worth a pair. Neither coin is to be worth $(1, 0)$ or $(0, 1)$. Find two such coins that pay every pair in exactly one way. Then guess: how can one tell from the four numbers whether two coins do this?
:::

## Exactly one way

Let $R$ be a ring and $M$ an [$R$-module][^module]. Choose some elements $b_i$ of $M$, one for each $i$ in a set $I$, which may be infinite. We call this a *family*. To make a *combination* of it, give each index $i$ a coefficient $c_i$ in $R$, such that only finitely many are not $0$, and add the multiples $c_ib_i$. What counts is the index: if $b_i$ and $b_j$ are equal elements at different places, they keep two separate coefficients, but terms at the same index are collected into one. If a sum shows only some of the members, such as $c_1b_1 + \cdots + c_nb_n$, their places are different, we have numbered them from $1$ to $n$, and all other coefficients are $0$.

[^module]: An abelian group $M$ on which a ring $R$ acts, with $r(x + y) = rx + ry$, $(r + s)x = rx + sx$, $(rs)x = r(sx)$ and $1x = x$. Our rings have a $1$ and need not be commutative, and the scalars always stand on the left. The elements of the ring are called *scalars*. A *linear map* between two modules over the same ring keeps sums and multiples: $T(x + y) = T(x) + T(y)$ and $T(rx) = rT(x)$. If the ring is $\mathbb{Z}$, a module is just an abelian group. [More about modules](/read/dev.mod.first.action.what-a-ring-does).

:::atom mod.free.basis | Bases
A family $(b_i)$ in $M$ *generates* $M$ if every element of $M$ is a combination of it. It is *independent* if a combination is $0$ only when all coefficients are $0$. It is a *basis* of $M$ if it is independent and generates $M$. A module that has a basis is called *free*.
:::

The two demands together say what we wanted from the coins. That the family generates means that each $x$ is a combination in *at least one* way. That it is independent means *at most one* way. For if $x$ is the combination with the coefficients $c_i$ and also with the coefficients $d_i$, subtract. The differences $c_i - d_i$ give the combination $0$, so they are all $0$. Conversely, the combination with all coefficients $0$ is one way to write $0$, and if there is no other, the family is independent.

One can calculate with the coefficients. If $x$ has the coefficients $c_i$ and $y$ has the coefficients $d_i$, then $rx + sy$ has the coefficients $rc_i + sd_i$, because $r(c_ib_i) = (rc_i)b_i$ and finite sums may be put in any order. And $b_j$ itself has the coefficient $1$ at $j$ and $0$ elsewhere.

:::atom mod.free.coordinates | A basis gives names
A family $(b_i)$ is a basis of $M$ if and only if each $x$ in $M$ is a combination of it with exactly one family of coefficients. These coefficients are the *coordinates* of $x$. When elements are added or multiplied by a scalar, so are their coordinates.
:::

The best known example is $R^n$, the columns with $n$ entries from $R$, with the basis $e_1, \dots, e_n$, where $e_j$ has a $1$ in place $j$ and $0$ elsewhere. For $c_1e_1 + \cdots + c_ne_n$ is the column with the entries $c_1, \dots, c_n$. The Gaussian integers $a + bi$, with integers $a$ and $b$, have the basis $1, i$ as a module over $\mathbb{Z}$, since $a$ and $b$ are the real and the imaginary part of the number. The polynomials with coefficients in $R$, where $X$ commutes with the coefficients, have the infinite basis $1, X, X^2, \dots$, one member for each exponent $n \ge 0$. For a polynomial *is* the family of its coefficients, one for each $n \ge 0$ and only finitely many of them not $0$. (As a function it might forget them: $X^2 - X$ has only the value $0$ on $\mathbb{Z}/2$.) And the module $\lbrace 0 \rbrace$ has a basis with no elements at all, because a sum with no terms is $0$.

A basis is a choice. The points of the plane with whole coordinates have the basis $(1, 0), (0, 1)$, but [other pairs do as well][^mesh].

[^mesh]: ![mesh]
  If two pairs of integers do not lie on one line with $(0, 0)$, their combinations are the corners of a mesh. The arrows are the two pairs. On the left they are $(1, 1)$ and $(0, 1)$, and every point with whole coordinates is a corner: $(x, y)$ has the coefficients $x$ and $y - x$. On the right they are $(1, 1)$ and $(-1, 1)$, and the hollow points are no corners: the coefficients of $(x, y)$ would be $\tfrac{y + x}2$ and $\tfrac{y - x}2$.

::drills which-bases

::live mod-free/mesh

## The step that divides

Why is there no country with the coins $2$ and $3$ among [vector spaces][^field]? Suppose that a family generates a vector space and that no member can be spared. If there were a combination

$$c_1b_1 + \cdots + c_nb_n = 0 \qquad\text{with } c_1 \ne 0 ,$$

we could divide by $c_1$ and write $b_1$ as a combination of the others. Then $b_1$ could be spared after all. So the family is independent.

::drills find-the-division

[^field]: Modules over a *field*, a commutative ring with $1 \ne 0$ in which every $c \ne 0$ has an inverse. The rational numbers, the real numbers and $\mathbb{Z}/p$ for a prime $p$ are fields.

And why can there be such a country with integers? For the coins the combination is $3 \cdot 2 - 2 \cdot 3 = 0$. No coefficient has an inverse in $\mathbb{Z}$, and neither coin is a multiple of the other. The proof stops at the word *divide*, and only there. So we have found a use for this proof: it tells us [where the integers differ](/atom/mod.first.false-generating).

## A basis leaves maps free

What does one do with a basis? One of its uses is to describe linear maps. Let $(b_i)$ be a basis of $M$, and let $N$ be any $R$-module. Choose any elements $w_i$ of $N$, one for each $i$. Is there a linear map $T$ from $M$ to $N$ with $T(b_i) = w_i$ for all $i$?

If there is, it must send $x = c_1b_1 + \cdots + c_nb_n$ to $c_1w_1 + \cdots + c_nw_n$. So there is at most one. This uses only that the $b_i$ generate $M$. Can we take this as a definition of $T$? We can if the coefficients depend only on $x$, and for a basis they do. The map is linear, because $rx + sy$ has the coordinates $rc_i + sd_i$, so its image is $rT(x) + sT(y)$. And $b_j$, with the coordinate $1$ at $j$ and $0$ elsewhere, goes to $w_j$. [All combinations are carried along][^anywhere].

[^anywhere]: ![anywhere]
  The dark point is $2b_1 + b_2$, and it goes to $2w_1 + w_2$. The $w_i$ need not be a basis. The mesh may even be crushed to a line.

:::atom mod.free.extension | Free to choose
Let $(b_i)$ be a basis of $M$, and let $w_i$ be any elements of a module $N$ over the same ring, one for each $i$. There is exactly one linear map $T : M \to N$ with $T(b_i) = w_i$ for every $i$.
:::

This is why such modules are called free. We have met the case of one element before: a linear map out of $R$ is the choice of [where $1$ goes](/read/dev.mod.first.cyclic.one-element).

Now let $M = R^n$ and $N = R^m$. A linear map is then the choice of $n$ columns with $m$ entries each, the images of $e_1, \dots, e_n$. Written side by side, they form a [matrix][^matrix] with $m$ rows and $n$ columns.

[^matrix]: If $R$ is commutative, the map is "matrix times column". If not, one must [watch the order of the factors](/atom/mod.free.matrix): the scalars of $T(v) = v_1T(e_1) + \cdots + v_nT(e_n)$ stand on the left of the columns.

The columns in $R^n$ are $n$ copies of $R$ side by side, and one can put other modules side by side in the same way. Give each index $i$ a module $M_i$ of its own, all over the same ring $R$, and calculate entry by entry. All families $(m_i)$ with $m_i$ in $M_i$ form the *product* of the $M_i$, and those in which all but finitely many entries are $0$ form the *direct sum*. For two modules, or finitely many, there is no difference. For infinitely many copies of $\mathbb{Z}$, the product contains the family $(1, 1, 1, \dots)$, and the direct sum does not.

:::atom mod.first.sum | Maps into a product, maps out of a direct sum
Let $M_i$ be $R$-modules, one for each $i$ in $I$, and let $N$ be an $R$-module.

- To give a linear map from $N$ to the product of the $M_i$ is the same as to give a linear map from $N$ to each $M_i$.
- To give a linear map from the direct sum of the $M_i$ to $N$ is the same as to give a linear map from each $M_i$ to $N$.
:::

For the first, one reads off the entries. Given linear maps $f_i : N \to M_i$, the only possible map sends $n$ to the family of all $f_i(n)$, and this map is linear, because one calculates entry by entry. For the second, one adds the images. Given linear maps $g_i : M_i \to N$, a family $(m_i)$ in the direct sum is the sum of the families that have the entry $m_i$ at $i$ and $0$ elsewhere. So it must go to the sum of all $g_i(m_i)$. This map is linear too. For two families, add over all indices at which one of them has an entry other than $0$, and use $g_i(rm_i + sn_i) = rg_i(m_i) + sg_i(n_i)$ at each. And a family with the only entry $m_j$ goes to $g_j(m_j)$. Infinitely many of the $g_i$ may be different from $0$. But each family has only finitely many entries that are not $0$, so the sum has only finitely many terms that are not $0$. That is what we need, for the laws of a module speak of finite sums only.

What has this to do with bases? A module with a basis is, up to isomorphism, a direct sum of copies of $R$, one for each member of the basis: send each element to the family of its coordinates. This is linear, and the way back sends a family $(c_i)$ to the combination with these coefficients. And a linear map from one copy of $R$ to $N$ is the choice of where its $1$ goes. So the second statement tells us once more that a basis can be sent anywhere.

::proofs two-proofs

:::note
*Compare sets.* [The product of two sets](/read/dev.cat.products.comparison.known-by-arrows) is made for maps into it, and the sum for maps out of it. The *sum* of two sets has a separate copy of each, even if they share elements. A set with $2$ and one with $3$ elements have a product with $6$ elements and a sum with $5$. For two modules, the pairs do both jobs at once.
:::

::drills free-to-choose

## When there are too many names

The integers with the generators $2$ and $3$ are not beyond help. There are only too many names for each number. So let us study the names.

A name is a pair $(a, b)$ of coefficients, and it belongs to the number $2a + 3b$. This is a linear map from $\mathbb{Z}^2$ to $\mathbb{Z}$, and it reaches every integer. Its [kernel][^kernel] consists of the names of $0$. If $2a + 3b = 0$, then $3$ divides $a$, say $a = 3k$, and then $b = -2k$. So [the names of $0$ are the multiples of $(3, -2)$][^names], and two names belong to the same number exactly when they differ by one of them.

[^kernel]: The set of elements that a linear map sends to $0$. The values of the map correspond to the [cosets of its kernel](/read/dev.mod.first.cyclic.one-element), and the quotient by the kernel is isomorphic to the image.

[^names]: ![names]
  At each point $(a, b)$, with $a$ to the right, $b$ upwards and $(0, 0)$ in the middle, stands $2a + 3b$. The dark points are the names of $0$. The names of $6$ lie on a parallel line.

This works for every module $M$ and every family $(x_i)$ that generates it. Write $R^{(I)}$ for the direct sum of copies of $R$, one for each $i$ in $I$. It is free. Let $e_i$ have the entry $1$ at $i$ and $0$ elsewhere. The combination of the $e_i$ with the coefficients $c_i$ is the family $(c_i)$ itself, so the $e_i$ are a basis. As a basis can be sent anywhere, there is a linear map from $R^{(I)}$ to $M$ that sends each $e_i$ to $x_i$. It sends $(c_i)$ to $\sum c_ix_i$, so it reaches all of $M$, and its kernel $K$ consists of the coefficients of all combinations that are $0$. These families are called the *relations* between the $x_i$.

:::atom mod.first.presented | Generators and relations
Let $(x_i)$ be a family that generates $M$, and let $K$ be the submodule of its relations in $R^{(I)}$.

(a) $M$ is isomorphic to $R^{(I)}/K$. Since one can take all elements of $M$ as generators, every module is a quotient of a free module, up to isomorphism.

(b) Let $y_i$ be elements of an $R$-module $N$. There is a linear map $f : M \to N$ with $f(x_i) = y_i$ for all $i$ if and only if the $y_i$ satisfy every relation between the $x_i$, which means that $\sum c_iy_i = 0$ for every $(c_i)$ in $K$. Then there is only one. It is enough to test relations that generate $K$.
:::

Part (b) is what remains of the freedom. If $f$ exists, it sends each combination of the $x_i$ to the same combination of the $y_i$, and so $0$ to $0$. Conversely, suppose that the $y_i$ satisfy the relations. Then two names of the same $x$ lead to the same element of $N$, because their difference is a relation. So $f(x)$ may be computed from any name. Then $f$ is linear, because the sum of a name of $x$ and a name of $x'$ is a name of $x + x'$, and the same holds for multiples. And the relations that the $y_i$ satisfy form a submodule of $R^{(I)}$. So it contains all of $K$ as soon as it contains elements that generate $K$.

For $2$ and $3$ there is one relation to test. Let $N$ be an abelian group. A linear map from $\mathbb{Z}$ to $N$ with $f(2) = u$ and $f(3) = v$ exists if and only if $3u = 2v$.

One can also begin with the relations. "The module with generators $x, y$ and the relation $2x = 3y$" means the quotient of $\mathbb{Z}^2$ by the multiples of $(2, -3)$, with $x$ and $y$ for the cosets of $(1, 0)$ and $(0, 1)$. What does this module look like?

:::pause
Find one element that generates this module. *Hint:* two numbers that satisfy the relation are $x = 3$ and $y = 2$.
+++
Let $t = x - y$. Then $3t = 3x - 3y = 3x - 2x = x$, and $2t = 2x - 2y = 3y - 2y = y$. So $t$ generates the module, and so does $-t$.

The relations between $x$ and $y$ are exactly the multiples of $(2, -3)$, since these pairs, and no others, became $0$. The numbers $3$ and $2$ satisfy them, for $2 \cdot 3 - 3 \cdot 2 = 0$. So by (b) there is a linear map to $\mathbb{Z}$ with $x \mapsto 3$ and $y \mapsto 2$. It sends $t$ to $1$, and so $nt$ to $n$. So the multiples of $t$ are all different, and the module is $\mathbb{Z}$ in disguise. It is free, though the generators that we were given are no basis.
:::

::drills relations

::live mod-free/relation

## Which rings give every module a basis?

The module with $2x = 3y$ had a basis after all, though not the one we were shown. Some modules have none.

Take $\mathbb{Z}/5$ as a module over $\mathbb{Z}$. Each of its elements is killed by $5$. But [an element $b$ of a basis is killed by no scalar except $0$][^killed], for $cb = 0$ is a combination that is $0$. So there is no basis with an element, and the empty one generates only $0$.

Over $\mathbb{Z}$ it would be enough that one element $x \ne 0$ is killed by some $m \ne 0$. For if $x = c_1b_1 + \cdots + c_nb_n$ with a basis, then $mx = 0$ says that all $mc_k$ are $0$. Then all $c_k$ are $0$, and so is $x$.

[^killed]: A scalar $c$ *kills* $x$ if $cx = 0$.

This last test uses that a product of integers other than $0$ is not $0$. Over $\mathbb{Z}/4$ it fails: there $2$ kills the element $2$ of the ring, and the ring has the basis $1$. But the first test works over every ring. If one scalar other than $0$ kills a whole module, and the module is not $\lbrace 0 \rbrace$, then it has no basis.

Such a module exists over every commutative ring $R$ in which some $a \ne 0$ has no inverse. Let $Ra$, also written $(a)$, be the ideal of all multiples of $a$, and look at the module $R/Ra$. It is not $\lbrace 0 \rbrace$, because $1$ is not a multiple of $a$. And $a$ kills all of it, for $a(r + Ra) = ar + Ra$, and $ar = ra$ lies in $Ra$. So it has no basis.

:::atom mod.first.all-free | Among commutative rings with $1 \ne 0$, only fields make every module free
Let $R$ be a commutative ring with $1 \ne 0$. Every $R$-module has a basis if and only if $R$ is a field.
:::

One direction we have just proved. The other is a famous theorem of linear algebra: [every vector space has a basis](/atom/lin.coords.between). If finitely many vectors generate the space, leave out one that can be spared, then another, until none can be spared. Those that are left still generate the space, and by the step that divides they are independent. If no finite family generates the space, one may still see a basis, such as the powers of $X$ for the polynomials. But the proof for *all* vector spaces, without a list of generators to go through, uses a tool from set theory, Zorn's lemma.

So to have no basis is not a defect of a few strange modules. For every commutative ring with $1 \ne 0$ that is not a field, some modules have none. A question about all modules has found a property of the ring. Even [inside a free module][^inside] there may be submodules without a basis.

[^inside]: Over $\mathbb{Z}/4$ the ring itself has the basis $1$. Its submodule $\lbrace 0, 2 \rbrace$ is killed by $2$, and [has no basis](/atom/mod.first.false-submodule). A subspace of a vector space always has one.

::drills has-it-a-basis

:::recall guess
You guessed how one can tell whether two coins pay every pair in exactly one way. The second problem below has the answer.
:::

:::write whole-proof proof | Fields and bases, with nothing in front of you
Write the proof about fields again, from memory. Let $R$ be a commutative ring with $1 \ne 0$, and suppose that every $R$-module generated by one element has a basis. Prove that every $a \ne 0$ in $R$ has an inverse.
+++ hint
Which module does $a$ kill?
+++ hint
If a module other than $\lbrace 0 \rbrace$ has a basis, then the basis has an element. Which scalars kill this element?
+++
Let $a \ne 0$, and let $M = R/Ra$, where $Ra$ is the ideal of all multiples of $a$. The coset of $1$ generates $M$, so $M$ has a basis.

The scalar $a$ kills $M$, since $a(r + Ra) = ar + Ra = ra + Ra = 0$. Here we use that $R$ is commutative. If the basis had an element $b$, then $ab = 0$ would be a combination of the basis that is $0$, with the coefficient $a \ne 0$. This contradicts independence. So the basis is empty, and $M = \lbrace 0 \rbrace$.

Hence $1$ lies in $Ra$. This means that $1 = ra = ar$ for some $r$ in $R$, and $r$ is the inverse.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- "Exactly one way" is two demands. Ask of each argument which of them it uses.
- To find out where a theorem ends, take a case in which it is false, and follow the proof until a step cannot be done. Here one step solves a relation for one of its elements. Over $\mathbb{Z}$ the coefficients that come out need not be integers.
- The members of a basis can be sent to any elements of a module over the same ring, by exactly one linear map. Generators can be sent wherever their relations still hold.
- If things have too many names, collect the names of $0$.
- To show that a module other than $\lbrace 0 \rbrace$ has no basis, look for a scalar other than $0$ that kills all of it. Over $\mathbb{Z}$ it is enough that such a scalar kills one element other than $0$. If you find none, the question is still open: nothing of this kind happens in $\mathbb{Q}$, and it has no basis over $\mathbb{Z}$.
:::

## Problems

::problem x.mod.first.free-ideal

:::write two-coins proof | Which two coins?
Let $u = (a, c)$ and $v = (b, d)$ be pairs of integers. Show that $u, v$ is a basis of $\mathbb{Z}^2$ as a module over $\mathbb{Z}$ if and only if $ad - bc$ is $1$ or $-1$. If $ad - bc \ne 0$, what does this say about the mesh of the parallelogram with the sides $u$ and $v$?
+++ hint
If $ad - bc = \pm1$, solve $pu + qv = (x, y)$ for $p$ and $q$.
+++ hint
Conversely, let $(1, 0) = pu + qv$ and $(0, 1) = ru + sv$. Multiply out $(ad - bc)(ps - qr)$.
+++
Put $D = ad - bc$. The equation $pu + qv = (x, y)$ means $pa + qb = x$ and $pc + qd = y$. It follows that

$$Dp = dx - by , \qquad Dq = ay - cx .$$

Let $D = \pm1$. Then these equations leave one possibility for $p$ and $q$, namely $p = D(dx - by)$ and $q = D(ay - cx)$, which are integers. Putting them in shows that they solve the problem, for $(dx - by)u + (ay - cx)v = D(x, y)$ and $D^2 = 1$. (For every $D \ne 0$ the same line shows that the fractions $\tfrac{dx - by}D$ and $\tfrac{ay - cx}D$ solve the equation. So then a pair can be paid with integers exactly when both fractions are integers.) So every pair is a combination in exactly one way.

Conversely let $u, v$ be a basis, with $(1, 0) = pu + qv$ and $(0, 1) = ru + sv$. This says

$$\begin{aligned} pa + qb &= 1 , & pc + qd &= 0 , \\ ra + sb &= 0 , & rc + sd &= 1 . \end{aligned}$$

Multiplying out, one finds

$$\begin{aligned} (ps - qr)(ad - bc) &= (pa + qb)(rc + sd) \\ &\quad - (pc + qd)(ra + sb) = 1 . \end{aligned}$$

So $D$ is an integer that divides $1$. This half used only that $u, v$ generate $\mathbb{Z}^2$.

The number $\lvert D \rvert$ is the area of the parallelogram. For let $u \ne (0, 0)$, with the length $\lVert u \rVert$. The arrow $(-c, a)$ stands at a right angle to $u$ and has the same length. So the height of $v = (b, d)$ over the side $u$ is $\lvert ad - bc \rvert / \lVert u \rVert$, and side times height is $\lvert D \rvert$. If $D \ne 0$, there is a mesh, and every point with whole coordinates is a corner of it if and only if its parallelograms have the area $1$. If $D = 0$, the area is $0$. Then all combinations lie on one line through $(0, 0)$, or are $(0, 0)$, and there is no mesh.
:::

:::write lists proof | Linear maps and lists
Let $P$ be the real vector space of all polynomials in $X$ with real coefficients. It has the basis $1, X, X^2, \dots$, so a linear map from $P$ to $\mathbb{R}$ is given by any list of real numbers, the images of $1, X, X^2, \dots$ In the same way a linear map from $P$ to $P$ is given by any list of polynomials.

(a) Which map belongs to the list $1, \tfrac12, \tfrac13, \tfrac14, \dots$? You have met it in calculus.

(b) Let $c$ be a real number. Find all linear maps $f : P \to \mathbb{R}$ with $f(Xp) = c f(p)$ for every polynomial $p$.

(c) Show that there is exactly one linear map $D : P \to P$ with $D(1) = 0$ and $D(Xp) = p + XD(p)$ for every polynomial $p$. Which one is it?
+++ hint
In (b) and (c), find the images of $1, X, X^2, \dots$ one after the other.
+++
(a) It sends $p$ to the integral of $p$ from $0$ to $1$. Polynomials are continuous, so they have an integral, and the integral is linear in $p$. It sends $X^n$ to $\int_0^1 x^n\,dx = \bigl[\tfrac{x^{n + 1}}{n + 1}\bigr]_0^1 = \tfrac1{n + 1}$ for every $n \ge 0$. As there is only one linear map with these values on the basis, this is it.

(b) Let $f(1) = s$. The condition gives $f(X^{n + 1}) = cf(X^n)$, so $f(X^n) = sc^n$, and $f(p) = s\,p(c)$ for every $p$. Conversely, for each $s$ the map $p \mapsto s\,p(c)$ is linear and has the property, since the value of $Xp$ at $c$ is $c\,p(c)$. So these are all: put $c$ into the polynomial, and multiply by a constant.

(c) The condition for $p = X^n$ gives $D(X^{n + 1}) = X^n + XD(X^n)$. From $D(1) = 0$ we get $D(X) = 1$, $D(X^2) = 2X$, and in general $D(X^n) = nX^{n - 1}$ for $n \ge 1$. So there is at most one such map.

Conversely, let $D$ be the linear map with $D(1) = 0$ and $D(X^n) = nX^{n - 1}$ for $n \ge 1$. The condition holds for $p = 1$, because $D(X) = 1 = 1 + X D(1)$. It holds for $p = X^n$ with $n \ge 1$, because $(n + 1)X^n = X^n + X \cdot nX^{n - 1}$. Both of its sides are linear in $p$, so it holds for every $p$. The map $D$ is the derivative, and we have found it without speaking of limits.
:::
