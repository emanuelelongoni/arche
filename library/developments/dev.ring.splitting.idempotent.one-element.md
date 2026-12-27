---
id: dev.ring.splitting.idempotent.one-element
title: What inside a ring shows that it is a product?
status: draft
commission: reading 7 in docs/vision/maps/iteration-1.md
checks: dev.ring.splitting.idempotent.one-element/checks/
mathematics: dev.ring.splitting.idempotent.one-element/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes:
  - {atom: ring.divisors.ring, capability: state}
  - {atom: ring.split.ideals, capability: apply}
  - {atom: ring.quotient.ring, capability: apply}
  - {atom: ring.crt.preimage, capability: state}
  - {atom: grp.homs.fibres-of-homomorphism, capability: apply}
  - {atom: grp.zoo.v4, capability: read}
---

Multiply every element of $\mathbb{Z}/6$ by $3$, and then every element by $4$.

$$\begin{array}{c|cccccc} r & 0 & 1 & 2 & 3 & 4 & 5 \\ \hline 3r & 0 & 3 & 0 & 3 & 0 & 3 \\ 4r & 0 & 4 & 2 & 0 & 4 & 2 \end{array}$$

In the row of $3r$ only $0$ and $3$ come out, three times each. In the row of $4r$ only $0$, $2$ and $4$ come out, twice each. So each row forgets something. But [the two together forget nothing][^six], because $3r + 4r = 7r = r$.

[^six]: ![six]
  The six elements $r$, sorted by $3r$ and by $4r$. In each place there is exactly one.

:::pause
The sets $\lbrace 0, 3 \rbrace$ and $\lbrace 0, 2, 4 \rbrace$ are closed under addition and multiplication. Which element plays the part of $1$ in each of them?
+++
In $\lbrace 0, 3 \rbrace$ it is $3$, since $3 \cdot 3 = 9 = 3$. In $\lbrace 0, 2, 4 \rbrace$ it is $4$, since $4 \cdot 4 = 16 = 4$ and $4 \cdot 2 = 8 = 2$. So the first is a small copy of $\mathbb{Z}/2$, and the second a small copy of $\mathbb{Z}/3$.
:::

The two parts of a product are the products of the parts: $(3r)(3s) = 9rs = 3rs$ and $(4r)(4s) = 16rs = 4rs$. So $\mathbb{Z}/6$ is put together from two smaller rings, and both can be seen inside it. What is special about $3$ and $4$? And if any ring is a product of two rings, is there something inside it that shows this?

:::write guess short | A guess
The ring $\mathbb{Z}/10$ can be taken apart in the same way. Which two elements do you expect to play the parts of $3$ and $4$?
:::

## What a product looks like from inside

A ring here has a $1$, but its multiplication need not commute. Ideals are two-sided. The product $A \times B$ of two rings consists of the pairs $(a, b)$, which are added and multiplied one coordinate at a time. Its $1$ is the pair $(1, 1)$.

Two pairs are there whatever $A$ and $B$ are, namely $e = (1, 0)$ and $f = (0, 1)$. They satisfy

$$e^2 = e, \qquad f^2 = f, \qquad ef = fe = 0, \qquad e + f = 1 .$$

The elements $3$ and $4$ of $\mathbb{Z}/6$ satisfy the same equations. An element with $e^2 = e$ is called [*idempotent*](/atom/ring.split.notation). In every ring $0$ and $1$ are idempotent. And if $e$ is, then so is $1 - e$, because

$$(1 - e)^2 = 1 - 2e + e^2 = 1 - e .$$

::drills idempotents

The pair $(1, 0)$ has another property:

$$(1, 0)(a, b) = (a, 0) = (a, b)(1, 0) .$$

It commutes with every element, even if $A$ and $B$ are not commutative. Such an element is called [*central*](/atom/ring.split.central).

The two factors are there as well. Let $R = A \times B$. The pairs $(a, 0)$ form an ideal $I$, and the pairs $(0, b)$ form an ideal $J$. Every element is the sum of one element of $I$ and one of $J$, in only one way. We write $R = I \oplus J$ for this. An element $x$ of both ideals would be $x + 0$ and also $0 + x$. So only $0$ lies in both. And if $R$ is finite, then $|R| = |I| \cdot |J|$.

:::aloud
$A \times B$ | A times B
$R = I \oplus J$ | R is the direct sum of I and J
$|R|$ | the number of elements of R
:::

So a product leaves two traces: a pair of ideals, and a single element. Is one of them enough to get everything back?

## From two ideals to one element

Suppose that we know only the ideals: $R$ is a ring, and $R = I \oplus J$.

:::pause
There should be an element $e$ that belongs to this splitting. We know nothing about the elements of $I$ and $J$. Which element of $R$ can we take apart to find it?
+++
Every ring has $0$ and $1$. Taking $0$ apart gives only $0 + 0$. So take $1$ apart.
:::

Write $1 = e + f$ with $e \in I$ and $f \in J$. The product of an element of $I$ and an element of $J$, in either order, lies in both ideals. So it is $0$. If $x$ is in $I$, then

$$x = x \cdot 1 = xe + xf = xe, \qquad x = 1 \cdot x = ex + fx = ex .$$

So $e$ plays the part of $1$ in $I$, and in particular $e^2 = e$. We write $Re$ for the set of all products $re$ with $r \in R$. It is contained in $I$, since $e$ is in $I$, and it contains every $x = xe$ of $I$. So $I = Re$.

Now let $r$ be any element of $R$. We have $r = re + rf$ and also $r = er + fr$. The part of $r$ in $I$ is $re$ by the first equation and $er$ by the second. There is only one such part, so $er = re$.

:::atom ring.split.outward | Take 1 apart
Let $R = I \oplus J$ with ideals $I$ and $J$, and let $1 = e + f$ with $e \in I$ and $f \in J$. Then $e$ and $f$ are central idempotents, and $ef = 0$. The ideals are $I = Re$ and $J = Rf$, and on them $e$ and $f$ play the part of $1$: they are the *identities* of $I$ and $J$.
:::

We have shown this for $e$ and $I$. If one exchanges the two ideals, the same proof gives it for $f$ and $J$.

We did not ask that $e$ commute with everything. It must, because both ideals absorb products from both sides.

Here is how to find $e$. In $\mathbb{Z}/15$ let $I$ consist of the multiples of $3$, and $J$ of the multiples of $5$. Take $1$ apart into a multiple of $3$ and a multiple of $5$: $1 = 6 + (-5)$. So $e = 6$, and $f = -5 = 10$. And indeed $6 \cdot 6 = 36 = 6$.

:::recall guess
In $\mathbb{Z}/10$ one can write $1 = 6 + (-5)$, with a multiple of $2$ and a multiple of $5$. So the two elements are $6$ and $-5 = 5$.
:::

::drills take-apart

## From one element to a product

Now suppose that we know only an element. Let $e$ be idempotent, and let $f = 1 - e$. We do not ask yet that $e$ be central.

Every $r$ is $re + rf$. If $re = 0$, then $r = rf$. And $(rf)e = r(e - e^2) = 0$. So the map $r \mapsto re$, which respects addition, has the kernel $Rf$. Therefore [it takes each of its values equally often](/atom/grp.homs.fibres-of-homomorphism). If $R$ is finite, this gives

$$|R| = |Re| \cdot |Rf| .$$

In $\mathbb{Z}/6$ with $e = 3$ this is $6 = 2 \cdot 3$, as in the table at the beginning.

:::atom ring.split.coordinates | Two parts of each element
Let $e$ be an idempotent of $R$, and let $f = 1 - e$. The map

$$R \to Re \times Rf, \qquad r \mapsto (re, rf)$$

is an isomorphism of additive groups. Its inverse is $(x, y) \mapsto x + y$.
:::

Why is this the inverse? We have $re + rf = r$. And if $x \in Re$ and $y \in Rf$, then $xe = x$, because $e^2 = e$, and $ye = 0$, because $fe = 0$, while $xf = 0$ and $yf = y$. So $x + y$ goes to $(x, y)$.

So far only addition is split. How do the parts multiply? If $e$ is central, then

$$(re)(se) = r(es)e = r(se)e = rse,$$

and this is the part of $rs$. Also $(re)s = (rs)e$, so $Re$ is an ideal and not only closed under products from the left. The same holds for $f$.

:::atom ring.split.product | A central idempotent splits the ring
Let $e$ be a central idempotent of $R$, and let $f = 1 - e$. Then $Re$ and $Rf$ are ideals. They are rings, in which $e$ and $f$ play the part of $1$, and $r \mapsto (re, rf)$ is an isomorphism of rings from $R$ to $Re \times Rf$.
:::

If you start with $e$ and form $R = Re \oplus Rf$, then the part of $1$ in $Re$ is $e$ again. If you start with $R = I \oplus J$ and take $1$ apart, you get back $I = Re$ and $J = Rf$. So each central idempotent belongs to exactly one splitting $R = I \oplus J$, and each splitting to exactly one central idempotent, if one says which ideal comes first. The idempotent $0$ belongs to $I = \lbrace 0 \rbrace$, and $1$ belongs to $J = \lbrace 0 \rbrace$. If $e$ is neither $0$ nor $1$, both ideals contain more than $0$, namely $e$ and $f$.

This answers the question. A ring is isomorphic to a product of two nonzero rings exactly when it has [a central idempotent other than $0$ and $1$][^iso].

[^iso]: We have just split the ring with such an element. Conversely, if $R$ is isomorphic to $A \times B$, take the element that goes to $(1, 0)$. If neither $A$ nor $B$ is the zero ring, it is neither $0$ nor $1$.

In a commutative ring one has only to solve $x^2 = x$. Often the solutions come from remainders. Let $S$ be a ring with ideals $K$ and $L$, and let $1 = a + b$ with $a \in K$ and $b \in L$. Modulo $K$ the element $b = 1 - a$ is $1$, and modulo $L$ it is $0$. So under [the isomorphism](/atom/ring.crt.preimage) of $S / (K \cap L)$ with $S/K \times S/L$ the class of $b$ goes to $(1, 0)$. In the same way the class of $a$ goes to $(0, 1)$. The pairs $(1, 0)$ and $(0, 1)$ are central idempotents with the sum $1$, and so are the two classes. For the ideals $(2)$ and $(3)$ of $\mathbb{Z}$ take $1 = 4 + (-3)$. An integer is divisible by $2$ and by $3$ exactly if it is divisible by $6$, so $K \cap L = (6)$. The classes of $4$ and $-3$ modulo $6$ are $4$ and $3$, the two numbers from the beginning.

::drills two-parts

::live ring-splitting/own-e

## How much choice is left?

Suppose that you have found one part $I$ of a ring. Does it determine the other?

For groups it does not. In the group $V_4 = \lbrace 1, a, b, ab \rbrace$ every element is its own inverse. It is the product of the subgroups $\lbrace 1, a \rbrace$ and $\lbrace 1, b \rbrace$, and just as well the product of $\lbrace 1, a \rbrace$ and $\lbrace 1, ab \rbrace$. We say that $\lbrace 1, b \rbrace$ and $\lbrace 1, ab \rbrace$ *complete* $\lbrace 1, a \rbrace$. [No other subgroup][^two] completes $\lbrace 1, a \rbrace$.

[^two]: Such a subgroup does not contain $a$. It contains $b$ or $ab$, because $b$ is $1 \cdot b$ or $a \cdot ab$. If it contained both, it would contain their product $a$.

:::pause
Let $R = I \oplus J$ with ideals. Can you find a condition that all elements of $J$ satisfy, and that mentions only $I$?
+++
Every element $j$ of $J$ satisfies $ji = 0$ for all $i \in I$, because $ji$ lies in both ideals.
:::

:::atom ring.split.complement-unique | Only one ideal completes another
Let $R = I \oplus J$ with ideals $I$ and $J$. Then

$$J = \lbrace r \in R : ri = 0 \text{ for all } i \in I \rbrace .$$

So no other ideal $J'$ satisfies $R = I \oplus J'$.
:::

The elements $j$ of $J$ satisfy the condition, because $ji$ lies in both ideals. No others do. Write $1 = e + f$ as before. If $ri = 0$ for all $i \in I$, then $re = 0$, and $r = re + rf = rf$ is in $J$.

::drills one-complement

So in the group $V_4$ the part $\lbrace 1, a \rbrace$ can be completed in two ways, but in a ring an ideal can be completed by at most one ideal. With addition instead of multiplication, $V_4$ is also the additive group of the ring $\mathbb{Z}/2 \times \mathbb{Z}/2$. Let $I$ be the ideal of the pairs $(x, 0)$. [Two subgroups complete it][^complements]. One is the ideal of the pairs $(0, y)$. The other is $\lbrace (0,0), (1,1) \rbrace$, and this is not an ideal, because it contains $(1, 1)$ and not $(1, 1)(1, 0) = (1, 0)$.

[^complements]: ![complements]
  The four pairs, twice, with the first coordinate to the right and the second upwards. The coloured row is $I$. The joined dark dots are the two subgroups that complete it. Only the one on the left is an ideal.

## An idempotent that does not commute

In the ring $M_2(\mathbb{Z})$ of $2$ by $2$ matrices with integer entries take

$$P = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}, \qquad Q = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix} .$$

Both are idempotent, and $P + Q = 1$. The matrix $XP$ keeps the first column of $X$ and has zeros in the second, and $XQ$ keeps the second column. So every matrix is the sum of two parts. Is the ring a product?

:::atom ring.split.two-sided.witness | A column that is not an ideal
Let $N = \begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$. The matrix $Q$ is in the set of the matrices whose first column is zero. But [$QN = N$ is not][^column]. So this set is not an ideal of $M_2(\mathbb{Z})$.
:::

[^column]: ![column]
  The first column is coloured. In $Q$ it is zero. Multiplication by $N$ from the right brings the $1$ into it.

So this splitting of the addition is not a splitting of the ring. The reason is that $P$ is not central: $PN = 0$, but $NP = N$.

In general, let $e$ be idempotent and $f = 1 - e$, and suppose that $r \mapsto (re, rf)$ respects products, and apply it to the product of $e$ and $r$. The second part of $er$ is $erf$, and the product of the second parts is $(ef)(rf) = 0$. So $erf = 0$, and $er = ere$. The product of $f$ and $r$ gives $fre = 0$ in the same way, and $re = ere$. So $er = re$. An idempotent that is not central never splits the multiplication.

::drills central

Could another idempotent split $M_2(\mathbb{Z})$? It would have to be central. Let $X$ have the rows $(a, b)$ and $(c, d)$. If $XP = PX$, then $b = c = 0$. If also $XN = NX$, then $a = d$. So $X = a \cdot 1$, and $X^2 = X$ says that $a^2 = a$. Hence $a$ is $0$ or $1$. The ring has [many idempotents][^many], but no central ones besides $0$ and $1$. It is not a product of two nonzero rings.

::live ring-splitting/not-central

[^many]: For every integer $c$ the matrix $\begin{pmatrix} 1 & 0 \\ c & 0 \end{pmatrix}$ is its own square.

## An idempotent that is missing

In the ring $\mathbb{Z}[x]/(x^2 - 1)$ we have $x^2 = 1$, and so

$$(1 + x)^2 = 1 + 2x + x^2 = 2(1 + x) .$$

This is almost an idempotent. If one could divide by $2$, then $\tfrac12 (1 + x)$ would be one. With integer coefficients one cannot. But perhaps there are others?

:::atom ring.crt.values-at-one-and-minus-one | The values at 1 and −1
By $g \mapsto (g(1), g(-1))$ the ring $\mathbb{Z}[x]/(x^2 - 1)$ is isomorphic to the ring of the pairs $(u, v)$ of integers with $u - v$ even. Its only idempotents are $0$ and $1$.

With rational coefficients every pair of values occurs, and $\mathbb{Q}[x]/(x^2 - 1)$ is isomorphic to $\mathbb{Q} \times \mathbb{Q}$.
:::

Why these pairs? The polynomial $x^2 - 1$ is $0$ at $1$ and at $-1$, so the two values depend only on the class of $g$. And values are added and multiplied as the polynomials are. Since $x^2 = 1$, every element is $a + bx$ with integers $a$ and $b$. Its values are $u = a + b$ and $v = a - b$, and their difference is $2b$. Conversely, if $u - v$ is even, then $b = (u - v)/2$ and $a = (u + v)/2$ are integers, and there is no other choice. With rational coefficients one can always divide by $2$.

Now one sees where the idempotents have gone. If $(u, v)$ is its own square, then $u$ and $v$ are $0$ or $1$. This leaves [four pairs][^corners], and the two that would split the ring have an odd difference.

[^corners]: ![corners]
  The full dots are the pairs with an even difference, which form the ring. Of the four idempotent pairs in the shaded square, $(1, 0)$ and $(0, 1)$ do not belong to the ring.

So a copy of this ring lies inside the product $\mathbb{Z} \times \mathbb{Z}$, and it is not isomorphic to a product of two nonzero rings itself.

::drills missing

## What did we use?

The splitting of addition needed only $e^2 = e$. That $e$ commutes was needed for multiplication.

And we took $1$ apart. What if there is no $1$? Take the group $V_4$, written with addition, and let every product be $0$. Then every subgroup absorbs products. So $\lbrace 0, a \rbrace$ is completed both by $\lbrace 0, b \rbrace$ and by $\lbrace 0, a + b \rbrace$, as in the group. And no element $e$ gives $\lbrace 0, a \rbrace$ as the set of the products $re$, because all these products are $0$. So without a $1$ there need not be an element that shows the splitting, and the other part need not be determined.

## What to take with you

- A ring is isomorphic to a product of two nonzero rings exactly when it has an element, other than $0$ and $1$, that is its own square and commutes with everything.
- If you know the two ideals, take $1$ apart to find it. If you know only the ring, solve $x^2 = x$ and look for solutions that are central.
- One ideal of a splitting determines the other.
- An idempotent that does not commute splits the addition of the ring, but not its multiplication.

:::write whole-proof proof | One proof from memory
Let $R$ be a ring with two-sided ideals $I$ and $J$, such that every element of $R$ is a sum $x + y$ with $x \in I$ and $y \in J$ in exactly one way. Let $1 = e + f$ with $e \in I$ and $f \in J$. Prove that $e^2 = e$, that $I = Re$, and that $e$ commutes with every element of $R$.
+++ hint
What is the product of an element of $I$ and an element of $J$? Then multiply $1 = e + f$ by an element, from the left and from the right.
+++
Let $z$ be in both ideals. Then $z = z + 0 = 0 + z$ are two ways to write $z$, so $z = 0$. A product of an element of $I$ and an element of $J$, in either order, lies in both ideals. So it is $0$.

Let $x$ be in $I$. Then $x = x(e + f) = xe + xf = xe$. For $x = e$ this says $e = e^2$. It also shows that $I$ is contained in $Re$. And $Re$ is contained in $I$, because $e$ is in the ideal $I$. So $I = Re$.

Let $r$ be in $R$. Then $r = re + rf$ and $r = er + fr$. In both sums the first part lies in $I$ and the second in $J$. There is only one such way to write $r$, so $re = er$.
:::

## Problems

::drills products

In the second problem, decide also which of the idempotents are central. It helps to multiply them by the matrices $P$ and $N$ from above.

::problem x.ring.ideals.product-ring

::problem x.ring.divisors.idempotent-matrices
