---
id: dev.ring.free.universal.what-goes-for-x
title: What can be put in place of X?
status: draft
commission: the reading "what-can-replace-x" of the inquiry "polynomial-choices" in docs/proposals/levels/designs/polynomial-choices.yaml (issue 1293)
mathematics: dev.ring.free.universal.what-goes-for-x/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Go round a clock with eleven hours. Begin at $1$, and multiply by $4$ each time: $1, 4, 5, 9, 3$, and then $1$ again. Look at three numbers that follow one another in this list. The third is always [the sum of the first two][^clock]: $1 + 4 = 5$, $4 + 5 = 9$, $5 + 9 = 14$, which is $3$ on this clock.

[^clock]: ![clock]
  Begin at $1$ on the clock with eleven hours, and multiply by $4$ again and again.

Now leave the clock and take the real numbers. The number $\alpha = \tfrac{1 + \sqrt5}2$, about $1.618$, has the powers $1$, $\alpha$, $\alpha^2$, $\alpha^3$, $\alpha^4$, and so on. Rounded, they are $1$, $1.618$, $2.618$, $4.236$, $6.854$. Here too, from the third on, [each of the exact powers is the sum of the two before it][^bars]. (Rounded numbers need not add up so exactly.) The powers of the numbers $2$ and $3$ do not do this, for $1 + 2$ is not $4$, and $1 + 3$ is not $9$.

:::pause
What do $4$ on this clock and $\alpha$ have in common? *Hint:* begin with the first three powers.
+++
We count from $s^0 = 1$. So the first three powers of $s$ are $1$, $s$ and $s^2$, and both satisfy $s^2 = s + 1$. On the clock $4^2 = 16 = 5 = 4 + 1$, and for $\alpha$ one checks it by squaring: $\alpha^2 = \tfrac{6 + 2\sqrt5}4 = \tfrac{3 + \sqrt5}2 = \alpha + 1$.
:::

[^ring]: An abelian group with a multiplication that does not depend on brackets, that respects sums on both sides, and that has a $1$, with $1x = x1 = x$ for every $x$. It need not be commutative. [More about rings](/read/dev.mod.first.action.what-a-ring-does).

[^bars]: ![bars]
  The powers $1, \alpha, \alpha^2, \alpha^3, \alpha^4$ as lengths. The first two bars are drawn with rounded lengths. From the third on, each is made of the two before it. The narrow gaps between the parts do not count.

One equation is enough. Multiply $s^2 = s + 1$ by $s^n$, and you have $s^{n + 2} = s^{n + 1} + s^n$ for every $n \ge 0$. This holds for every $s$ with $s^2 = s + 1$, in every [ring][^ring].

So one could calculate once and for all. In a ring, an integer $m$ stands for $m \cdot 1$. From $s^2 = s + 1$ we get $s^3 = s^2 + s = 2s + 1$, then $s^4 = 2s^2 + s = 3s + 2$. In general, if $s^k = as + b$, then $s^{k + 1} = as^2 + bs = (a + b)s + a$. So the next pairs $a, b$ are $5, 3$, then $8, 5$, then $13, 8$, then $21, 13$, then $34, 21$, and in the end

$$s^{10} = 55s + 34 .$$

On the clock this says $4^{10} = 0 \cdot 4 + 1 = 1$, since $55 = 5 \cdot 11$ and $34 = 3 \cdot 11 + 1$. For $\alpha$ it says that $\alpha^{10}$ is $55\alpha + 34$, about $122.99$. We calculated with a letter, and never asked what it stood for.

:::write guess line
Which things may be put in place of the letter in such a calculation? Name the strangest that you can think of, and say what it must be able to do.
:::

::drills powers

## A letter that stands for nothing

The calculation used sums, products, brackets and the number $1$. Let us do it with a letter $X$ of which we know nothing, not even that $X^2 = X + 1$. Then we may not replace $X^2$ by $X + 1$, but we can record what we did. It is the [division with remainder][^division] that one learns at school:

$$X^{10} = q \cdot (X^2 - X - 1) + 55X + 34 ,$$

[^division]: Subtract $X^8(X^2 - X - 1)$ from $X^{10}$. What is left is $X^9 + X^8$. Go on in this way until only $X$ and numbers are left. No division of numbers is needed, because $X^2$ has the coefficient $1$.

where $q = X^8 + X^7 + 2X^6 + 3X^5 + 5X^4 + 8X^3 + 13X^2 + 21X + 34$. If $s^2 - s - 1 = 0$, put $s$ in place of $X$, and the first term disappears. (That one may do so has still to be shown.)

But what *is* $X$? It is not a number that we do not know yet. On the clock with two hours each number is equal to its square, and still we want $X$ and $X^2$ to be different. We want an $X$ that commutes with all coefficients, but satisfies no further equation: a sum $a_0 + a_1X + \cdots + a_nX^n$ should be $0$ only if all $a_i$ are $0$. Is there such a thing?

We met a way to get rings with every law already in place: calculate with things one can do. The [additive maps](/read/dev.mod.first.action.what-a-ring-does) from one fixed abelian group $A$ to itself form a ring. Maps are added value by value, $fg$ means first $g$, then $f$, and $1$ is the map that does nothing. The laws hold, and nobody has to check them again. The same is true for some of these maps, as long as sums, negatives and composites of them are again among them, and $1$ too. So let us look for an $X$ among additive maps.

Take a row of boxes, numbered $0, 1, 2, \dots$ and without end. Each holds an element of a ring $R$, and all but finitely many hold $0$. If we write only the first few entries, the others are $0$. Such rows can be added, box by box. In a sum, too, all but finitely many boxes hold $0$. These rows are our group $A$. Let $\sigma$ be the *shift*, which [moves everything one box to the right][^shift] and puts $0$ into the first box. For $a$ in $R$ let $\lambda_a$ multiply every box by $a$ from the left. These maps are additive.

[^shift]: ![shift]
  A row, and the same row after $\sigma$ and after $\sigma^2$. Empty boxes hold $0$.

It makes no difference whether one multiplies first and then shifts, or the other way round. So $\sigma\lambda_a = \lambda_a\sigma$. By the laws of $R$ also $\lambda_a\lambda_b = \lambda_{ab}$ and $\lambda_a + \lambda_b = \lambda_{a + b}$. Therefore

$$(\lambda_a\sigma^i)(\lambda_b\sigma^j) = \lambda_{ab}\,\sigma^{i + j} .$$

For this rule it matters that $\lambda_a$ multiplies from the left. If all boxes were multiplied from the right, first by $b$ and then by $a$, the result would be multiplication by $ba$. With multiplication from the left, as here, $aX^i$ times $bX^j$ is $(ab)X^{i + j}$. Notice that this $X$ commutes with the coefficients, even if they do not commute with each other. No law of a ring demands that. It is something that we choose for $X$, and it will have a price.

:::pause
Let $T = \lambda_{a_0} + \lambda_{a_1}\sigma + \cdots + \lambda_{a_n}\sigma^n$. Somebody shows you what $T$ does, but not the $a_i$. How do you find them?
+++
Let $T$ act on the row $1, 0, 0, \dots$ The shift $\sigma^i$ moves the $1$ into box $i$, and $\lambda_{a_i}$ makes it $a_i$. So the result is the row $a_0, a_1, \dots, a_n, 0, 0, \dots$ So $T$ determines this row, zeros at the end included. It does not determine $n$, for one may always add terms with the coefficient $0$. In particular $T$ is $0$ only if all $a_i$ are $0$.
:::

:::atom ring.free.shift | Polynomials are the maps made from a shift
Let $R$ be a ring. The maps

$$\lambda_{a_0} + \lambda_{a_1}\sigma + \cdots + \lambda_{a_n}\sigma^n$$

with $n \ge 0$ and $a_i$ in $R$ form a ring under addition and composition. Each of them has exactly one row of coefficients $a_0, a_1, \dots$, continued by zeros. Writing $X$ for $\sigma$ and $a$ for $\lambda_a$, one has the *polynomial ring* $R[X]$. The product of $a_0 + a_1X + \cdots$ and $b_0 + b_1X + \cdots$ has at $X^k$ the coefficient $\sum_{i = 0}^k a_ib_{k - i}$. For $k = 0$ this is $a_0b_0$, and for $k = 1$ it is $a_0b_1 + a_1b_0$.
:::

These maps form a ring, because sums, negatives and products of them are of the same form, by the rules above and the distributive laws, and $1 = \lambda_1$ is one of them. The *degree* of a polynomial that is not $0$ is the largest $k$ for which the coefficient at $X^k$ is not $0$.

The usual way is to [begin with the rows of coefficients](/read/dev.ring.quotient.kill.polynomial-ring), there for a commutative ring, and to define the product by the formula at the end. Here $R$ need not be commutative, so the order of $a_i$ and $b_{k - i}$ matters. Then one has to show that the product does not depend on brackets. For this one compares, at each $X^k$, the sums of all $(a_ib_j)c_l$ and of all $a_i(b_jc_l)$ with $i + j + l = k$. Here it is true because composition of maps does not depend on brackets. The formula is [what happens to the row $b_0, b_1, \dots$][^product] when $a_0 + a_1\sigma + \cdots$ acts on it.

[^product]: ![product]
  $(2 + X)(3 + X)$ with integer coefficients: twice the row of $3 + X$, plus this row moved by one box. The sum is $6 + 5X + X^2$.

::drills shift

## Putting something in

Now let $S$ be another ring, and let the coefficients be sent there by a [ring homomorphism][^hom] $\varphi : R \to S$. We want to send $X$ to some $s$ in $S$, in such a way that sums and products are respected. There is no choice about the rest. The polynomial $a_0 + a_1X + \cdots + a_nX^n$ must go to

$$\varphi(a_0) + \varphi(a_1)s + \cdots + \varphi(a_n)s^n .$$

[^hom]: A map that respects sums and products and sends $1$ to $1$. From $\mathbb{Z}$ there is exactly one to every ring $S$. It must send $0$ to $0$, a number $n > 0$ to $1 + \cdots + 1$ with $n$ terms, and $-n$ to the negative of this. This map does respect sums, and it respects products by the distributive laws.

Can we take this as a definition for every $s$? Each polynomial has only one row of coefficients, and further terms with the coefficient $0$ add nothing, so the formula gives one value. Sums are respected. Look at a product:

$$\begin{aligned} aX^i \cdot bX^j &\ \text{ goes to }\ \varphi(ab)\,s^{i + j} , \\ \text{and the values give } &\ \varphi(a)\,s^i\,\varphi(b)\,s^j . \end{aligned}$$

These are equal if $s^i$ can pass $\varphi(b)$. In the polynomial ring $X$ commutes with the coefficients. So $s$ has to commute with their images. And if it does, so does every power of $s$, since $s^{i + 1}\varphi(b) = s^i\varphi(b)s = \varphi(b)s^{i + 1}$, step by step. Then everything is in order.

:::atom ring.free.universal | A map out of a polynomial ring
Let $\varphi : R \to S$ be a ring homomorphism and $s$ an element of $S$. There is a ring homomorphism $\Phi : R[X] \to S$ with $\Phi(a) = \varphi(a)$ for all $a$ in $R$ and $\Phi(X) = s$ if and only if $s$ commutes with every $\varphi(a)$. Then there is only one. If $\varphi$ is fixed, we write $p(s)$ for the image of $p$.
:::

If $S$ is commutative, there is no condition on $s$. And if $R = \mathbb{Z}$, there is none either, because $s$ commutes with $1$, and so with $1 + \cdots + 1$ and its negative.

:::note
*Free again.* [A basis can be sent anywhere](/read/dev.mod.free.basis.exactly-one-way) in a module over the same ring, and by exactly one linear map. The powers of $X$ are a basis of $R[X]$ as a left $R$-module. If $\varphi$ is given, $S$ is such a module too, with $a$ acting as multiplication by $\varphi(a)$ from the left. But for a ring homomorphism products and the $1$ are to be respected as well. Then, once a ring homomorphism $\varphi$ on the coefficients is given, only the image of $X$ can be chosen, among the elements that commute with all $\varphi(a)$. The image of $X^0 = 1$ is $1$, and the other powers have to follow.
:::

So one division has been done for all rings at once. Wherever $s^2 = s + 1$, we have $s^{10} = 55s + 34$. Every other power $s^n$ with $n \ge 1$ has a formula of the same kind, with its own two numbers. Let $F_0 = 0$, $F_1 = 1$ and $F_{n + 1} = F_n + F_{n - 1}$ for $n \ge 1$ be the numbers of Fibonacci. Then

$$s^n = F_ns + F_{n - 1} \qquad\text{for all } n \ge 1 .$$

For $n = 1$ this says $s = s$, and if it holds for $n$, multiply by $s$ and replace $s^2$ by $s + 1$.

::live ring-free/one-rule

What may $s$ be? A number, an hour, a matrix. It may also be something one can do. Let $V$ be the set of all sequences $a_0, a_1, a_2, \dots$ of integers in which each term from the third on is the sum of the two before it. Such sequences are added place by place, and sums and negatives of them follow the same rule. You may choose $a_0$ and $a_1$, and then all other terms are determined. Let $D$ drop the first term, so that $a_0, a_1, a_2, \dots$ becomes $a_1, a_2, a_3, \dots$ The new sequence follows the rule too, and if one drops the first term of a sum of two sequences, one gets the sum of the two shortened sequences. So $D$ is an additive map from $V$ to $V$. The rule of the sequences, $a_{k + 2} = a_{k + 1} + a_k$ in every place $k$, says $D^2 = D + 1$, where $1$ is the map that does nothing.

:::pause
Put $D$ into the formula, and look at the first term of both sides. What do you learn about the sequence $a_0, a_1, a_2, \dots$?
+++
If $D^n$ acts on the sequence, the first term becomes $a_n$. If $F_nD + F_{n - 1}$ acts on it, the first term becomes $F_na_1 + F_{n - 1}a_0$. So $a_n = F_na_1 + F_{n - 1}a_0$ for all $n \ge 1$. For the sequence that begins with $2, 1$, which is $2, 1, 3, 4, 7, 11, 18, \dots$, this says for example $a_6 = 8 \cdot 1 + 5 \cdot 2 = 18$.
:::

::live ring-free/two-terms

More generally, let $R$ act on an abelian group $A$, and let $J$ be an additive map from $A$ to $A$ that commutes with all scalars. In short, let $J$ be linear. An [action is a homomorphism](/read/dev.mod.first.action.what-a-ring-does) from $R$ to the ring of additive maps. So by the statement above we can let $X$ act as $J$, and the action of $R$ becomes an action of $R[X]$. Conversely, if $R[X]$ acts, then $X$ acts as an additive map that commutes with the scalars from $R$, because $Xa = aX$. *A module over $R[X]$ is a module over $R$ together with one $R$-linear map from it to itself.* The polynomial $\sum a_iX^i$ sends $v$ to $\sum a_iJ^i(v)$. This is why polynomials are the right tool for [a vector space with one linear map](/atom/mod.operator.structure), when $R$ is a field.

::drills putting-in

## When the letter is not free

It is tempting to put in anything. Let $R$ be the ring of $2 \times 2$ matrices over a field, let $c$ be one of these matrices, and let the coefficients stay as they are. In the polynomial ring

$$(X + c)^2 = X^2 + 2cX + c^2 ,$$

because $Xc = cX$. Now put in a matrix $s$ from the same ring. On the right we get $s^2 + 2cs + c^2$. But the square of $s + c$ is

$$(s + c)^2 = s^2 + sc + cs + c^2 .$$

This is the same only if $sc = cs$, and [that need not be so][^order]. If $sc \ne cs$, then $s$ [may not be put in place of $X$](/atom/ring.free.false-substitution) in each factor of a product. The sum of the $a_is^i$ still makes sense, but sending a polynomial to this sum does not respect products: $Xc$ and $cX$ are the same polynomial, but $sc$ and $cs$ differ.

[^order]: ![order]
  Two maps of the plane, given by the matrices with a single $1$, at the top right for $s$ and at the top left for $c$: $s(x, y) = (y, 0)$ and $c(x, y) = (x, 0)$. First $s$ and then $c$ takes $(0, 1)$ to $(1, 0)$. First $c$ and then $s$ takes it to $(0, 0)$.

:::recall guess
Compare with your guess. Two questions belong apart. A polynomial with integer coefficients can take any element of any ring in place of $X$. To use the rule $s^2 = s + 1$ and the formulas for $s^n$ that follow from it, the element has to satisfy it, and this is enough. If one wants a homomorphism on all of $R[X]$, with coefficients from another ring $R$ sent to $S$ by $\varphi$, the element must commute with all $\varphi(a)$.
:::

::drills not-free

::live ring-free/pass

## Nothing else to say about $X$

We made $X$ from rows of boxes. Somebody else may make it in another way. Will we be talking about the same thing?

Suppose that this person has a ring $P$, a homomorphism $\iota : R \to P$ and an element $x$ of $P$ that commutes with all $\iota(a)$. And suppose that $x$ can do what $X$ can do. For every ring $S$, every homomorphism $\varphi : R \to S$ and every $s$ in $S$ that commutes with all $\varphi(a)$, there is exactly one homomorphism from $P$ to $S$ that sends each $\iota(a)$ to $\varphi(a)$, and $x$ to $s$.

Then I can send my $X$ to $x$, and the other person can send $x$ to my $X$. [There and back][^back] is a homomorphism from $R[X]$ to itself that leaves $X$ and the coefficients in place. But there is *only one* such homomorphism, and the identity, the map that does nothing, is one. So there and back is the identity. For back and there, use the property of $P$ in the same way, with $S = P$, $\varphi = \iota$ and $s = x$. The two rings are the same up to names. More exactly, there is exactly one isomorphism from $R[X]$ to $P$ that sends each $a$ in $R$ to $\iota(a)$, and $X$ to $x$.

[^back]: ![back]
  $X$ goes to $x$ and back to $X$.

This argument never looks into the boxes. You may have seen it [for products](/read/dev.cat.products.comparison.known-by-arrows), where it is used for maps into something, and here it is used for maps out. The boxes were used once, to show that there is such a ring at all.

:::pause yes
The other person may even be you. In $R[X]$ take $x = X + 1$, and for $\iota$ the inclusion of the constants. Can $x$ do what $X$ can do?
+++
Yes. It commutes with the coefficients, because $X$ and $1$ do. If $X + 1$ is to go to $s$, then $X$ must go to $s - 1$. This commutes with the $\varphi(a)$ if $s$ does, so there is exactly one such homomorphism.

So there is an isomorphism from $R[X]$ to itself that leaves the constants in place and takes $X$ to $X + 1$. The way back takes $X$ to $X - 1$. The ring does not know whether its letter is $X$ or $X + 1$, just as [the points of a line do not know where $0$ is](/read/dev.grp.actions.torsor.points-without-origin).
:::

::drills other-letters

:::write whole-proof proof | Putting in, with nothing in front of you
You have seen this argument above. Write it down from memory. Let $\varphi : R \to S$ be a ring homomorphism, and let $s$ be any element of $S$. Suppose first that $s$ commutes with $\varphi(a)$ for all $a$ in $R$. Show that then there is exactly one ring homomorphism from $R[X]$ to $S$ that sends each $a$ in $R$ to $\varphi(a)$, and $X$ to $s$. Say where you use that $s$ commutes. Show also that there is none if $s$ does not commute with some $\varphi(a)$.
+++ hint
First suppose that there is one. What does it do to $a_0 + a_1X + \cdots + a_nX^n$?
+++ hint
For products it is enough to look at $aX^i \cdot bX^j$. Why?
+++
*At most one.* A homomorphism $\Phi$ with these values respects sums and products. So it sends $\sum a_iX^i$ to $\sum \varphi(a_i)s^i$.

*This works.* A polynomial has only one row of coefficients, so the formula defines a map $\Phi$. Terms with the coefficient $0$ change nothing, since $\varphi(0) = 0$. The map sends the constant $a$ to $\varphi(a)$, so $1$ to $1$, and $X = 1 \cdot X$ to $\varphi(1)s = s$. It respects sums, because $\varphi$ does and $(\varphi(a) + \varphi(b))s^i = \varphi(a)s^i + \varphi(b)s^i$.

For products let $p = \sum a_iX^i$ and $q = \sum b_jX^j$. Then $pq$ is the sum of all $a_iX^i \cdot b_jX^j$. As $\Phi$ respects sums, it is enough to look at one of these terms. Here

$$\begin{aligned} \Phi(aX^i)\Phi(bX^j) &= \varphi(a)s^i\varphi(b)s^j \\ &= \varphi(a)\varphi(b)s^is^j \\ &= \varphi(ab)s^{i + j} = \Phi(aX^i \cdot bX^j) . \end{aligned}$$

In the second line $s^i$ has passed $\varphi(b)$. This is where we use that $s$ commutes with $\varphi(b)$. Then $s^i$ does too, by passing $\varphi(b)$ with one factor $s$ after the other.

*The condition is needed.* In $R[X]$ we have $Xa = aX$. If for some $s$ there is a homomorphism $\Phi$ with these values, then $s\varphi(a) = \Phi(Xa) = \Phi(aX) = \varphi(a)s$ for every $a$ in $R$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If the same calculation is done in many places, do it once with a letter. Then ask what the letter must be able to do.
- To make a ring, look among the additive maps from one abelian group to itself. There the laws of a ring hold already. Check only that sums, negatives and composites of your maps are again among them, and the identity.
- A homomorphism out of $R[X]$ is the choice of a homomorphism on $R$ and of one element that commutes with its values.
- Let two rings, each with a homomorphism from $R$ and a letter that commutes with its values, have the same property: for every ring $S$, every $\varphi$ from $R$ to $S$ and every $s$ in $S$ that commutes with the values of $\varphi$ there is exactly one homomorphism with these values. Then go there and back. By the uniqueness each way undoes the other.
:::

## Problems

:::write clocks proof | Fibonacci on a clock
Let $F_0 = 0$, $F_1 = 1$ and $F_{n + 1} = F_n + F_{n - 1}$ for $n \ge 1$.

(a) On the clock with eleven hours, the numbers $4$ and $8$ both satisfy $s^2 = s + 1$. Use this to show that $8^n - 4^n = 4F_n$ on this clock for every $n \ge 0$. Deduce that $F_{n + 10}$ and $F_n$ leave the same remainder on division by $11$.

(b) Find two solutions of $s^2 = s + 1$ on the clock with $19$ hours. Show that $F_{n + 18}$ and $F_n$ leave the same remainder on division by $19$ for every $n \ge 0$.

(c) On the clock with $7$ hours $s^2 = s + 1$ has no solution. Is there all the same some $k \ge 1$ such that $F_{n + k}$ and $F_n$ leave the same remainder on division by $7$ for every $n$? Give a reason that does not need any solution.
+++ hint
In (a), write down $s^n = F_ns + F_{n - 1}$ for both, with $n \ge 1$, and subtract.
+++ hint
In (b), try $5$. If $s$ is a solution, so is $1 - s$.
+++ hint
In (c), how many pairs of neighbours are there?
+++
(a) For $n \ge 1$ subtract $4^n = 4F_n + F_{n - 1}$ from $8^n = 8F_n + F_{n - 1}$. For $n = 0$ we have $8^0 - 4^0 = 0 = 4F_0$. We found $4^5 = 1$ at the beginning. And $8^2 = 9$, $8^4 = 81 = 4$, $8^5 = 32 = -1$, so $8^{10} = 1$. So $4F_{n + 10} = 8^{n + 10} - 4^{n + 10} = 8^n - 4^n = 4F_n$. Multiply by $3$, for $3 \cdot 4 = 1$ on this clock.

(b) $5^2 = 25 = 6 = 5 + 1$. If $s^2 = s + 1$, then $(1 - s)^2 = 1 - 2s + s^2 = 2 - s = (1 - s) + 1$. So $1 - 5 = 15$ is a second solution. Indeed $15^2 = 225 = 16$, since $225 = 11 \cdot 19 + 16$. Now $5^2 = 6$, $5^4 = 36 = -2$, $5^8 = 4$ and $5^9 = 20 = 1$. As $15 = -4$ and $5 \cdot (-4) = -20 = -1$, we get $15^9 \cdot 5^9 = -1$, so $15^9 = -1$ and $15^{18} = 1$. As in (a), $10F_n = 15^n - 5^n$ for every $n \ge 0$, with $0$ on both sides for $n = 0$, and this does not change if $n$ grows by $18$. Multiply by $2$: $20F_n = F_n$. So the remainders repeat after $18$ steps. (No smaller number of steps will do. If the remainders repeat after $k$ steps, then $5^k = F_k \cdot 5 + F_{k - 1} = F_0 \cdot 5 + 1 = 1$, for $F_{k - 1} = F_{k + 1} - F_k = 1$, and in the same way $15^k = 1$. The powers of $5$ are $1$ exactly at the multiples of $9$. For let $d \ge 1$ be the smallest exponent with $5^d = 1$. If $5^k = 1$, divide $k$ by $d$. The remainder $r$ satisfies $5^r = 1$ and $r < d$, so $r = 0$. So $d$ divides $9$, and it is not $1$ or $3$, since $5^3 = 125 = 11$. And $15^9 = -1$, so $k$ is an even multiple of $9$.)

(c) There is. Let $P_n$ be the pair of the remainders of $F_n$ and $F_{n + 1}$ on division by $7$. There are only $49$ possible pairs. So among $P_0, \dots, P_{49}$ two are equal, say $P_m = P_{m + k}$ with $k \ge 1$. Two neighbours determine the next term, and for $n \ge 1$ also the one before them, as $F_{n - 1} = F_{n + 1} - F_n$. So if $m \ge 1$, then $P_{m - 1} = P_{m - 1 + k}$ too, and so on down to $P_0 = P_k$. From $0$ on everything repeats after $k$ steps. (That there is no solution is not used. One sees it like this: if $s^2 = s + 1$, then $(2s - 1)^2 = 4s^2 - 4s + 1 = 5$, but the squares on this clock are $0, 1, 2, 4$.)
:::

:::write undone proof | A substitution of degree two that can be undone
The coefficients are now remainders on division by $4$, so $R = \mathbb{Z}/4$. Let $\Phi : R[X] \to R[X]$ be the ring homomorphism that sends every constant to itself and $X$ to $X + 2X^2$. Show that $\Phi$ is bijective.
+++ hint
What does $\Phi$ do to $X + 2X^2$?
+++
Do it twice. $\Phi(\Phi(X)) = \Phi(X) + 2\Phi(X)^2 = X + 2X^2 + 2(X + 2X^2)^2$. In the last term $2(X^2 + 4X^3 + 4X^4) = 2X^2$, since $8 = 0$. So the sum is $X + 4X^2 = X$. The homomorphism $\Phi\Phi$ leaves the constants and $X$ in place, and there is only one such homomorphism. So $\Phi\Phi$ is the identity, and $\Phi$ is its own inverse.
:::

The next problem asks which substitutions can be undone if the coefficients form a [field][^field]. There the product of the highest coefficients of two polynomials that are not $0$ is not $0$. So the degrees of such polynomials add when they are multiplied. The bijective substitutions form a [group][^group], and the problem compares it with another one.

[^field]: A commutative ring with $1 \ne 0$ in which every $a \ne 0$ has an inverse. If $a \ne 0$ and $ab = 0$, then $b = a^{-1}ab = 0$.

[^group]: Bijective maps from one fixed set to itself form a group under composition, if the identity is among them, and with any two maps also their composite, and with each map its inverse. Two groups are *isomorphic* if there is a bijection between them that respects the operation, here composition.

::problem x.ring.free.substitutions
