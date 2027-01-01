---
id: dev.grp.renaming.values.three-values
title: How many values can a formula take when its unknowns change places?
status: draft
commission: the reading "how-small-can-index-subgroup" of the inquiry "alternating" in docs/proposals/levels
mathematics: dev.grp.renaming.values.three-values/mathematics.yaml
assumes: []
raised: 2026-12-29
mathematics-changed: yes
---

Take the formula $x_1x_2 + x_3x_4$ and let the four unknowns change places in all possible ways. There are $24$ orders. How many different formulas appear?

If $x_1$ and $x_2$ change places, one gets $x_2x_1 + x_3x_4$, which is the same. If the two products change places, nothing is new either. In the end only three are different:

$$x_1x_2 + x_3x_4, \qquad x_1x_3 + x_2x_4, \qquad x_1x_4 + x_2x_3 .$$

We say that the formula has three *values*. No number is put in here: a value is again a formula. By a formula we always mean a polynomial with rational coefficients.

Now take five unknowns. There are $120$ orders. The formula $x_1$ has five values, and $x_1 + x_2 + x_3 + x_4 + x_5$ has one.

:::write guess line
Can you find a formula in five unknowns with exactly three values, or with exactly four? Try some, and write down which numbers you get.
:::

## Counting without writing

It is tedious to write down $120$ formulas. It is also unnecessary. For a permutation $\sigma$ let $\sigma f$ be the formula that one gets from $f$ by writing $x_{\sigma(i)}$ in place of $x_i$, for all $i$ at once. If one does this first with $\tau$ and then with $\sigma$, the place of $x_i$ is taken by $x_{\sigma(\tau(i))}$. So

$$\sigma(\tau f) = (\sigma\tau) f .$$

The permutations [act on the formulas](/read/dev.grp.actions.coset-action.every-transitive-action). The values of $f$ are the orbit of $f$. So it is enough to know which permutations leave $f$ alone.

:::atom grp.renaming.values | The number of values
Let $f$ be a polynomial in $x_1, \dots, x_n$. The $\sigma$ in $S_n$ with $\sigma f = f$ form a subgroup $H$ of $S_n$. The number of values of $f$ is the index of $H$, that is, $n!$ divided by the number of elements of $H$.
:::

For $x_1x_2 + x_3x_4$ with four unknowns, $H$ has eight elements: in each product the two factors can change places, and so can the two products. This gives $24 : 8 = 3$.

:::pause
Read $x_1x_2 + x_3x_4$ as a formula in five unknowns, in which $x_5$ does not occur. How many values has it now?
+++
A permutation that leaves it alone must leave $x_5$ alone. So there are again eight of them, and $120 : 8 = 15$ values. One can also count directly: five ways to choose the unknown that is missing, and three ways to pair the others.
:::

The number of values always divides $n!$. For $120$ there are sixteen divisors, and $3$ and $4$ are among them. So divisibility does not forbid what we are looking for.

Some formulas can be drawn. Each unknown is a point. Between two points $i$ and $j$ there may be nothing, or a line for the product $x_ix_j$, or an arrow from $i$ to $j$ for $x_ix_j^2$. The drawing stands for the sum of these terms.

::live grp-renaming/formula

::drills count-values

## Three things to be shuffled

In the drawings on *five* points the numbers $3$ and $4$ never turn up. But nobody can try all formulas. Let us suppose that there is a formula $f$ in five unknowns with exactly four values $f_1, f_2, f_3, f_4$, and see what this would mean.

If a permutation $\sigma$ is applied to a value, the result is again a value. And different values stay different, for $\sigma^{-1}$ leads back. So $\sigma$ shuffles the four values. Write down only this shuffle. It is a [note about $\sigma$ that can be multiplied](/read/dev.grp.permutations.normal-subgroups-of-sn.two-notes), because $\sigma(\tau f_i) = (\sigma\tau)f_i$.

But there are $120$ permutations, and only $24$ ways to shuffle four things. So the note forgets something. And for five points a note that forgets something sees at most the sign. So every even permutation leaves all four values alone.

How many values can there be then? Every value is $\sigma f$ for some $\sigma$. For all even $\sigma$ it is $f$. All odd ones give one and the same formula too, since any two of them differ by an even one. So there are at most two values, and not four.

[The same words][^index-three] exclude three. And they do so for any number of unknowns from five on.

[^index-three]: That $S_5$ has no subgroup of index three was found [in another way](/read/dev.grp.actions.n-factorial.small-index), by counting. Here we also get the index four, and all $n \ge 5$ at once.

:::atom grp.permutations.small-index-in-sn | Nothing between two and $n$
Let $n \ge 5$. The only proper subgroup of $S_n$ with an index less than $n$ is $A_n$, and its index is $2$.

So a formula in $n \ge 5$ unknowns has one value, or two, or at least $n$.
:::

The proof has used $n \ge 5$ only through the list of the normal subgroups. With three things to be shuffled we can see what is different for four unknowns.

:::pause
For four unknowns there is a formula with three values. At which place does the proof fail?
+++
It is still true that the note forgets something, since $24 > 6$. But for four points a note can forget something and yet see more than the sign. What is forgotten here is $V = \lbrace e, (1\,2)(3\,4), (1\,3)(2\,4), (1\,4)(2\,3) \rbrace$.
:::

:::atom grp.permutations.false-small-index-in-s4 | The one exception
"For every $n \ge 3$ the only proper subgroup of $S_n$ with an index less than $n$ is $A_n$."

No. The eight permutations that leave $x_1x_2 + x_3x_4$ alone form a subgroup of $S_4$ of index three. But $n = 4$ is the only case in which the sentence is false.
:::

Two values do occur, for every $n \ge 2$. The product of all differences $x_i - x_j$ with $i < j$ is not changed by even permutations, and by odd ones it is multiplied by $-1$. For an exchange of $x_i$ and $x_j$ turns the factor $x_i - x_j$ round, and for each unknown between them, two more factors. The other factors only change places.

::drills excluded

## A formula for every group

We went from formulas to groups. Can one go back? Suppose that a subgroup $H$ of $S_n$ is given. Is there always a formula that is left alone by the elements of $H$, and by no others?

Try it with three unknowns and the three turns $H = \lbrace e, (1\,2\,3), (1\,3\,2) \rbrace$. The sum $x_1 + x_2 + x_3$ is left alone by $H$, but also by everything else. One should start with something in which one can see *who is who*. Then one adds up what $H$ makes of it.

It is not enough that only $e$ leaves the beginning alone. This is so for $x_1 + 2x_2 + 3x_3$, and yet the three turns make of it three formulas with the sum $6(x_1 + x_2 + x_3)$. The terms have been mixed, and nothing is to be seen any more.

The product $x_1x_2^2x_3^3$ is better. It is a single term, and its three exponents are different. So the six permutations make six different products of it, and in a sum one can still read off which of them are there. The turns make three products of it, and we [add them][^cosets]:

$$f = x_1x_2^2x_3^3 + x_2x_3^2x_1^3 + x_3x_1^2x_2^3 .$$

[^cosets]: ![cosets]
  The six products, in two rows. The first row is what the turns make of $x_1x_2^2x_3^3$. The second belongs to the other coset. An exchange carries one row to the other.

A turn only changes the order of these three terms. The exchange $(1\,2)$ makes of the first term $x_2x_1^2x_3^3$, which is not among them. Every other permutation outside $H$ also makes a product of the second row of it. So $f$ is left alone by $H$ and by nothing else. This works for every subgroup.

:::atom grp.renaming.values | Every subgroup belongs to a formula
For every subgroup $H$ of $S_n$ there is a polynomial $f$ in $x_1, \dots, x_n$ such that exactly the $\sigma$ in $H$ leave $f$ alone. One can take
$$f = \sum_{\tau \in H} \tau\bigl(x_1x_2^2x_3^3 \cdots x_n^n\bigr) .$$
:::

:::pause
Why does no $\sigma$ outside $H$ leave this sum alone?
+++
The $n!$ products $\tau(x_1x_2^2\cdots x_n^n)$ are all different. The products in $f$ belong to the $\tau$ in $H$, and those in $\sigma f$ to the $\sigma\tau$ with $\tau$ in $H$. If $\sigma f = f$, then $\sigma e = \sigma$ is among the $\tau$ in $H$.
:::

So the question about formulas and the question about indices of subgroups are the same question. Whoever knows one side knows the other.

::drills make-formula

## Sixteen divisors

Let us look at all numbers of values for five unknowns. They divide $120$, and there are sixteen divisors. [For thirteen of them there is a formula][^sixteen].

[^sixteen]: ![sixteen]
  The sixteen divisors of $120$. Eleven squares show a drawn formula with this number of values. The signs in the squares of $2$ and $6$ stand for other formulas. In the three empty squares there is none.

The number $2$ belongs to the product of the differences. For $6$ one multiplies [the ring of five and its star][^ring]. Why neither $2$ nor $6$ can be drawn is the second problem at the end. The remaining eleven can be drawn.

[^ring]: $x_1x_2 + x_2x_3 + x_3x_4 + x_4x_5 + x_5x_1$ is the ring, and $x_1x_3 + x_3x_5 + x_5x_2 + x_2x_4 + x_4x_1$ is the star. Each of them alone has twelve values.

We know why $3$ and $4$ are missing. But $8$ is larger than $5$, so the theorem says nothing about it. A formula with eight values would belong to a group $H$ with fifteen elements. Is there one?

Fifteen is odd. So $H$ contains no odd permutation, for if it did, exactly half of its elements would be odd. So $H$ lies in $A_5$, and there its index is $60 : 15 = 4$. This is again a small index, but now in $A_5$. Let us repeat the argument there. $A_5$ would shuffle the four cosets of $H$. As $60 > 24$, this action forgets something. But [the group $A_5$ is simple](/read/dev.grp.renaming.three-cycle.hundred-cards), so it forgets all, and nothing moves. But the cosets are moved one to another. So there is no such $H$.

:::atom grp.permutations.small-index-in-an | Small indices among even permutations
Let $n \ge 5$. Every subgroup of $A_n$ except $A_n$ itself has at least the index $n$.
:::

:::atom grp.permutations.false-sn-has-subgroups-of-every-order | A subgroup for every divisor?
"If $d$ divides $n!$, then $S_n$ has a subgroup with $d$ elements."

No. $S_5$ has no subgroup with $15$, $30$ or $40$ elements. For $n \le 4$ it is true, and for every $n \ge 5$ it is false.
:::

::drills divisors

## What three values are good for

Around 1770 Lagrange looked for the reason why equations of degree three and four can be solved by roots. He found it in formulas with few values. Let us see how three values help with degree four.

Let $x^4 + ax^3 + bx^2 + cx + d$ have the roots $\alpha_1, \alpha_2, \alpha_3, \alpha_4$. We know $a, b, c, d$ and look for the $\alpha_i$. Put them into the three formulas:

$$\beta_1 = \alpha_1\alpha_2 + \alpha_3\alpha_4, \quad \beta_2 = \alpha_1\alpha_3 + \alpha_2\alpha_4, \quad \beta_3 = \alpha_1\alpha_4 + \alpha_2\alpha_3 .$$

If the roots change places, the three $\beta$ only change places too. So in $(y - \beta_1)(y - \beta_2)(y - \beta_3)$ the coefficients are not changed at all. By the [theorem on symmetric polynomials](/atom/fld.equation.symmetric) such expressions can be calculated from $a, b, c, d$, also if some of the roots are equal. The result is [an equation of degree three](/atom/fld.inverse-galois.resolvent):

$$y^3 - b\,y^2 + (ac - 4d)\,y - (a^2d - 4bd + c^2) = 0 .$$

Test it with the roots $1, 2, 3, 4$. The equation of degree four is $x^4 - 10x^3 + 35x^2 - 50x + 24 = 0$. The three values are

$$1\cdot 2 + 3\cdot 4 = 14, \qquad 1\cdot 3 + 2\cdot 4 = 11, \qquad 1\cdot 4 + 2\cdot 3 = 10 .$$

And the formula gives $y^3 - 35y^2 + 404y - 1540 = (y - 14)(y - 11)(y - 10)$.

:::pause
Somebody gives you $\beta_1 = 14$ and the equation with $a = -10$, $c = -50$, $d = 24$, but not the roots. How do you find them?
+++
The products $p = \alpha_1\alpha_2$ and $q = \alpha_3\alpha_4$ have the sum $14$ and the product $d = 24$. So they are the roots of $z^2 - 14z + 24$, that is, $2$ and $12$. Say $p = 2$ and $q = 12$. Let $s = \alpha_1 + \alpha_2$ and $t = \alpha_3 + \alpha_4$. Then $s + t = 10$, and $c = -(pt + qs)$ gives $2t + 12s = 50$. So $s = 3$ and $t = 7$. The numbers with the sum $3$ and the product $2$ are $1$ and $2$, and those with the sum $7$ and the product $12$ are $3$ and $4$.

This works whenever $p \ne q$. If $p = q$, the equation $pt + qs = -c$ says nothing new, since it is $p$ times $s + t = -a$. Then use $s + t = -a$ and $st = b - \beta_1$. So $s$ and $t$ are the roots of $z^2 + az + b - \beta_1$, and it does not matter which of them belongs to $p$. For the roots $1, 6, 2, 3$ and $\beta_1 = 12$ this happens.
:::

So one equation of degree four is replaced by one of degree three and some of degree two. This is what a formula with *few* values does: it leads to an equation of *low* degree.

For an equation of degree five one would look for a formula in five unknowns with two, three or four values. [There are only those with two][^two-values], and they see nothing but the sign. All others, except those with a single value, have at least five values, and so lead to an equation of degree five or more.

One could first take the step that two values allow, with an equation of degree two. Think of the five roots as independent unknowns, since for the roots of a particular equation the two values can be the same number. If one of the two values is given, exactly the $60$ even permutations are left, those that keep it. But under these a formula has again one value or at least five, by the theorem on small indices among even permutations. So this way stops.

[^two-values]: Let $f$ have two values, and let the other one be $f'$. Then $\tfrac12(f - f')$ changes its sign under every exchange. It is the product of all differences, times something that no permutation changes. Part (d) of the last problem shows this.

It does not follow that there is no other way. One only knows that Lagrange's idea, just as it stands, does not carry over. That *no* formula with roots, made from the coefficients, solves the general equation of degree five is [another theorem](/atom/fld.parameter.abel-ruffini) and needs more preparation. Some particular equations of degree five can be solved by roots, for example $x^5 - 2 = 0$.

:::recall guess
Whatever formula you tried: the number of its values was $1$, $2$ or at least $5$.
:::

::drills lagrange

## What to take with you

- To count the forms of a thing under a finite group, count what leaves it alone, and divide. In general their number is the index of the group that leaves it alone.
- If something had only few forms, the whole group would have to shuffle these few. Ask whether there is room for the group. If not, something is forgotten, and a simple group forgets all or nothing.
- To make something that exactly a given group leaves alone, begin with a single product in which all exponents are different, and add its images.
- A divisor is only a candidate. That the order of a subgroup divides the order of the group does not say that each divisor occurs.
- That one way is closed is not a proof that there is none.

## Problems

:::write two-formulas proof | Two formulas
Let $n \ge 5$, and let $f$ and $g$ be formulas in $n$ unknowns, each with exactly two values. Show that $\sigma g = g$ if and only if $\sigma f = f$. Then find two formulas in four unknowns that have three values each, and a permutation that leaves one of them alone and not the other.
+++ hint
Which groups can leave a formula with two values alone?
+++ hint
For the second part look at the three values of a single formula.
+++
The permutations that leave $f$ alone form a subgroup of index $2$. As $2 < n$, this subgroup is $A_n$. The same holds for $g$. So both are left alone by exactly the even permutations.

For four unknowns take $f = x_1x_2 + x_3x_4$ and $g = x_1x_3 + x_2x_4$. Both have three values, and even the same three. The exchange $(1\,2)$ leaves $f$ alone, but makes $x_2x_3 + x_1x_4$ of $g$, and this is not $g$.
:::

:::write eleven proof | Eleven numbers can be drawn
A drawing consists of five points and of lines and arrows between them, at most one for each two points. Two of the numbers $1, 2, 5, 6, 10, 12, 15, 20, 24, 30, 40, 60, 120$ are not the number of values of a drawing. Show this for $2$. Then show it for $6$. You may use that a group of permutations of five points with $20$ elements consists, if the points are numbered suitably, of the maps $i \mapsto ai + b$ of the remainders modulo $5$, with $a \ne 0$.
+++ hint
Suppose that the group carries any pair of different points, in this order, to any other. What does the drawing look like?
+++
Let $H$ be the group that leaves the drawing alone. Suppose that for any two pairs $(i, j)$ and $(k, l)$ of different points some element of $H$ sends $i$ to $k$ and $j$ to $l$. If there is an arrow from $i$ to $j$, there is then also one from $j$ to $i$, which is not allowed. So there are no arrows. If there is a line somewhere, it is everywhere. So the drawing has no line or all lines. Then every permutation leaves it alone, and it has one value.

For two values $H = A_5$. There is a permutation that sends $i$ to $k$ and $j$ to $l$. If it is odd, multiply it from the left by the exchange of two points different from $k$ and $l$. So $A_5$ has the property, and two values do not occur.

For six values $H$ has $20$ elements, so it consists of the maps $i \mapsto ai + b$. If $i \ne j$ and $k \ne l$, then $a = (k - l)(i - j)^{-1}$ and $b = k - ai$ give a map that sends $i$ to $k$ and $j$ to $l$, and $a \ne 0$. So $H$ has the property too, and six values do not occur.
:::

::problem x.grp.renaming.five-unknowns
