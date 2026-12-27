---
id: dev.cat.pairing.cantor.one-number-two-answers
title: What can a pair encode?
status: draft
commission: the reading "what-can-pair-encode" of the inquiry "uniqueness" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.pairing.cantor.one-number-two-answers/checks/
mathematics: dev.cat.pairing.cantor.one-number-two-answers/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Think of two numbers from $0, 1, 2, \dots$ and do not tell me which. Add them and square the sum. Add three times the first number and once the second. Take half of it, and tell me only the result.

You say $17$. Then you thought of $2$ and $3$, in this order.

That cannot be luck. Your two numbers were hidden in a single one, and nothing was lost on the way. How much can one hide like this? Two numbers, ten numbers, a whole book?

:::write twelve line
Somebody else says $12$. Which two numbers was it? Try some, and write down what you find.
:::

## Along the diagonals

Write the result into a grid, for the first number $m$ and the second number $n$. [Look at the grid][^grid] before you read on.

[^grid]: ![grid]
  To the right the first number $m$, upwards the second number $n$. The number in the grid is the result. Each line is a diagonal, counted from the top left to the bottom right.

The results count the pairs, one diagonal after the other. On a diagonal the sum $d = m + n$ stays the same.

:::atom cat.pairing.cantor | Every number stands for one pair
For $m, n$ from $0, 1, 2, \dots$ let

$$c(m, n) = \frac{(m + n)^2 + 3m + n}{2} .$$

Then every number $0, 1, 2, \dots$ is $c(m, n)$ for exactly one pair $(m, n)$.
:::

Why is no number left out, and none used twice? With $d = m + n$ the formula becomes

$$c(m, n) = \frac{d(d + 1)}{2} + m .$$

On the diagonal $d$ the number $m$ runs through $0, 1, \dots, d$. So the results are $d + 1$ numbers in a row, and the first is $\frac{d(d+1)}{2}$. The next diagonal should begin directly after the last of them. It begins with $\frac{(d+1)(d+2)}{2}$, and this is indeed $\frac{d(d+1)}{2} + d + 1$. So block follows upon block without a gap, and the first one begins at $0$.

This also tells how to find the two numbers. The diagonals begin at $0, 1, 3, 6, 10, 15, 21, \dots$ The number $17$ lies between $15$ and $21$, so $d = 5$. It is $2$ more than $15$, so $m = 2$, and $n = 5 - 2 = 3$. And whoever said $12 = 10 + 2$ thought of $2$ and $2$.

::drills diagonals

:::pause
Can one hide three numbers in one?
+++
Yes. First hide $a$ and $b$ in $c(a, b)$. Then hide this and the third number in $c(c(a, b), e)$. One could also begin with the last two and take $c(a, c(b, e))$. This gives other numbers in general, but [it serves as well](/read/dev.cat.families.regroup.brackets).
:::

::live cat-pairing/one-word

:::pause
For a *finite* set $X$, can the elements of $X$ stand for all pairs of elements of $X$?
+++
If $X$ has $n$ elements, there are $n^2$ pairs, and different pairs need different elements. So it works exactly if $n^2 = n$, and that means that $X$ has one element or none. That the numbers $0, 1, 2, \dots$ can do it is a gift of the infinite.
:::

## What makes it a code

The formula with the diagonals is nice, but we could have done without it. What did we use? From two things one makes one, and from the one the two can be read off.

:::atom cat.pairing.scheme | Pairing and unpairing
Let $X$ and $Y$ be sets. A *pairing scheme* consists of a set $O$ of *codes*, a function $\mathrm{pr}$ that makes a code $\mathrm{pr}(x, y)$ from $x$ in $X$ and $y$ in $Y$, and two maps $\pi_1 : O \to X$ and $\pi_2 : O \to Y$, such that always

- $\pi_1(\mathrm{pr}(x, y)) = x$ and $\pi_2(\mathrm{pr}(x, y)) = y$,
- $\mathrm{pr}(\pi_1(o), \pi_2(o)) = o$.

The maps $\pi_1$ and $\pi_2$ are called the *projections*.
:::

The first rule says that nothing is lost. The second says that [every element of $O$ is the code of something][^elsewhere].

[^elsewhere]: What if $X$, $Y$ and $O$ are one set, as for the numbers? Then these rules are laws of an algebra. If it is generated freely by one element, it is also generated freely by two. [Can one see how many generators a free algebra has?](/read/dev.alg.laws.rank.one-equals-two)

There are many schemes. For numbers one can also take [$2^m 3^n$](/atom/cat.pairing.number-codes). From $72 = 2^3 \cdot 3^2$ one reads off $3$ and $2$. Here not every number is a code, for instance $5$ is not. So one takes for $O$ only the numbers of this form.

Another scheme you know from arithmetic. Let $O$ be the remainders modulo $6$, let $\pi_1$ take the remainder modulo $2$, and $\pi_2$ the remainder modulo $3$. [Each pair of remainders occurs exactly once](/read/dev.ring.crt.pair.which-remainders-occur).

:::pause
Compare with the definition of a [product][^product]. Is a pairing scheme a product of $X$ and $Y$ among sets?
+++
Yes. Let $a : S \to X$ and $b : S \to Y$ be given. If $u : S \to O$ has $\pi_1 \circ u = a$ and $\pi_2 \circ u = b$, then by the second rule $u(s) = \mathrm{pr}(a(s), b(s))$. So there is at most one such $u$, and by the first rule this one is right.

Conversely let $O$ with $\pi_1$ and $\pi_2$ be a product. Take for $S$ a set with one element. Then for each $x$ and $y$ there is exactly one $o$ in $O$ with $\pi_1(o) = x$ and $\pi_2(o) = y$. Call it $\mathrm{pr}(x, y)$, and both rules hold.

And so between two schemes for the same sets there is exactly one bijection that respects the projections. It takes the code of $(x, y)$ in the one to the code of $(x, y)$ in the other, and so it takes the $17$ of the diagonals to $2^2 \cdot 3^3 = 108$.
:::

[^product]: An object $P$ with arrows $p : P \to X$ and $q : P \to Y$, such that for every $S$ with arrows $a : S \to X$ and $b : S \to Y$ there is exactly one arrow $u : S \to P$ with $p \circ u = a$ and $q \circ u = b$. One writes $u = \langle a, b \rangle$. [More about it](/read/dev.cat.products.comparison.known-by-arrows).

::drills schemes

## One argument is enough

What is this good for? An arrow $f : A \to B$ begins at *one* object. But addition wants two numbers. Is it not an arrow at all?

:::atom cat.pairing.two-arguments | Two arguments in one
Let $O$ with $\mathrm{pr}, \pi_1, \pi_2$ be a pairing scheme for $X$ and $Y$, and let $h$ be a function of two arguments, $x$ in $X$ and $y$ in $Y$, with values in $Z$. Then there is exactly one map $\bar h : O \to Z$ with

$$\bar h(\mathrm{pr}(x, y)) = h(x, y) \quad \text{for all } x \text{ and } y .$$

It is $\bar h(o) = h(\pi_1(o), \pi_2(o))$.
:::

For every $o$ is the code of $\pi_1(o)$ and $\pi_2(o)$, so there is no other possibility. And by the first rule this one is right.

So a function of two arguments is a map out of the codes. With the diagonals, addition becomes a map from numbers to numbers which takes $17$ to $5$. You have used it already. It says on which diagonal a number lies.

In this way one can speak of a multiplication without leaving the arrows: it is [an arrow from a product](/read/dev.cat.families.regroup.brackets).

::drills one-argument

## Copy and exchange

Two arrows come with products, however the pairs are coded. One makes two out of one, and goes from $X$ to a product of $X$ with itself. The other exchanges the two, and goes from a product of $X$ and $Y$ to one of $Y$ and $X$. In any [category][^category] in which these products exist let $\delta = \langle 1_X, 1_X \rangle : X \to X \times X$, and let $w = \langle q, p \rangle : X \times Y \to Y \times X$, where $p$ and $q$ are the projections of $X \times Y$. With the diagonals $\delta$ takes $n$ to $c(n, n)$, so $0, 1, 2, 3$ to $0, 4, 12, 24$. And $w$ takes $17$ to $18$.

[^category]: Objects and arrows. If $f$ ends where $g$ begins, there is a composite $g \circ f$, first $f$ and then $g$. Brackets do not matter, and each object $A$ has an identity $1_A$. [More about it](/read/dev.cat.products.arrows.one-after-another)

What happens if one works on the two things, with $f$ on the first and $g$ on the second? For $f : X \to X'$ and $g : Y \to Y'$ the arrow $f \times g : X \times Y \to X' \times Y'$ [does this](/atom/cat.pairing.times). Its two components, that is, what one gets with the two projections, are $f \circ p$ and $g \circ q$.

:::atom cat.pairing.diagonal-laws | Copy first
In any category let the product $X \times X$ exist.

1. $\delta \circ f = \langle f, f \rangle$ for every arrow $f : S \to X$.
2. $(f \times g) \circ \delta = \langle f, g \rangle$ for all $f : X \to Y$ and $g : X \to Z$ for which $Y \times Z$ exists.
:::

Both sides have the same components: $f$ and $f$ in the first line, $f$ and $g$ in the second.

To ask one thing two questions, copy it, and then ask each copy one question.

:::atom cat.pairing.swap-natural | Exchange before or after
In any category let $f : X \to X'$ and $g : Y \to Y'$ be arrows, and let the products $X \times Y$, $Y \times X$, $X' \times Y'$ and $Y' \times X'$ exist. Then

$$w' \circ (f \times g) = (g \times f) \circ w ,$$

where $w$ and $w'$ are the two exchanges.
:::

:::pause
Why? [Think of wires][^cross] that cross each other, and then compute the components.
+++
On the wires $f$ slides along its own wire through the crossing, and so does $g$. For the proof compare components. The first component of $w' \circ (f \times g)$ is the second one of $f \times g$, so $g \circ q$. The first component of $(g \times f) \circ w$ is $g$ after the first one of $w$, so $g \circ q$ too. In the same way the second components are both $f \circ p$. Arrows with the same two components are equal.
:::

[^cross]: ![cross]
  Read from left to right. First work and then cross, or first cross and then work.

::drills laws

## What the code has and the pair has not

Is the pair $(2, 3)$ odd?

The question makes no sense. But its code $17$ is odd. And its other code $108$ is even. So being odd is a property of the code, and not of the pair.

This is easy to see for numbers. It is harder to see where one single code has become a habit. If everything is to be built from sets, then pairs too, and one usually takes the following.

:::atom cat.pairing.kuratowski | A pair made of sets
For sets $m$ and $n$ let

$$k(m, n) = \lbrace \lbrace m \rbrace, \lbrace m, n \rbrace \rbrace .$$

Different pairs have different codes. But $k(m, n)$ has two elements if $m \ne n$, and one element if $m = n$. If no set is an element of itself, then $m$ is never an element of $k(m, n)$, and $n$ is an element of it exactly if $n = \lbrace m \rbrace$.
:::

So "is the second entry an element of the pair?" has an answer here, [sometimes yes and sometimes no][^zero]. With another code the answer may be another one. Nobody who works with pairs wants to know it.

[^zero]: Often one takes $0$ to be the empty set, $1 = \lbrace 0 \rbrace$ and $2 = \lbrace 0, 1 \rbrace$. Then $k(0, 1) = \lbrace \lbrace 0 \rbrace, \lbrace 0, 1 \rbrace \rbrace = \lbrace 1, 2 \rbrace$. So $1$ is an element of the code of $(0, 1)$, and by accident $2$ is an element too. But $k(0, 0) = \lbrace \lbrace 0 \rbrace \rbrace = \lbrace 1 \rbrace$, and $0$ is not an element of it.

:::write kuratowski proof | Reading the sets
Let $K = \lbrace \lbrace m \rbrace, \lbrace m, n \rbrace \rbrace$. Show how to find $m$ and $n$ if only the set $K$ is given. Do not forget the case $m = n$.
+++ hint
What belongs to *every* element of $K$? What belongs to *some* element of $K$?
+++
The elements of $K$ are $\lbrace m \rbrace$ and $\lbrace m, n \rbrace$. The only thing that belongs to both is $m$. So $m$ is found: it is what belongs to every element of $K$.

The things that belong to some element of $K$ are $m$ and $n$. If there is one among them that is different from $m$, it is $n$. If there is none, then $n = m$. So $n$ is found too. In the case $m = n$ the set is $K = \lbrace \lbrace m \rbrace \rbrace$, and the rule gives $m$ and $m$.
:::

How can one tell the properties of the pair from those of the code? Go from one scheme for the same sets to another, by the one bijection that respects the projections. If the property changes on the way, it belongs to the code. If one asks only about the entries, nothing can change, because the bijection keeps the entries.

:::atom cat.pairing.group-product | A group on the codes
Let $O$ be a pairing scheme for the sets of elements of two groups $G$ and $H$. With

$$\mathrm{pr}(x, y) \cdot \mathrm{pr}(x', y') = \mathrm{pr}(x x', y y')$$

$O$ is a group, and the projections are homomorphisms. For two schemes the bijection that respects the projections is an isomorphism of these groups.
:::

Each law can be tested on the first entries and on the second entries, and there it holds.

:::pause
Take the remainders modulo $6$ as codes, for the remainders modulo $2$ and modulo $3$ with addition. Which group is this?
+++
It is the group of the remainders modulo $6$ with addition. For $2$ and $3$ divide $6$, so the sum modulo $6$ of two codes has modulo $2$ the sum of their remainders modulo $2$, and in the same way for $3$. So adding entry by entry is the same as adding modulo $6$. The set of codes was chosen for another reason, and it turns out to be a group that we knew.
:::

::drills accidents

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A single number can hold two, and so any fixed number of them. One only has to be able to read them off.
- The two projections read off the entries. For sets a pairing scheme and a product are the same thing.
- A function of two arguments is a map of one argument, out of the codes.
- The code has properties of its own. A theorem about pairs should use only the entries.
:::

## Problems

:::write whole-book proof | A whole book
Give each finite list of numbers from $0, 1, 2, \dots$ a number, in this way. The empty list gets $0$. A list that begins with $a$, and whose rest has the number $r$, gets $1 + c(a, r)$. So the list with the one entry $0$ gets $1 + c(0, 0) = 1$.

Which list has the number $5$? Prove that every number belongs to exactly one list.
+++ hint
A number $N \ge 1$ is $1 + c(a, r)$ for exactly one pair $(a, r)$. Compare $r$ with $N$.
+++
We have $5 = 1 + 4$ and $4 = c(1, 1)$. So the list begins with $1$, and its rest has the number $1$. This is the list with the one entry $0$. So $5$ belongs to the list $1, 0$.

In general we use induction on $N$. The number $0$ belongs to the empty list, and to no other, since all others get at least $1$. Let $N \ge 1$, and suppose that every smaller number belongs to exactly one list. There is exactly one pair $(a, r)$ with $c(a, r) = N - 1$. A list with the number $N$ is not empty, so it has to begin with $a$ and its rest has to have the number $r$. With $d = a + r$ we have $c(a, r) \ge \frac{d(d+1)}{2} \ge d \ge r$. So $r \le N - 1$, and by assumption there is exactly one list with the number $r$. So there is exactly one list with the number $N$.

If the letters are numbered, a book is a finite list of numbers. So a book is a number, and every number is a list, though most of them are not worth reading.
:::

:::write all-around proof | Is it the only way?
We have a pairing scheme for the numbers $0, 1, 2, \dots$ with themselves, whose codes are exactly the numbers $0, 1, 2, \dots$ Are there others like it, and are they finitely or infinitely many? How can one describe them all?
+++ hint
Rename the codes.
+++
Let $c$ be our scheme, and let $\sigma$ be any bijection from the set of the numbers $0, 1, 2, \dots$ to itself. Then $\sigma(c(m, n))$ is again a scheme whose codes are exactly the numbers. Conversely let $c'$ be another such scheme. Then, as for any two schemes, there is exactly one bijection $\sigma$ with $c'(m, n) = \sigma(c(m, n))$. The projections need no choice of their own. Every number is the code of exactly one pair, and by the first rule they have to give its two entries. So there are as many schemes as bijections, and these are infinitely many. For instance one can exchange $0$ with $1$, or with $2$, or with $3$, and so on. The diagonals are pretty, but for the two rules all these schemes are equally good.
:::
