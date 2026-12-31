---
id: dev.grp.free.higman-relations-no-finite-quotients.four-in-a-circle
title: Can a few harmless rules leave a group that no finite group can show?
status: draft
commission: the reading "can-innocent-relations-kill-group" of the inquiry "presentations" in docs/proposals/levels
mathematics: dev.grp.free.higman-relations-no-finite-quotients.four-in-a-circle/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: []
---

Four elements of a group stand in a circle, and each acts on the next one:

$$aba^{-1} = b^2, \qquad bcb^{-1} = c^2, \qquad cdc^{-1} = d^2, \qquad dad^{-1} = a^2 .$$

[Conjugating the next one squares it][^circle]. No power is said to be $e$, and nothing is said about elements that stand opposite each other.

[^circle]: ![circle]
  Each arrow stands for one rule. The element at its tail squares, by conjugation, the element at its head.

Look for four such elements. Four times $e$ will do, of course. Take permutations, matrices with remainders as entries, or the symmetries of a figure, as many as you like, but a finite group.

:::write guess line | What will you find?
Is there a finite group with four such elements that are not all $e$? And is there any group at all?
:::

## One arrow

Begin with one rule, $aba^{-1} = b^2$. This is easy to satisfy.

:::pause
Let $b$ be the cycle $(1\,2\,3\,4\,5)$. Find a permutation $a$ with $aba^{-1} = b^2$.
+++
The permutation $aba^{-1}$ is the cycle $(a(1)\,a(2)\,a(3)\,a(4)\,a(5))$. It is to be $b^2 = (1\,3\,5\,2\,4)$. A cycle may be written with any of its entries in front. Let us begin with $1$. Then $a$ sends $1, 2, 3, 4, 5$ to $1, 3, 5, 2, 4$. This is the cycle $(2\,3\,5\,4)$, of the order $4$. With another entry in front one finds another solution.
:::

What do the orders have to do with each other? *Carry out the conjugation several times.* From $aba^{-1} = b^2$ follows $a^2ba^{-2} = ab^2a^{-1} = (aba^{-1})^2 = b^4$, and in general

$$a^kba^{-k} = b^{2^k} .$$

Now let the group be finite, and let $k$ be the order of $a$. Then $a^k = e$, so $b = b^{2^k}$, and

$$b^{2^k - 1} = e .$$

*So the order of $b$ divides $2^k - 1$, where $k$ is the order of $a$.* In the example $5$ divides $2^4 - 1 = 15$.

:::pause
Suppose $a$ has the order $2$. What can the order of $b$ be? And what if $a = e$?
+++
If $a$ has the order $2$, the order of $b$ divides $3$. So it is $1$ or $3$. Both occur with $a = (1\,2)$, for $b = e$ and for $b = (1\,2\,3)$, since $a$ conjugates this cycle to its inverse, which is its square. If $a = e$, then $b = b^2$, so $b = e$.
:::

## The smallest prime

The orders of $a$ and $b$ are tied together by a power of $2$. What can be handed on from one element to the next? The orders themselves may become larger or smaller. *Look at their smallest prime divisors.*

Let $b \ne e$, and let $p$ be the smallest prime number that divides the order of $b$. Then $p$ divides $2^k - 1$. So $2^k$ leaves the remainder $1$ on division by $p$. In particular $p \ne 2$.

:::pause
Let $r$ be the smallest number $\ge 1$ such that $2^r$ leaves the remainder $1$ on division by $p$. Why does $r$ divide $k$, and why is $1 < r < p$?
+++
Multiplication by $2$ sends the remainders $1, 2, 4, 8, \dots$ round, and it [comes back to $1$ exactly at the multiples of $r$](/read/dev.grp.foundations.order-of-power.come-back). As $2^k$ leaves the remainder $1$, $r$ divides $k$. We have $r > 1$, since $2^1$ leaves the remainder $1$ only if $p$ divides $1$. And [the powers of $2$ take only the $p - 1$ remainders other than $0$](/read/dev.grp.cosets.fermat-euler.what-powers-do), so they are back after at most $p - 1$ steps.
:::

So the order $k$ of $a$ has a divisor $r$ with $1 < r < p$. Hence it has [a prime divisor smaller than $p$][^descent].

*If $aba^{-1} = b^2$ and $b \ne e$ in a finite group, then $a \ne e$, and the order of $a$ has a smaller smallest prime divisor than the order of $b$.*

[^descent]: ![descent]
  For each odd prime number $p$ up to $43$ the smallest prime divisor of the number of steps in which the powers of $2$ come back to $1$. All points lie below the line.

## Round the circle

Now all four rules. Let $a, b, c, d$ be such elements in a finite group, and suppose $b \ne e$. Then $a \ne e$. By the rule $dad^{-1} = a^2$ also $d \ne e$, and so on round the circle. So none of the four is $e$. Let $p_a, p_b, p_c, p_d$ be the smallest prime divisors of their orders.

:::pause
What does the rule for one arrow say about the four prime numbers?
+++
From $aba^{-1} = b^2$ follows $p_a < p_b$. In the same way $p_b < p_c$, $p_c < p_d$ and $p_d < p_a$. Together $p_a < p_b < p_c < p_d < p_a$. This is impossible.
:::

So all four are $e$. The number four did not matter.

:::atom grp.free.higman-relations-no-finite-quotients | Nothing finite in the circle
Let $x_1, \dots, x_n$ be elements of a finite group with $x_ix_{i+1}x_i^{-1} = x_{i+1}^2$ for all $i$, where $x_{n+1}$ means $x_1$. Then all of them are $e$.
:::

*In every finite group the rules for the circle force everything to be $e$.* For an open chain this is wrong. With $a$ and $b$ from the example and without the last arrow there is no contradiction, since a chain has a beginning.

::live grp-presentations/circle

::drills circle

## Then the rules kill everything?

So whoever looks for four such elements in finite groups never finds any besides $e$. One could check all groups up to a million elements. Does it follow that the largest group with these rules is trivial?

For a circle of two elements this is right. From $aba^{-1} = b^2$ and $bab^{-1} = a^2$ follows $ba = e$ and then $a = b = e$, [in every group, by a short calculation](/read/dev.grp.free.tietze.over-the-pass). For three elements it is right as well, though [the calculation is longer](/atom/grp.free.higman-three-generators-trivial). *For four it is wrong.*

:::atom grp.trees.higman | Higman's group
The group $\langle a, b, c, d \mid aba^{-1} = b^2, \; bcb^{-1} = c^2, \; cdc^{-1} = d^2, \; dad^{-1} = a^2 \rangle$ is infinite. Every homomorphism from it to a finite group sends everything to $e$.
:::

Graham Higman found it in 1951. The second sentence we have proved. For the first one we need an infinite group with four such elements. No finite model can help, so it has to be built in another way.

:::recall guess
In a finite group there are none but $e$. But there is an infinite group with four such elements that are not $e$.
:::

## Two halves are joined

*Cut the circle into two halves, and join them again.* For this one needs to know how groups are joined. Let $G$ and $H$ be two groups that have a subgroup $A$ in common. Take all generators and all relations of both, and demand nothing more than that $A$ is the same in both. The result is called the *amalgam* of $G$ and $H$ along $A$. Could something collapse in it?

:::atom grp.trees.amalgam-normal-form | Nothing collapses
Let $P$ be the amalgam of $G$ and $H$ along $A$. Then $G$ and $H$ are subgroups of $P$. If $n \ge 1$ elements are taken in turn from $G$ and from $H$, and none of them lies in $A$, then their product in $P$ does not lie in $A$. In particular it is not $e$.
:::

We use this theorem [without its proof](/atom/grp.trees.amalgam-normal-form.proof). Now build up the circle.

*One arrow.* Let $K = \langle a, b \mid aba^{-1} = b^2 \rangle$. Two maps of the line of numbers are a model, $a(x) = 2x$ and $b(x) = x + 1$. For $aba^{-1}(x) = 2(\frac x2 + 1) = x + 2$.

:::pause
Show that $a$ and $b$ have infinite order in $K$, and that no power of $a$ is a power of $b$, except $e$.
+++
In the model $a^i$ is the map $x \mapsto 2^ix$, and $b^j$ is $x \mapsto x + j$. If the two are equal, the values at $0$ give $j = 0$, and then $2^i = 1$, so $i = 0$. What is different in the model is different in $K$. So $a^i = b^j$ holds only for $i = j = 0$. With $j = 0$ this says that $a$ has infinite order, and with $i = 0$ that $b$ has.
:::

*Two arrows.* The groups $\langle a, b \mid aba^{-1} = b^2 \rangle$ and $\langle b, c \mid bcb^{-1} = c^2 \rangle$ both contain an infinite cyclic group, generated by $b$. For the second group this is the last question again, with $b$ in the part of $a$ and $c$ in the part of $b$. Join them along it. The amalgam is the group with the letters $a, b, c$ and both rules. In it take a product of one or more factors, in turn powers of $a$ and powers of $c$, with exponents that are not $0$. An example is $a^2c^{-1}ac^3$. No such power of $a$ is a power of $b$, and no such power of $c$ is one either. *So the product is not $e$.* Every reduced word in $a$ and $c$ that is not empty is such a product. The elements $a$ and $c$ obey no relation at all. They are the letters of [a free group](/read/dev.grp.free.universal-property.two-commands).

[*Four arrows.*][^halves] The other half of the circle is the group with the letters $c, d, a$ and the rules $cdc^{-1} = d^2$, $dad^{-1} = a^2$. It is the same group with other names. So in it $c$ and $a$ are letters of a free group too. Hence both halves contain the free group on $a$ and $c$, and they can be joined along it. The amalgam has the letters $a, b, c, d$ and all four rules. *It is Higman's group.* As nothing collapses, it contains both halves, and in them $a$ has infinite order. So the group is infinite. $\blacksquare$

[^halves]: ![halves]
  Two halves of the circle. They have the corners $a$ and $c$ in common, and between these there is no rule.

:::pause
Why does the same plan fail for three elements in a circle, with the halves $a \to b \to c$ and $c \to a$?
+++
In the first half $a$ and $c$ are letters of a free group. In the second half they obey the rule $cac^{-1} = a^2$. So the subgroup that $a$ and $c$ generate is not the same in both halves, and the theorem cannot be used. In a circle of four, there is no rule between two opposite elements.
:::

## What finite models cannot show

To show that a word is not $e$, we have so far looked for a model, and mostly we found one with [permutations of few things](/read/dev.grp.free.von-dyck.two-short-rules). In Higman's group this never succeeds. *No element of it other than $e$ can be told from $e$ by a homomorphism to a finite group.* No computer that searches finite groups will find out that $a \ne e$. The free group is quite different, for there [each word other than $e$ can be seen in some finite group](/read/dev.grp.free.hopfian.no-pair-lost). Groups in which this holds for every element other than $e$ are called *residually finite*.

:::pause no
Could the group perhaps be described by matrices whose entries are, say, real or complex numbers?
+++
No, not faithfully. Take a group of invertible matrices of one finite size over a field, and let finitely many of them generate it. It has been proved that for every matrix in it other than the unit matrix there is a finite image of the group in which this matrix does not become $e$. This is [a theorem of Maltsev](/atom/grp.presentations.maltsev). In Higman's group there is no such image.
:::

So a list of rules is a strange thing. *Even a short list need not show what it does.* The rules may leave a well known group, as with the [regular solids](/read/dev.grp.presentations.table.twelve-rows). They may leave nothing. Or they may leave an infinite group whose only finite image is the group with one element.

::drills infinite

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- From $aba^{-1} = b^2$ follows $a^kba^{-k} = b^{2^k}$. So the order of $b$ divides $2^k - 1$ if $a^k = e$ for some $k \ge 1$.
- If $aba^{-1} = b^2$, both orders are finite and $b \ne e$, then $a \ne e$, and the smallest prime divisor of the order becomes smaller from $b$ to $a$. Something that becomes smaller with every step cannot go round a circle. This way of proving is called *descent*.
- In a finite group elements in such a circle are all $e$.
- With two or three elements this holds in every group. With four there is an infinite group in which they are not $e$.
- Groups can be joined along a common subgroup, and nothing collapses. So one can build an infinite model step by step.
- A word that is not $e$ cannot always be told from $e$ in a model with finitely many elements. That one finds no such model does not prove that the word is $e$.
:::

## Problems

:::write memory proof | From memory
Let $a, b, c, d$ be elements of a finite group with $aba^{-1} = b^2$, $bcb^{-1} = c^2$, $cdc^{-1} = d^2$, $dad^{-1} = a^2$. Show that all of them are $e$.
+++ hint
Show first that all four are $e$ if one of them is. Now suppose that none is $e$. Let $p$ be the smallest prime divisor of the order of $b$, and $k$ the order of $a$. Why does $p$ divide $2^k - 1$?
+++
First, if one of them is $e$, so is the next one: from $a = e$ follows $b = b^2$, so $b = e$. So either all are $e$ or none is.

Suppose none is $e$. Let $k$ be the order of $a$ and $p$ the smallest prime divisor of the order of $b$. From $a^kba^{-k} = b^{2^k}$ and $a^k = e$ follows $b^{2^k - 1} = e$. So $p$ divides $2^k - 1$. Hence $p$ is odd, and $2^k$ leaves the remainder $1$ on division by $p$. Let $r \ge 1$ be the smallest exponent for which $2^r$ leaves the remainder $1$. Then $r$ divides $k$. As $p$ does not divide $2^1 - 1$, $r > 1$. By Fermat's theorem $r \le p - 1$. So $r$ has a prime divisor $q$ with $q \le r < p$, and $q$ divides $k$. So the smallest prime divisor of the order of $a$ is less than $p$.

The same holds for each of the four rules. If $p_a, p_b, p_c, p_d$ are the smallest prime divisors of the four orders, then $p_a < p_b < p_c < p_d < p_a$, a contradiction.
:::

:::write exponents proof | Which exponents leave nothing?
Let $s$ be an integer and $n \ge 1$. In a finite group let $x_ix_{i+1}x_i^{-1} = x_{i+1}^s$ for $i = 1, \dots, n$, where $x_{n+1}$ means $x_1$. For $s = 2$ all $x_i$ are $e$. For which other $s$ are they always $e$? Where does the proof for $s = 2$ use the number $2$?
+++ hint
Look at commutative groups first. What do the rules say there?
+++
For $s = 0$ the right sides are $e$. Then $x_ix_{i+1}x_i^{-1} = e$, so all $x_{i+1}$ are $e$.

In a commutative group the rules say $x_{i+1}^{s-1} = e$. For $s = 1$ they hold for all elements, for example in the group with two elements. If $s$ is not $0$, $1$ or $2$, then $|s - 1| \ge 2$. In the cyclic group with $|s - 1|$ elements the rules hold for all elements, for instance if all $x_i$ are a generator. So only $s = 0$ and $s = 2$ leave nothing.

The proof uses that $r > 1$, that is, that $p$ does not divide $s^1 - 1$. For $s = 2$ this is $1$, and no prime number divides $1$. If $s$ is neither $0$ nor $2$, there is a prime number $p$ that divides $s - 1$, and for $s = 1$ every prime number does. Modulo such a $p$ the powers of $s$ are back at $1$ after one step, so $r = 1$, and the descent breaks off.
:::

:::write open-chain proof | A chain with a beginning
Show that for every $n \ge 2$ there is a finite group with elements $x_1, \dots, x_n$, none of which is $e$, such that $x_ix_{i+1}x_i^{-1} = x_{i+1}^2$ for $i = 1, \dots, n - 1$.
+++ hint
Go forwards. If $x_i$ is given in a finite group, look for a larger one that contains an element $x_{i+1}$ which is squared by $x_i$.
+++ hint
Let $k$ be the order of $x_i$ in the group $G$, and let $q = 2^k - 1$. If $k \ge 2$, then $q \ge 3$. Let $G$ act on many copies of the cyclic group with $q$ elements.
+++
For $n = 2$ the group of permutations of three points is enough. Take $x_1 = (1\,2)$ and $x_2 = (1\,2\,3)$. Then $x_1x_2x_1^{-1} = x_2^{-1} = x_2^2$.

Suppose elements $x_1, \dots, x_i$ in a finite group $G$ have been found, with $x_i \ne e$. Let $k \ge 2$ be the order of $x_i$ and $q = 2^k - 1 \ge 3$. Let $V$ be the set of all maps $f$ from $G$ to the remainders modulo $q$. With addition it is a finite commutative group. For $g$ in $G$ let $(gf)(h) = f(g^{-1}h)$. This only moves the values to other places, so $f \mapsto gf$ is an automorphism of $V$, and $g(g'f) = (gg')f$. Hence there is [the semidirect product](/atom/grp.products.semidirect-product) of $V$ and $G$. It is a finite group that [contains copies of $V$ and $G$](/atom/grp.products.semidirect-structure), and in it conjugation by $g$ sends $f$ to $gf$. We look for $f \ne 0$ with $x_if = 2f$, that is, $f(x_i^{-1}h) = 2f(h)$ for all $h$. Put $f(x_i^{-j}) = 2^j$ for all $j$, and $f(h) = 0$ if $h$ is no power of $x_i$. This is well defined, since $x_i^k = e$ and $2^k$ leaves the remainder $1$ modulo $q$. Then $f(x_i^{-1}x_i^{-j}) = 2^{j+1} = 2f(x_i^{-j})$. So $x_{i+1} = f$ is an element other than $e$ with $x_ix_{i+1}x_i^{-1} = x_{i+1}^2$. The other rules still hold, since $G$ lies in the larger group.
:::
