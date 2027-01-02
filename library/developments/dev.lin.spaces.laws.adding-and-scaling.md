---
id: dev.lin.spaces.laws.adding-and-scaling
title: What do columns, functions and sequences have in common?
status: draft
commission: the reading "laws-and-examples" of the inquiry "adding-scaling" in docs/proposals/levels (issue 1297)
checks: dev.lin.spaces.laws.adding-and-scaling/checks/
mathematics: dev.lin.spaces.laws.adding-and-scaling/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

Choose two whole numbers and write one under the other. Below them write their sum. Go on in this way: each new number is the sum of the two before it. Stop when you have ten.

Let me see only the seventh. I multiply it by $11$, and that is the sum of all ten.

:::live lin-spaces/own-list-said
Somebody who starts with $2$ and $1$ gets $2, 1, 3, 4, 7, 11, 18, 29, 47, 76$. The seventh is $18$, and the sum is $198 = 11 \cdot 18$. Try it with numbers of your own, negative ones if you like.
:::

It never fails. But there are infinitely many ways to start, and nobody has tried them all.

:::write guess line
It is enough to look at two lists. Which two would you take, and why should they speak for all the others? Guess in one line.
:::

## Two lists speak for all

Call a list *good* if each term, from the third on, is the sum of the two before it. Take two good lists and add them place by place:

$$\begin{array}{rrrrrr} 1 & 1 & 2 & 3 & 5 & \cdots \\ 2 & 1 & 3 & 4 & 7 & \cdots \\ \hline 3 & 2 & 5 & 7 & 12 & \cdots \end{array}$$

The sum is good again. This is no luck. If $a_{n+2} = a_{n+1} + a_n$ and $b_{n+2} = b_{n+1} + b_n$, add the two equations. In the same way three times a good list is a good list, and so is any multiple. We say for short that the rule *goes along* with adding and with multiplying.

So from a few good lists we can make many. Here are two that begin as simply as possible:

$$\begin{aligned} E &= 1, 0, 1, 1, 2, 3, 5, 8, 13, 21, \dots \\ F &= 0, 1, 1, 2, 3, 5, 8, 13, 21, 34, \dots \end{aligned}$$

Let $x$ and $y$ be any numbers. The list $xE + yF$ is good, and it starts with $x, y$. But the first two terms of a good list decide all the others. So $xE + yF$ is *the* good list that starts with $x, y$, and [every good list is of this form][^stack].

[^stack]: ![stack]
  The good list that starts with $1, 2$. Each bar is its part $1E$, with its part $2F$ on top.

Now the trick. The first ten terms of $E$ add up to $55$, and its seventh term is $5$. Those of $F$ add up to $88$, and its seventh term is $8$. So it works for $E$ and for $F$. For $xE + yF$ the sum of ten terms is $55x + 88y$, and the seventh term is $5x + 8y$. Since $55x + 88y = 11(5x + 8y)$, it works for all.

We could have taken two other lists, for instance those that start with $1, 1$ and with $1, 2$. What matters is that all the others can be made of them.

::live lin-spaces/own-list

:::note
*Two instead of infinitely many.* For $E$ and $F$ we only did sums. What made it a proof was that both sides of the claim go along with adding and with multiplying.
:::

::drills two-lists

## What was used

Hardly anything about lists. We added things, we multiplied them by numbers, and we rearranged. Many things in mathematics allow this: columns of numbers, functions, shifts of the plane. If we prove something from the rules of rearranging alone, we have proved it for all of them.

So let us write the rules down. The numbers may come from any [field][^field] $K$.

[^field]: A set of numbers in which one can add, subtract, multiply and divide, except by $0$, with the usual rules. The rational, the real and the complex numbers are fields. So are the remainders $0, 1, \dots, p - 1$ on division by a prime number $p$, if one calculates and then takes the remainder. The smallest field has only $0$ and $1$, and there $1 + 1 = 0$. [More about fields](/atom/ring.witt.field).

:::atom lin.maps.vector-laws | Vector spaces
Let $K$ be a field. A *vector space* over $K$ is a set $V$ in which any two elements have a sum $v + w$ and in which every $v$ has a multiple $rv$ for each $r$ in $K$, so that the following holds for all $u, v, w$ in $V$ and all $r, s$ in $K$.

- *Adding.* $u + (v + w) = (u + v) + w$ and $v + w = w + v$. There is an element $0$ with $v + 0 = v$ for all $v$, and every $v$ has a $-v$ with $v + (-v) = 0$.
- *Scaling.* $1v = v$ and $(rs)v = r(sv)$.
- *Both together.* $(r + s)v = rv + sv$ and $r(v + w) = rv + rw$.

The elements of $V$ are called *vectors*, those of $K$ *scalars*.
:::

The first line says that the vectors form a [commutative group][^group]. The sign $0$ now has two meanings, the scalar and the vector. One can always see which is meant.

[^group]: A set with an operation that is associative, that has an element which changes nothing, and in which everything can be undone. It is commutative if the order does not matter. [What this is good for](/read/dev.grp.foundations.units-of-a-monoid.undo).

The definition does not say what a vector is. It need not have a length or a direction, or be a column. It is anything that lives in a set where these rules hold.

The other half of our proof was about the two sides of the claim, "the sum of the first ten" and "eleven times the seventh". Each of them assigns a number to a list. For a sum of lists it gives the sum of the numbers, and for a multiple of a list the same multiple of the number. (The numbers $K$ are a vector space too, over themselves.)

:::atom lin.maps.linear | Linear maps
Let $V$ and $W$ be vector spaces over the same field $K$. A map $T : V \to W$ is *linear* if $T(v + w) = T(v) + T(w)$ and $T(rv) = rT(v)$ for all $v, w$ in $V$ and all $r$ in $K$.
:::

And this is the trick, freed from its numbers: *if two linear maps agree on $E$ and on $F$, they agree on every $xE + yF$*. For a linear map $T$ has the value $xT(E) + yT(F)$ there, and this depends only on $T(E)$ and $T(F)$.

## One place at a time

Must one check eight rules for each new example? Rarely. Look at $r(f + g) = rf + rg$ for lists. Two lists are equal if they are equal at each place, and at one place the equation speaks of numbers, where we know it. The same goes for every other rule, and for more than lists.

:::atom lin.spaces.functions | Functions
Let $X$ be any set and $V$ a vector space over $K$. Add and scale functions $X \to V$ place by place: $(f + g)(x) = f(x) + g(x)$ and $(rf)(x) = r\,f(x)$. Then the functions $X \to V$ form a vector space over $K$. Its zero is the function with the value $0$ everywhere.
:::

With this one sentence we have [most of the examples][^places]. A column with $n$ entries is a function on $\{1, \dots, n\}$. These columns form the space $K^n$. An endless list is a function on the places $1, 2, 3, \dots$. The temperature of a day is a function on the hours. To read off the value at one place is a linear map.

[^places]: ![places]
  A column, an endless list and a temperature. Each is a function: it has one value at every place.

:::pause
What if $X$ is empty?
+++
There is exactly one function on the empty set: nothing has to be chosen. So the space has one element, which must be $0$. This is the *zero space*. It is the smallest vector space, and it obeys all the rules.
:::

::drills places

## What the rules say about zero

Is $(-1)v$ the negative of $v$, so that $v + (-1)v = 0$? For columns this is clear. But a vector is anything now, and we may use the rules only.

They are enough. The key is that *a vector $x$ with $x + x = x$ is $0$*: subtract one $x$ on both sides. Now $0v + 0v = (0 + 0)v = 0v$, so $0v = 0$. And $r0 + r0 = r(0 + 0) = r0$, so $r0 = 0$. Finally

$$v + (-1)v = (1 + (-1))v = 0v = 0 ,$$

so $(-1)v$ is the negative of $v$. The rule $1v = v$, which seemed to say nothing, was needed here.

:::atom lin.spaces.zero-laws | When is a multiple zero?
Let $v$ be a vector and $r$ a scalar. Then $rv = 0$ exactly when $r = 0$ or $v = 0$.
:::

One direction we have. For the other let $rv = 0$ and $r \neq 0$. Then we may divide: $v = 1v = (r^{-1}r)v = r^{-1}(rv) = r^{-1}0 = 0$.

:::pause
Where did the proof use that $K$ is a field? Look for something that can be added and multiplied by whole numbers, and where $2v = 0$ although $v$ is not zero.
+++
It used that $r$ has an inverse. For $0v = 0$ and $r0 = 0$ nobody had to divide. On a clock with $6$ hours we have $3 + 3 = 0$. So $2 \cdot 3 = 0$, though neither the number $2$ nor the hour $3$ is zero. All eight rules hold when whole numbers multiply hours. Only the whole numbers are not a field.
:::

::drills zero

## Parts that are closed

The good lists are not all lists. They are a part of a space, and we never had to leave it.

:::atom lin.maps.vector-laws | Subspaces
A *subspace* of a vector space $V$ is a subset that contains $0$ and, with any $v$ and $w$, also $v + w$ and all multiples $rv$.
:::

A subspace is itself a vector space. The equations hold for all vectors of $V$, so they hold for those of the part, and $-v$ is there, for it is the multiple $(-1)v$. [What has to be checked][^four] is only that $0$ is there, and that adding and scaling do not lead out.

[^four]: ![four]
  Four parts of the plane. Only the first is a subspace. The second lacks $0$. What goes wrong in the other two?

This can be said in one line.

:::atom lin.spaces.subspace-test | How to recognise a subspace
A subset $S$ of a vector space is a subspace if and only if $S$ is not empty and $v + rw$ lies in $S$ for all $v, w$ in $S$ and all scalars $r$.
:::

A subspace passes this test. Conversely let $S$ pass it, and choose well what to put in. There is some $v$ in $S$. Take $w = v$ and $r = -1$: then $v + (-1)v$ is in $S$. This is $0$. Now take $0$ in the place of $v$, and $S$ contains every multiple $rw$. Take $r = 1$, and it contains every sum.

::drills closed

Subspaces often come from conditions. Take a linear map $T$ and all vectors $v$ with $T(v) = 0$. They form a subspace: $T(0) = T(0 \cdot 0) = 0\,T(0) = 0$, and if $T(v) = T(w) = 0$, then $T(v + rw) = 0$. So $x + y + z = 0$ describes a subspace of $K^3$, and so does $x - 2y = 0$. What about [both conditions together][^both]? The vectors that lie in all the subspaces of some family form a subspace again. It contains $0$, and one cannot leave it by adding or scaling, for one can leave none of the family.

[^both]: The same holds for [subgroups of a group](/atom/grp.foundations.intersection-of-subgroups), and for the same reason: each member of the family is closed.

## Can every group be scaled?

The hours of a clock can be added. Can one find a field whose elements scale them, by some clever rule nobody has thought of?

Take four things that can be added, in two ways. First [the hours $0, 1, 2, 3$][^doubles] on a clock with four hours, where $3 + 1 = 0$. Second the pairs $(0,0), (1,0), (0,1), (1,1)$, added place by place with $1 + 1 = 0$. Both are commutative groups with four elements. The second is a vector space over the field with two elements, as we know. And the first?

[^doubles]: ![doubles]
  Each arrow leads from $v$ to $v + v$. Left the hours, right the pairs.

Whatever the field is, it contains $1 + 1$, and we call this $2$. Then $v + v = 1v + 1v = 2v$. So *doubling is scaling*, and nobody can choose it. Now let $v$ be the hour $1$. Doubling twice leads from $1$ to $2$ and then to $0$. So $2(2v) = 0$. As we know, a multiple is zero only if the scalar $2$ is $0$ in the field, or if the vector $2v$ is. In both cases $v + v = 2v = 0$. But $v + v$ is the hour $2$, and not the hour $0$. No field scales this clock.

:::atom lin.spaces.false-every-group | Every commutative group can be scaled
For every commutative group there are a field and a scaling that make it a vector space.
:::

What is wrong with this clock? Let $r$ be a scalar of a vector space. If $r = 0$, it sends every vector to $0$. If $r \neq 0$, one can divide: each $w$ is $rv$ for $v = r^{-1}w$, and for no other $v$. So a scalar either sends everything to $0$, or it [hits every vector exactly once][^once].

[^once]: ![once]
  Doubling, read from left to right. With four hours two arrows end at $0$, and none at $1$. With three hours exactly one arrow ends at each.

We do not know how the scalars of an unknown field would act. But twice $v$ is always $v + v$, and three times $v$ is always $v + v + v$. So we know enough to test a group: doubling must send everything to $0$, or hit every element exactly once, and the same holds for taking three times, four times, and so on. On the clock with four hours doubling does neither. It does not send $1$ to $0$, and it never hits the hour $1$.

One such failure shows that no field scales the group. To show that a group *can* be scaled, name a field and say how it scales.

::drills groups

## Fewer scalars

The complex numbers form a vector space over themselves, with multiplication as scaling. They also form one over the real numbers: just stop using the other scalars. This works whenever a field lies in a larger one and calculates in the same way.

:::atom lin.spaces.larger-field | A larger field is a space over a smaller one
Let $K$ be a field that lies in the field $L$, with the same sums and products. Every vector space over $L$ is also a vector space over $K$, with the same addition and the same multiples. In particular $L$ itself is a vector space over $K$.
:::

The vectors have not changed, but there is less that one can do with them. Over the complex numbers [every number is a multiple of $1$][^halo]. Over the real numbers the multiples of $1$ are only the real line, and it has become a subspace. So here more subsets are subspaces, and more maps are linear. For example, the map $x + iy \mapsto y$ respects sums and real multiples. It does not respect multiplication by $i$: it sends $1$ to $0$, but $i \cdot 1$ to $1$.

[^halo]: ![halo]
  The multiples of $1 + \tfrac12 i$: with real scalars the line, with complex ones the whole plane.

::drills fewer

## Why eleven?

We have proved that the trick works. Do we know why the number is $11$? The sums were $55$ and $88$, and both happen to be divisible by $11$. A curious mind is not content with "happen".

Let us calculate with remainders on division by $11$. They form a field, so all we have said holds. Here $7 + 8 = 4$, because $15$ has the remainder $4$, and in what follows we write $15 = 4$ for this. If we take the remainders in a good list of whole numbers, it is still good. And its first ten terms have a sum divisible by $11$ exactly if in this field the sum is $0$.

So look at the vector space of all good lists with entries in this field. Is there one whose terms are easy to add? Try the list $1, \lambda, \lambda^2, \lambda^3, \dots$, in which each term is $\lambda$ times the one before. It is good exactly when $\lambda^2 = \lambda + 1$. Among the rational numbers there is no such $\lambda$. But here

$$\begin{aligned} 4^2 &= 16 = 5 = 4 + 1 , \\ 8^2 &= 64 = 9 = 8 + 1 . \end{aligned}$$

So the powers of $4$ and the powers of $8$ are good lists. And every good list here is $p$ times the first plus $q$ times the second. For this we need only the first two terms right, $p + q = x$ and $4p + 8q = y$. So $4q = y - 4x$, and one can divide by $4$.

[^round]: ![round]
  The powers of $8$, with remainders by $11$. To multiply by $8$ is to turn by one step, and after ten steps one is home.

Now add ten terms of the second list: $s = 1 + 8 + 8^2 + \dots + 8^9$. Multiply by $8$. Every term moves up by one. The last becomes $8^{10}$, and [the picture shows][^round] that this is $1$, which was the first. So the ten terms are the same as before, and $8s = s$. Then $7s = 0$, and therefore $s = 0$. The same works with $4$, since $4^5 = 1024 = 11 \cdot 93 + 1$, and so $4^{10} = 1$ too. So both sums are $0$, and "the sum of the first ten" is a linear map. It is $0$ on every good list.

That is where the eleven comes from. Among the eleven remainders all good lists are made of two lists of powers, and these run in circles. After ten steps both are home, the powers of $4$ even for the second time, and on the way each adds up to nothing. It works for *any* ten terms in a row, for they are the beginning of another good list.

::live lin-spaces/own-list show=rounds

This explains why $11$ divides the sum. It does not yet explain why the quotient stands in the seventh place. That is a question for the end of the page.

:::pause
In one line of this argument $s = 0$ followed from $7s = 0$. Would it also follow if $s$ were one of the remainders by $14$?
+++
No. There $7 \cdot 2 = 14 = 0$, and $2$ is not $0$. The remainders by $14$ are not a field.
:::

:::write whole-proof proof | Zero, with nothing in front of you
Let $V$ be a vector space over a field, $v$ a vector and $r$ a scalar. Prove from the rules that $0v = 0$, that $r0 = 0$, and that $rv = 0$ only if $r = 0$ or $v = 0$. Mark the step in which you divide.
+++ hint
What can you say about a vector $x$ with $x + x = x$?
+++
If $x + x = x$, adding $-x$ on both sides gives $x = 0$. Now $0v + 0v = (0 + 0)v = 0v$, so $0v = 0$. And $r0 + r0 = r(0 + 0) = r0$, so $r0 = 0$.

Let $rv = 0$ and $r \neq 0$. Since $K$ is a field, $r$ has an inverse. This is the step in which one divides. So $v = 1v = (r^{-1}r)v = r^{-1}(rv) = r^{-1}0 = 0$.
:::

:::recall guess
Your guess about the two lists was this. Would you say it differently now?
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If both sides of an equation go along with adding and scaling, check it on vectors from which all others are made.
- Do not ask what a vector is. Ask what one may do with it.
- To prove an equation between functions, prove it at each place. There it speaks only of values.
- To see that a set is a space, look for a larger space of which it is a subspace.
- Mark each step in which you divide by a scalar. Where one cannot divide, the proof may fail there.
- When a number in a theorem looks like an accident, change the world in which you calculate, and look again.
:::

## Problems

::problem x.lin.spaces.positive-numbers

::problem x.lin.spaces.unit-law

:::write seventh proof | Why the seventh?
Let $a_1, a_2, a_3, \dots$ be a good list of numbers. Show that $a_1 + a_2 + \dots + a_{10} = a_{12} - a_2$. So the trick says that $a_{12} - a_2 = 11\,a_7$, and the seventh place is the middle between the second and the twelfth. To see where the $11$ comes from, let $\lambda$ be a real number with $\lambda^2 = \lambda + 1$. Compute $\lambda^5 - \lambda^{-5}$, and deduce $a_{12} - a_2 = 11\,a_7$ once more, first for the list $1, \lambda, \lambda^2, \dots$.
+++ hint
$a_1 = a_3 - a_2$, $a_2 = a_4 - a_3$, and so on.
+++ hint
Write every power of $\lambda$ as $m\lambda + n$ with whole numbers $m$ and $n$. From $\lambda^2 = \lambda + 1$ you also get $\lambda^{-1} = \lambda - 1$.
+++
Each term is a difference, $a_k = a_{k+2} - a_{k+1}$. In the sum of the first ten everything cancels except $a_{12} - a_2$.

By $\lambda^2 = \lambda + 1$ we get one after the other $\lambda^3 = 2\lambda + 1$, $\lambda^4 = 3\lambda + 2$, $\lambda^5 = 5\lambda + 3$. In the other direction $\lambda^{-1} = \lambda - 1$, and dividing by $\lambda$ again and again gives $\lambda^{-2} = 2 - \lambda$, $\lambda^{-3} = 2\lambda - 3$, $\lambda^{-4} = 5 - 3\lambda$, $\lambda^{-5} = 5\lambda - 8$. So $\lambda^5 - \lambda^{-5} = 11$, a whole number.

In the list with $a_k = \lambda^{k-1}$ this means $a_{12} - a_2 = \lambda^{11} - \lambda = \lambda^6(\lambda^5 - \lambda^{-5}) = 11\,a_7$. There are two such $\lambda$, namely $\tfrac12(1 + \sqrt5)$ and $\tfrac12(1 - \sqrt5)$. Every good list of real numbers is made of the two lists of powers, since they differ in the second term. So the same $11$ serves for all.
:::

:::write hundredth proof | The hundredth Fibonacci number
The Fibonacci numbers are the good list $F$, which begins with $F_0 = 0$, $F_1 = 1$. Show that $F_n$ and $F_{n+10}$ always have the same remainder on division by $11$. Which of $F_{100}$, $F_{101}$, $F_{102}$ are divisible by $11$? Then find a formula: numbers $p$ and $q$ from $0$ to $10$ such that $F_n$ has the same remainder as $p \cdot 4^n + q \cdot 8^n$ for every $n$.
+++ hint
In the field with eleven elements every good list is made of the powers of $4$ and the powers of $8$.
+++ hint
For the formula, compare the first two terms.
+++
In the field with eleven elements $F = pA + qB$, where $A_n = 4^n$ and $B_n = 8^n$. Since $4^5 = 1024 = 11 \cdot 93 + 1$, we have $4^{10} = 1$. And $8^2 = 9$, $8^4 = 81 = 4$, $8^8 = 16 = 5$, so $8^{10} = 5 \cdot 9 = 45 = 1$. So $A$ and $B$ repeat after ten steps, and with them $F$.

Therefore $F_{100} = F_0 = 0$, $F_{101} = F_1 = 1$ and $F_{102} = F_2 = 1$. Only $F_{100}$ is divisible by $11$. It has $21$ digits, and we did not have to write one of them.

For the formula, $p + q = 0$ and $4p + 8q = 1$. So $4q = 1$, which gives $q = 3$, because $12 = 1$, and $p = -3 = 8$. So $F_n$ has the remainder of $8 \cdot 4^n + 3 \cdot 8^n$. For $n = 5$: $4^5 = 1$ and $8^5 = 8^4 \cdot 8 = 32 = 10$, so we get $8 + 30 = 38 = 5$, and indeed $F_5 = 5$.
:::
