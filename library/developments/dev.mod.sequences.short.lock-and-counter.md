---
id: dev.mod.sequences.short.lock-and-counter
title: How much do the two ends of a short sequence tell about the middle?
status: draft
commission: the reading "two-ends-and-a-middle" of the inquiry "sequences" in docs/proposals/levels (lane algebra of docs/commissions/first-readings)
checks: dev.mod.sequences.short.lock-and-counter/checks/
mathematics: dev.mod.sequences.short.lock-and-counter/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

On the table there are two small machines. Each shows two digits.

The first is a *lock* with two wheels. Each wheel has the digits $0$ to $9$, and each can be turned alone. The second is a *counter*. It counts $00, 01, 02, \dots, 09, 10, 11, \dots$, and after $99$ comes $00$.

One can add positions on both machines. On the lock one adds each wheel for itself: $07 + 05 = 02$. On the counter one adds as at school: $07 + 05 = 12$.

[Cover the left digit][^cover]. Now the two machines cannot be told apart. The right digit is added modulo $10$ on both. Or look only at the positions with right digit $0$. These are $00, 10, 20, \dots, 90$, and they too are added in the same way on both.

[^cover]: ![cover]
  Left the lock, right the counter. The same two parts, added in two ways.

:::write guess line
So both groups are built from the same two parts. Are they the same group, only with other names for the positions? Guess, and say how one could find out.
:::

## A part and its classes

Let $B$ be one of the two groups. Inside is the part $A$ of the ten positions with right digit $0$. If one looks only at the right digit, one puts positions that differ by an element of $A$ into one class. The classes form a group $C$ with ten elements.

:::atom mod.exact.sequence | Short exact sequences
A *short exact sequence* is an [exact sequence][^exact]
$$0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0 .$$
This says that $f$ is injective, that $g$ is surjective, and that $f(A) = \ker g$.
:::

[^exact]: A sequence of linear maps is *exact* at a place if what arrives there is exactly what the next map sends to $0$. The modules here may be commutative groups. [More about exactness](/read/dev.mod.sequences.ends.twice-on-four-hours).

For both machines $A = \mathbb{Z}/10$ and $C = \mathbb{Z}/10$. The map $f$ sends $a$ to the position with left digit $a$ and right digit $0$, and $g$ reads the right digit.

:::aloud
$f(A) = \ker g$ | the image of f is the kernel of g
$B/N$ | B modulo N
:::

This is not only an example. Whoever has a submodule $N$ of $B$ has a short exact sequence $0 \to N \to B \to B/N \to 0$. And up to the names of the elements there are no others.

:::atom mod.sequences.short | A submodule with its quotient, in other names
Let $0 \to A \xrightarrow{f} B \xrightarrow{g} C \to 0$ be a short exact sequence, and $N = f(A)$.

- $A$ is isomorphic to $N$ by $f$, and $C$ is isomorphic to $B/N$: the class of $b$ belongs to $g(b)$. (Two elements have the same class exactly if $g$ sends their difference to $0$.)
- If $A$ and $C$ are finite, then so is $B$, and $|B| = |A| \cdot |C|$.
- Let $a_1, \dots, a_m$ generate $A$, let $c_1, \dots, c_n$ generate $C$, and let $g(b_j) = c_j$. Then $f(a_1), \dots, f(a_m), b_1, \dots, b_n$ generate $B$.
:::

:::pause
Prove the formula for the sizes. How many elements of $B$ go to a given $c$?
+++
As $g$ is surjective, some $b$ goes to $c$. Another $b'$ goes to $c$ exactly when $b' - b$ is in $\ker g = f(A)$. So the elements over $c$ are the $b + f(a)$ with $a$ in $A$, and these are $|A|$ different ones, since $f$ is injective. There are $|C|$ elements $c$.
:::

:::pause
Prove the third claim. Let $b$ be any element of $B$. How do you write it with the named elements?
+++
Write $g(b) = r_1 c_1 + \dots + r_n c_n$. Then $b - r_1 b_1 - \dots - r_n b_n$ is sent to $0$. So it is $f(a)$ for some $a$, and $a$ is a combination of $a_1, \dots, a_m$. Notice the order: *first repair what one sees on the right. What is left over then comes from the left.*
:::

::drills short

## Where the ends are blind

So the ends know the size of the middle, if they are finite. From generators of the ends one gets generators of the middle. But do the ends know the group?

:::recall guess
On the lock, ten equal steps lead from any position back to the same position, whatever the step is, for on each wheel one adds the same digit ten times. On the counter ten steps of $01$ lead from $00$ only to $10$. It takes a hundred of them to come back. So the two groups are not isomorphic.
:::

:::atom mod.sequences.false-ends | Too much to hope for
*"If two short exact sequences have the same ends $A$ and $C$, then the modules in the middle are isomorphic."*

It is false already for four elements. $\mathbb{Z}/4$ and $\mathbb{Z}/2 \oplus \mathbb{Z}/2$ both contain a part with two elements and have two classes modulo it. In the second group $b + b = 0$ for all $b$, in the first $1 + 1 \neq 0$.
:::

Here $A \oplus C$ is the module of all pairs $(a, c)$, added in each component. The lock is $\mathbb{Z}/10 \oplus \mathbb{Z}/10$.

What exactly do the ends not tell? Every position of the counter is known from its two digits. In general choose one element of $B$ over each $c$, that is, one that $g$ sends to $c$. Then every element of $B$ is a chosen one plus some $f(a)$, and in only one way. So as a *set* the middle is always the set of the pairs. The secret is in the addition. Take the positions $07$ and $05$, one over $7$ and one over $5$. The sum of the right digits is $2$. The counter could answer $02$, but it answers $12$. The difference is $10$, which comes from $A$. At school this was called *the carry*.

::live mod-seq/machines

:::pause
Find the same for $\mathbb{Z}/4$, with $A = \{0, 2\}$ and the remainders modulo $2$ as classes. Choose $0$ over the class of the even numbers and $1$ over the class of the odd ones. When is there a carry?
+++
$1 + 1$ ought to be the chosen element of the even class, $0$. But it is $2$. In the three other cases there is no carry. In $\mathbb{Z}/2 \oplus \mathbb{Z}/2$ with $(0, 0)$ and $(0, 1)$ chosen there is never one.

With another choice the carry may change. But in $\mathbb{Z}/4$ no choice removes it. For $0 + 0$ one needs $0$ over the even class. Over the odd class one can choose only $1$ or $3$, and $1 + 1 = 3 + 3 = 2$, not $0$.
:::

So [carrying][^carry] is not a trick of the schoolbook. If no choice removes the carry, one cannot add in the middle as one adds pairs, whichever elements one has chosen.

[^carry]: ![carry]
  $\mathbb{Z}/4$ in two heaps over the two classes. Every arrow adds $1$. From $1$, below on the right, it leads into the other row.

::drills carry

## Long sequences are chains of short ones

Exact sequences can be longer. The map $x \mapsto 8x$ on the clock with twelve hours kills $0, 3, 6, 9$ and reaches $0, 4, 8$. With the kernel at the left and the classes modulo $\{0, 4, 8\}$ at the right we have

$$0 \to \mathbb{Z}/4 \xrightarrow{3} \mathbb{Z}/12 \xrightarrow{8} \mathbb{Z}/12 \to \mathbb{Z}/4 \to 0 ,$$

where the last map takes the remainder modulo $4$. [Cut it in the middle][^cut], at $Z = \{0, 4, 8\}$. What arrives there is what dies in the next step. So on the left of the cut one has $0 \to \mathbb{Z}/4 \to \mathbb{Z}/12 \to Z \to 0$, and on the right $0 \to Z \to \mathbb{Z}/12 \to \mathbb{Z}/4 \to 0$. Both are short and exact.

[^cut]: ![cut]
  One sequence with four modules, cut in two at $Z$.

:::pause
What do the two short sequences say about the sizes? Which number occurs in both, and what becomes of it?
+++
$12 = 4 \cdot 3$ and $12 = 3 \cdot 4$. The number $3 = |Z|$ occurs in both. In the long sequence it can no longer be seen: the product of the sizes at the first and the third place is $4 \cdot 12$, and at the second and the fourth place it is $12 \cdot 4$. The two are equal.
:::

:::atom mod.sequences.splice | Cut and join
Let $0 \to M_1 \to M_2 \to \dots \to M_n \to 0$ be exact, and let $Z_i$ be the kernel of the map that begins at $M_i$. Then $0 \to Z_i \to M_i \to Z_{i+1} \to 0$ is a short exact sequence for each $i < n$, with $Z_1 = 0$ and $Z_n = M_n$.

If all $M_i$ are finite, the product of the sizes at the odd places equals the product of the sizes at the even places.
:::

Conversely one can join two short sequences if the right end of the first is the left end of the second.

For vector spaces the same is true with dimensions, and with sums in place of products. For the sequence $0 \to \ker f \to V \to W \to W/f(V) \to 0$ of a linear map between spaces of finite dimension it gives a formula that you may know: $\dim V - \dim W = \dim \ker f - \dim W/f(V)$. *Each of the two numbers on the right may change with $f$, but their difference does not.*

::drills cut

::live mod-seq/between

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A short exact sequence is a submodule with its quotient, in other names.
- If the ends are finite, they tell the size of the middle. From generators of the ends one gets generators of the middle.
- In general the ends do not tell how one adds in the middle. What is missing is the carry.
- A long exact sequence can be cut into short ones, at the kernels.
- In an exact sequence of finite modules with zeros at both ends the sizes at the odd places and at the even places have the same product.
:::

:::write whole-proof proof | The sizes in a long sequence, from memory
Let $0 \to M_1 \xrightarrow{f_1} M_2 \xrightarrow{f_2} M_3 \xrightarrow{f_3} M_4 \to 0$ be an exact sequence of finite modules. Prove $|M_1| \cdot |M_3| = |M_2| \cdot |M_4|$. Do not use a formula for the sizes in short exact sequences without proving it.
+++ hint
Let $Z = \ker f_3$. Which maps lead onto $Z$, and what do they kill?
+++
First, for any linear map $f : M \to N$ with $M$ finite, $|M| = |\ker f| \cdot |f(M)|$. For if $f(b) = c$, then exactly the elements $b + k$ with $k$ in $\ker f$ go to $c$. So each element of $f(M)$ comes from exactly $|\ker f|$ elements.

Let $Z = \ker f_3$. By exactness $Z = f_2(M_2)$, and $\ker f_2 = f_1(M_1)$ has $|M_1|$ elements, since $f_1$ is injective. So $|M_2| = |M_1| \cdot |Z|$. The map $f_3$ is surjective, so $|M_3| = |Z| \cdot |M_4|$. Hence $|M_1| \cdot |M_3| = |M_1| \cdot |Z| \cdot |M_4| = |M_2| \cdot |M_4|$.
:::

## Problems

::problem x.mod.sequences.missing

:::write other-counters proof | Other counters
For two digits $x$ and $y$ let $c(x, y) = 1$ if $x + y \ge 10$, and $0$ otherwise. This is the carry at school.

1. Let $k$ be one of the numbers $0, 1, \dots, 9$. A machine shows two digits. If one adds, the right digits are added modulo $10$, and the left digits are added modulo $10$ together with $k \cdot c(x, y)$, where $x$ and $y$ are the right digits. Show that this addition is associative. (For $k = 0$ it is the lock, for $k = 1$ the counter.)
2. Show that one gets a commutative group $B_k$ and a short exact sequence $0 \to \mathbb{Z}/10 \to B_k \to \mathbb{Z}/10 \to 0$ for each $k$.
3. For which $k$ is there a position from which, by adding it again and again, one reaches all $100$ positions?
+++ hint
For the first part count how often one passes a multiple of $10$ when adding three digits.
+++ hint
For the third part add a position with right digit $u$ ten times to itself, beginning with $00$. What is the left digit then?
+++
1. The right digits are no problem. On the left one has to compare $c(x, y) + c(x + y, z)$ with $c(y, z) + c(x, y + z)$, where the sums inside are taken modulo $10$. Write the ordinary sum of the three digits as $x + y + z = 10 q + r$ with a digit $r$. On both sides each carry takes away one ten, and in the end $r$ is left. So both sides are equal to $q$.
2. The addition is commutative, since $c(x, y) = c(y, x)$. The position $00$ is neutral. The position with left digit $a$ and right digit $x$ has an inverse: take the right digit that makes the sum $0$ modulo $10$, and then the left digit can be chosen so that it fits. The map to the right digit respects addition and is surjective, and its kernel consists of the positions with right digit $0$. There no carry occurs, so the kernel is $\mathbb{Z}/10$.
3. For $k = 1, 3, 7, 9$. Take a position with left digit $a$ and right digit $u$, ten times. On the right one gets $0$. In all there are $u$ carries, for the ordinary sum of the right digits is $10u$. So on the left one gets $10a + ku$, that is, $ku$. If the position reaches everything, then $u$ must reach every right digit, so $u$ has no common factor with $10$. And one is over $0$ on the right only after $10, 20, \dots$ steps. So $ku$ must reach every left digit, and $ku$ has no common factor with $10$. Then $k$ has none either. Conversely, for such $k$ take $u = 1$, $a = 0$: after ten steps one is at the left digit $k$, and its multiples are all digits. So one reaches everything.
:::
