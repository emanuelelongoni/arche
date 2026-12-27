---
id: dev.comb.tally.exactly.what-overlaps
title: How does one count what overlaps?
status: draft
commission: the reading "how-count-overlaps" of the inquiry "counting-means" in docs/proposals/levels
checks: dev.comb.tally.exactly.what-overlaps/checks/
mathematics: dev.comb.tally.exactly.what-overlaps/mathematics.yaml
raised: 2026-12-27
mathematics-changed: no
assumes: []
---

Ten people leave their hats at the door. When they go home the light is out, and everybody takes a hat at random. How likely is it that *nobody* gets their own? (The likelihood, or *chance*, is the share of such cases among all cases, if all are equally likely.)

And now ten thousand people. It is much harder for each of them to find the right hat. But there are many more who may be lucky. So does it become more likely that nobody gets their own hat, or less?

:::write guess line
Ten thousand people instead of ten: is it more likely, less likely, or about as likely that nobody gets their own hat? Guess in one line, and say why.
:::

We could try to count the ways in which nobody is lucky. It is easy to say in how many ways Anna gets her hat, and in how many ways Anna and Boris get theirs. But these cases overlap, and there are very many of them. So first we have to learn to count what overlaps.

## What do the pairs know?

For two sets there is no difficulty. If one adds the sizes, the common elements are counted twice, so one subtracts them once:

$$|A \cup B| = |A| + |B| - |A \cap B| .$$

:::aloud
$A \cup B$ | A union B
$A \cap B$ | A intersection B
:::

Now take three sets with two elements each, and let any two of them have exactly one element in common. How many elements are there altogether? Draw each set as a line that joins its two points. Somebody draws a triangle and says *three*. Somebody else draws a star and says *four*. [Both are right][^lines].

[^lines]: ![lines]
  Three lines, and any two of them meet in one point.

So the sizes of the sets and of their pairs do not decide the size of the union. What do they miss? Let us add the three sizes and subtract the three common parts. This gives $6 - 3 = 3$. It is right for the triangle. In the star, look at the point in the middle. It was added three times and [subtracted three times][^weights]. It has not been counted at all.

[^weights]: ![weights]
  How often is an element counted? On the left after the three sizes are added, on the right after the three pairs are subtracted.

The remedy is to add once more what lies in all three sets:

$$\begin{aligned} |A \cup B \cup C| = {} & |A| + |B| + |C| \\ & - |A \cap B| - |A \cap C| - |B \cap C| \\ & + |A \cap B \cap C| . \end{aligned}$$

::drills pairs-and-triples

## Ask a single element

With four sets the correction will need a correction again. One could go on like this, but there is a better question. Do not ask how large the sets are. Ask *one element* how often it is counted.

Let $A_1, \dots, A_n$ be parts of a finite set $X$. For a set $I$ of indices let $A_I$ consist of the elements that lie in *all* the $A_i$ with $i$ in $I$. So $A_{\lbrace 1, 3 \rbrace} = A_1 \cap A_3$. For the empty set $I$ there is no condition, and $A_\varnothing = X$. Add the sizes for all $I$ with $j$ indices, and call the sum $S_j$:

$$S_0 = |X| , \quad S_1 = |A_1| + \dots + |A_n| ,$$

then $S_2$ is the sum over all pairs, and so on. For $j > n$ there are no such $I$, and $S_j = 0$.

How often is an element $x$ counted in $S_j$? This is a question about [a table](/read/dev.comb.tally.double-count.two-ways): the rows are the elements, the columns are the sets $I$, and a mark says that $x$ lies in $A_I$. Let $D$ be the set of the indices $i$ with $x \in A_i$, and let it have $d$ elements. Then the marks in the row of $x$ are the parts $I$ of $D$. So $x$ is counted $\binom dj$ times in $S_j$, and in the alternating sum $S_0 - S_1 + S_2 - \cdots$ it is counted

$$1 - d + \binom d2 - \binom d3 + \cdots \pm \binom dd$$

times. This is the number of parts of $D$ with an even number of elements, minus the number of those with an odd number.

:::atom comb.count.even-odd | As many even subsets as odd ones
Let $D$ be a finite set that is not empty. It has as many subsets with an even number of elements as with an odd number.
:::

Choose an element $c$ of $D$, once and for all. It is our *switch*. Take any subset. If $c$ is not in it, put it in. If $c$ is in it, take it out. [This changes even into odd and odd into even][^switch], and if one does it twice, nothing has changed. So the even subsets are matched with the odd ones.

[^switch]: ![switch]
  The subsets of $\lbrace a, b, c \rbrace$, with the switch $c$; $ac$ stands for $\lbrace a, c \rbrace$. The dark ones have an even number of elements.

So an element that lies in at least one of the sets is counted $0$ times in the end. And an element that lies in none? For it $D$ is empty. It has only one subset, there is nothing to switch, and it is counted once.

:::atom comb.count.inclusion-exclusion | Inclusion and exclusion
Let $X$ be a finite set with subsets $A_1, \dots, A_n$. The number of elements of $X$ that lie in *none* of these sets is

$$S_0 - S_1 + S_2 - \cdots + (-1)^n S_n .$$
:::

:::pause
We wanted the size of a union, and got the number of elements outside. How do you get the formula for three sets back?
+++
Take for $X$ the union itself. Then nothing lies outside, and $0 = S_0 - S_1 + S_2 - S_3$. Since $S_0 = |X|$, the size of the union is $S_1 - S_2 + S_3$. The same works for any number of sets.
:::

::drills one-element

:::note
*If you know linear algebra.* For two subspaces of finite dimension $\dim(U + V) = \dim U + \dim V - \dim(U \cap V)$, just as for sets. For three subspaces the formula is [false](/atom/lin.dimension.false-three-subspaces.witness). Look at three different lines through $0$ in a plane. What a set $C$ shares with $A \cup B$ is made up of what it shares with $A$ and with $B$. But the third line lies in the sum of the first two, and it meets each of them only in $0$.
:::

## Stopping early

With twenty sets there are $2^{20}$ sets of indices, more than a million. Suppose that one is tired after the pairs. Was the work for nothing?

Ask the single element again, and use the switch again. But now let only the subsets with at most $r$ elements take part. Some of them lose their partner. [Who is left alone?][^cut] Exactly those subsets that have $r$ elements and do not contain $c$. Their partner would have $r + 1$ elements. All of them have the same sign, $+$ if $r$ is even and $-$ if $r$ is odd.

[^cut]: ![cut]
  The subsets of a set with four elements, by size: on the left those with $c$, on the right those without. If one stops after size $2$, at the red line, the lines below it join the partners that remain. The three dark subsets are left alone.

So an element that should be counted $0$ times is counted too often, or not at all, if one stops at an even place. If one stops at an odd place it is counted a negative number of times, or not at all. The elements outside are counted once in any case. *So if one errs, one knows on which side.*

::live comb-tally/venn

One can also ask for more than the elements outside. How many elements lie in exactly one of the sets, or in exactly $m$ of them?

:::atom comb.tally.exactly | Exactly so many, and when one stops early
Let $A_1, \dots, A_n$ be subsets of a finite set $X$, and let $E_m$ be the number of elements that lie in exactly $m$ of them.

**(Exactly.)** For $0 \le m \le n$

$$E_m = \sum_{j=m}^n (-1)^{j-m} \binom jm S_j .$$

**(Stopping early.)** For even $r$

$$E_0 \le S_0 - S_1 + S_2 - \cdots + S_r ,$$

and for odd $r$

$$E_0 \ge S_0 - S_1 + S_2 - \cdots - S_r .$$
:::

The second part we have just seen. For the first, let again $D$ be the set of the $d$ indices that belong to $x$. In $\binom jm S_j$ the element $x$ is counted once for each pair $(M, J)$ in which $M$ is a part of $J$ and $J$ a part of $D$, where $M$ has $m$ elements and $J$ has $j$. Keep $M$ fixed, and let $J$ change. If $D$ has an element outside $M$, use it as a switch for $J$. Then $J$ still contains $M$, and the signs cancel. This fails only if $M = D$. Then $d = m$, there is only one pair, and it has the sign $+$. So the elements that lie in exactly $m$ of the sets are counted once, and the others $0$ times.

These are three theorems, and [one switch proves them all][^three].

[^three]: Everything cancels, and $D = \varnothing$ is left: the elements outside. We switch only up to the size $r$, and subsets with one and the same sign are left: the error. We switch only outside $M$, and $D = M$ is left: the elements in exactly $m$ sets.

::drills stopping

## Back to the hats

Let there be $n$ people, and let $X$ be the set of all ways to hand out the hats. There are $n!$, and they are equally likely. Let $A_i$ be the set of the ways in which the person $i$ gets their own hat.

Counting twice tells us something at once. Make a table with a row for each way and a column for each person, and mark who gets their own hat. In each column there are $(n - 1)!$ marks, for the others can take the remaining hats in any order. This makes $n \cdot (n-1)! = n!$ marks in $n!$ rows. *On average exactly one person gets their own hat*, whether there are ten people or ten thousand. This is a surprise, but it does not answer our question. An average of one can mean one person every night, or a hundred people on one night in a hundred.

Now the overlaps. If $k$ given people get their own hats, the others can take theirs in $(n - k)!$ ways. There are $\binom nk$ choices of the $k$ people. So

$$S_k = \binom nk (n - k)! = \frac{n!}{k!} .$$

Divide by the $n!$ possible ways. The number $n$ is gone, and $\frac1{k!}$ remains.

:::atom comb.count.derangements | When everybody has a wrong hat
Let $D_n$ be the number of ways to hand out $n$ hats to their $n$ owners so that nobody gets their own. Then

$$\frac{D_n}{n!} = 1 - 1 + \frac12 - \frac16 + \cdots + \frac{(-1)^n}{n!} .$$
:::

So this is what the number of people decides: *[where the sum stops][^settle]*, and nothing else. For ten people the chance is $0.36787946\ldots$ For ten thousand the sum goes on. But we know what happens if one stops early. Stop the long sum at $\frac1{10!}$, and one is not too low. Go one term further, and one is not too high. The first of these sums is the chance for ten people. So the two chances differ by at most $\frac1{11!}$, and this is less than $\frac1{39\,000\,000}$.

[^settle]: ![settle]
  The chance that nobody gets their own hat, for $1$ to $8$ people, above a line at $0$. The red line lies at $\frac1e$, of which more in a moment.

:::recall guess
This was your guess. More people means a smaller chance for each of them, and more of them who may be lucky. Which of the two wins?
:::

It is almost a draw. With ten thousand people the chance is a little smaller, but only by about $0.00000002$. The number to which the sums settle down is $\frac1e$, where $e = 2.718\ldots$ is known from growth and interest. Why it appears here is a question for analysis.

:::note
*If you know groups.* A way to hand out the hats is a permutation, and a person with their own hat is a fixed point. That there is one fixed point on average holds for every finite group that can move each point to each other point. This is the simplest case of [counting orbits by fixed points](/read/dev.grp.actions.burnside.counting-orbits).
:::

::drills hats

::live comb-tally/hats

:::write whole-proof proof | Inclusion and exclusion, from memory
Let $A_1, \dots, A_n$ be subsets of a finite set $X$. For a set $I$ of indices let $A_I$ be the set of the elements that lie in all $A_i$ with $i \in I$, and $A_\varnothing = X$. Prove that the number of elements that lie in none of the $A_i$ is the sum of all $|A_I|$, taken with the sign $+$ if $I$ has an even number of elements and $-$ if it has an odd number.
+++ hint
Do not look at the sets. How often does a single element $x$ contribute, and with which signs?
+++ hint
The sets $I$ with $x \in A_I$ are the subsets of a certain set $D$. How can you match its even subsets with its odd ones?
+++
Both sides are sums over the elements of $X$, so look at one element $x$. Let $D$ be the set of the indices $i$ with $x \in A_i$. Then $x \in A_I$ exactly if $I \subseteq D$. So on the right $x$ contributes the number of even subsets of $D$ minus the number of its odd subsets. (Even and odd refer to the number of elements.)

If $x$ lies in at least one of the sets, then $D$ is not empty. Choose $c$ in $D$. Send a subset $I$ to $I \cup \lbrace c \rbrace$ if $c \notin I$, and to $I$ without $c$ if $c \in I$. This changes the number of elements by one, and done twice it changes nothing. So it matches the even subsets with the odd ones, and $x$ contributes $0$.

If $x$ lies in none of the sets, then $D = \varnothing$ has only the subset $\varnothing$, which is even, and $x$ contributes $1$. So the sum is the number of the elements that lie in none of the sets.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To check a formula for the size of a set, ask how often a single element is counted.
- If things cancel, look for the matching that cancels them. A switch often does it.
- When the matching does not reach everything, the rest is the answer, or the error.
- Conditions that are hard to fulfil all at once may be easy to break together. Then count what is *not* wanted, and take overlaps into account.
- An unfinished sum can still be worth something, if one knows on which side it errs.
- An average does not say how often a thing happens.
:::

## Problems

:::write primes proof | Primes, without finding one
How many of the numbers $1, 2, \dots, 120$ can be divided by none of $2, 3, 5, 7$? Then find the number of primes up to $120$, without writing down a list of primes.
+++ hint
How many numbers up to $120$ can be divided by $2$, $3$ and $5$ at once?
+++ hint
If a number up to $120$ is a product of two numbers larger than $1$, how large can the smaller one be?
+++
For each of the four primes $p$ let $A_p$ be the set of the numbers up to $120$ that $p$ divides. A number can be divided by several different primes exactly if it can be divided by their product $q$, and there are $\frac{120}q$ such numbers, rounded down. So

$$\begin{aligned} S_1 &= 60 + 40 + 24 + 17 = 141 , \\ S_2 &= 20 + 12 + 8 + 8 + 5 + 3 = 56 , \\ S_3 &= 4 + 2 + 1 + 1 = 8 , \qquad S_4 = 0 . \end{aligned}$$

There are $120 - 141 + 56 - 8 + 0 = 27$ such numbers.

Let $k$ be a number from $2$ to $120$ that is not a prime. Then $k = ab$ with $1 < a \le b$, so $a^2 \le 120$ and $a \le 10$. Every number from $2$ to $10$ can be divided by $2$, $3$, $5$ or $7$, so $a$ can, and with it $k$. So the $27$ numbers are $1$ and the primes from $11$ on. Leave out the $1$ and add the four primes $2, 3, 5, 7$: there are $30$ primes up to $120$.
:::

:::write zero proof | Zero without calculation
Check that $4^2 - 4 \cdot 3^2 + 6 \cdot 2^2 - 4 \cdot 1^2 = 0$. Then show for all whole numbers $1 \le n < k$

$$\sum_{i=0}^k (-1)^i \binom ki (k - i)^n = 0 .$$

What does the sum give for $n = k$?
+++ hint
How many words with $n$ letters can be written if there are $k$ letters in the alphabet and $i$ of them are forbidden?
+++ hint
What is the number of words in which every letter of the alphabet occurs?
+++
$16 - 36 + 24 - 4 = 0$.

Let $X$ be the set of all words with $n$ letters over an alphabet with $k$ letters. Let $A_j$ be the set of the words in which the $j$-th letter of the alphabet does not occur. If $i$ given letters are forbidden, there are $(k - i)^n$ words left. So $S_i = \binom ki (k - i)^n$, and the sum is the number of words in which every letter occurs. A word with $n < k$ letters is too short for that. So the sum is $0$.

For $n = k$ every letter must occur exactly once. So the sum is $k!$, the number of orders of the $k$ letters.
:::

:::write no-common-factor proof | Sums that become a product
Let $n \ge 2$ be a whole number, and let $p_1, \dots, p_s$ be the different primes that divide it. Let $\varphi(n)$ be the number of $k$ in $1, \dots, n$ that have no common divisor with $n$ but $1$. Show that

$$\frac{\varphi(n)}n = \Bigl(1 - \frac1{p_1}\Bigr) \cdots \Bigl(1 - \frac1{p_s}\Bigr) .$$

In the problem on primes up to $120$ the number was $27$, but $120 \cdot \frac12 \cdot \frac23 \cdot \frac45 \cdot \frac67$ is not a whole number. What is different there?
+++ hint
A common divisor larger than $1$ can be divided by a prime. By which primes?
+++ hint
Multiply out the product on the right. Which terms do you get?
+++
A number $k$ has a common divisor larger than $1$ with $n$ exactly if one of the primes $p_i$ divides it. Let $A_i$ be the set of the numbers in $1, \dots, n$ that $p_i$ divides. For a set $I$ of indices let $q_I$ be the product of the $p_i$ with $i \in I$, and $q_\varnothing = 1$. Then $A_I$ consists of the multiples of $q_I$ in $1, \dots, n$. Since $q_I$ divides $n$, there are exactly $\frac n{q_I}$ of them. By inclusion and exclusion

$$\frac{\varphi(n)}n = \sum_I \frac{(-1)^{|I|}}{q_I} .$$

Multiply out the product on the right side of the claim. From each factor one takes either $1$ or $-\frac1{p_i}$. If $I$ is the set of the $i$ for which one takes the second, the term is $\frac{(-1)^{|I|}}{q_I}$. So the two sides agree.

The prime $7$ does not divide $120$. So the number of multiples of $7$ up to $120$ is not $\frac{120}7$ but this number rounded down, and the errors of the rounding stay in the sum. Their number grows quickly with the number of primes. This is one reason why this way of counting primes does not go far.
:::
