---
id: dev.ana.exchange.double-sum.coins-and-debts
title: May one add infinitely many numbers in any order?
status: draft
commission: the reading "any-order-of-adding" of the inquiry "exchange" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.exchange.double-sum.coins-and-debts/checks/
mathematics: dev.ana.exchange.double-sum.coins-and-debts/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

A table has endlessly many rows and endlessly many columns. In row $1$ and column $1$ lies a coin, in row $2$ and column $2$ another one, and so on down the diagonal. Directly to the right of each coin lies [a debt of one coin][^table].

[^table]: ![table]
  The upper left corner of the table. Green a coin, red a debt. The other places are empty.

You inherit the table. What is it worth?

Your sister adds it up by rows. In every row there is one coin and one debt, so every row is worth nothing. All together: nothing.

Your brother adds it up by columns. In the second column there is a coin, and the debt of the first row. That makes nothing, and it is the same in all later columns. But in the first column there is a coin and no debt. All together: one coin.

:::write guess line
Who is right? And where is the coin that your brother has and your sister has not? Guess in one line.
:::

## Where the coin is

Both have to stop somewhere if they really want to count. So let us give each of them a finite piece of the table, the first $m$ rows and the first $n$ columns.

:::pause
What is this piece worth? Try a square, then a piece that is wider than it is high.
+++
In a square with $n$ rows and $n$ columns lie $n$ coins. The debts of the first $n - 1$ rows lie in it too, but the last one lies just outside. So it is worth $1$. Give the square more rows, and nothing changes, because the new rows are empty as far as we see them. But give the square one more column instead. Then the last debt comes in, and the piece is worth $0$. All further columns are empty in these $n$ rows.
:::

::live ana-exchange/piece

So the first $m$ rows and the first $n$ columns are worth $1$ if $m \ge n$, and $0$ if $n > m$. Your sister first lets the width go to infinity, for each height. As soon as the piece is wider than high, it stays worth $0$. Your brother first lets the height go to infinity, for each width. As soon as the piece is at least as high as wide, it stays worth $1$. In such a piece one coin has no partner in its row, the one in the last column. Its debt lies just outside, directly at the border. And for every other width it is another coin and another debt.

We have met this before. [In an endless table with two limits][^syrup], too, the two orders brought two different numbers to the corner. Let $P_{mn}$ be the worth of the piece with $m$ rows and $n$ columns. To add the rows first means to let $n$ go to infinity while $m$ stands still, and to let $m$ go to infinity afterwards. To add the columns first means to do it the other way round. So whoever changes from one to the other exchanges two limits.

[^syrup]: [Syrup and water](/read/dev.ana.exchange.limits.syrup-and-water), in amounts that grow. There the two orders agreed if the entries went to a limit along each row and along each column, and along the rows at one pace, for all rows at once. Here the worth goes to $0$ for each height if the width grows, but not at one pace: each square is still worth $1$.

:::atom ana.exchange.false-double-sum | Rows first or columns first?
Let all rows of a table of real numbers have a sum, and all columns, and let the sum of the row sums and the sum of the column sums exist. Then the two are equal.
:::

So this is false, although every single sum in it is harmless.

:::write any-two proof | Any two answers
1. Your sister wants to find $5$ and your brother $-3$. Build a table for them.
2. Add to the table of coins and debts its mirror image, in which rows and columns are exchanged. What do your sister and your brother find now? And is there an order, in which every place has its turn exactly once, that does not come to this number?
+++ hint
Multiply all the entries of the table by one number. How much does this change for your sister?
+++
1. Put $-8$ in the place of every coin, and $8$ in the place of every debt. Your sister finds $0$ and your brother $-8$. Then add $5$ to the entry in row $1$ and column $1$. Now she finds $5$, and he finds $-3$. For any two numbers $R$ and $C$ take the table of coins and debts times $C - R$, and add $R$ in the first place.
2. The new table has a $2$ in each place of the diagonal, a $-1$ in each place directly beside the diagonal, and $0$ everywhere else. The first row is worth $2 - 1 = 1$, and every other one $-1 + 2 - 1 = 0$. So your sister finds $1$, and your brother finds the same, because the table is its own mirror image. But somebody else makes three lists: one of the places with a $2$, one of the places with a $-1$, and one of the empty places. In each list the places stand in the order of $j + k$, and for the same $j + k$ in the order of $j$. Then they always take the next two from the first list, the next one from the second and the next one from the third. So every place has its turn exactly once. After $4i$ steps the sum is $3i$, and later it is never less. So the sums pass every bound. That your sister and your brother agree is not enough for all the others.
:::

## A finite part that holds nearly everything

What went wrong? Not that there are debts, but that the coins alone pass every bound, and the sizes of the debts alone too. However large the finite piece is that you have counted, outside of it one still finds finitely many coins with a total as large as one likes, and finitely many debts just as large.

So let us ask for more: the coins together shall stay below a bound, and the sizes of the debts together too. Forget the signs for a moment and add only the *sizes* of the entries, without order, just finitely many of them at a time. Suppose that there is a bound $M$ which these sums never pass, whatever finite set of places one takes.

:::pause
Let $\varepsilon > 0$. Then there is a finite set $F_0$ of places outside of which hardly anything lies: whatever finitely many places one takes outside of $F_0$, their sizes add up to less than $\varepsilon$. Why?
+++
Let $B$ be the least upper bound of all these finite sums. There is a finite set $F_0$ whose sizes add up to more than $B - \varepsilon$, because $B - \varepsilon$ is no upper bound. If finitely many places outside of $F_0$ had $\varepsilon$ or more, they would together with $F_0$ have more than $B$.
:::

This is all we need. Let $\varepsilon > 0$, and let $F_0$ be such a part. If two people have counted finite parts, and both parts contain $F_0$, their results differ by less than $2\varepsilon$: each of them differs from what $F_0$ is worth by the sum of its other places, and the size of this sum is at most the sum of their sizes, so less than $\varepsilon$. How they came to their part does not matter.

- *Somebody goes through all the places in some order, each place once.* Sooner or later all places of $F_0$ have been visited. From then on any two of their results differ by less than $2\varepsilon$. There is such a moment for every $\varepsilon > 0$, so the results [settle][^settle] at a number $S$. And whatever finite part contains $F_0$, its worth is not further than $2\varepsilon$ from $S$, for it differs by less than $2\varepsilon$ from all late results. So a second person with another order comes to the same $S$.
- *Your sister.* In every row the sums of the first sizes grow and never pass $M$, so they have a limit. The row converges absolutely, and so it has a sum. Let her add up so many rows that all rows of $F_0$ are among them. Every wide enough piece of these rows contains $F_0$, so its worth is not further than $2\varepsilon$ from $S$. If the width goes to infinity, this remains true. So from some row on her result is never further than $2\varepsilon$ from $S$. (And her second sum converges absolutely, too. Take finitely many rows, and in each only the first $K$ entries. The sizes of these short row sums add up to at most $M$. This remains true if $K$ goes to infinity.)
- *Your brother* does the same with columns.

[^settle]: They form a Cauchy sequence, and [the line has no gaps](/read/dev.ana.line.equivalent-forms.six-promises). The same proof holds for vectors with a length in the place of a size, if every Cauchy sequence of these vectors [has a limit among them](/read/dev.ana.near.nested.nowhere-to-meet).

:::atom ana.exchange.double-sum | One total
In a table of real numbers let the sums of the sizes of finitely many entries, taken from different places, have one common bound. Then all rows, all columns, the sum of the row sums and the sum of the column sums converge absolutely. Rows first, columns first, and every order in which one goes through all the places, each once, give the same total.
:::

::live ana-exchange/piece show=less

For one row alone this is [what we know about the head start][^head]: if the sizes have a finite sum, no order can change the value. But to add the rows first is not one order of all the places, because already the first row has no end.

[^head]: [May the terms of an infinite sum be moved?](/read/dev.ana.series.rearrangement.the-head-start) There a friend was always given two payments before giving one back, and ended with half as much again.

And how does one find the bound? It is enough to add up the sizes in *one* way that is convenient. If one order comes to every place, then any finitely many places have had their turn at some moment, so their sizes add up to at most the total of this order. And for rows or columns there is a test:

*If no entry of a table is negative, rows first and columns first give the same finite number, or neither gives a finite number. So take the sizes first.* If they give a finite total rows first, then the entries themselves have one total in every order.

:::pause
Why? Let no entry be negative, and let rows first give the finite number $R$.
+++
Finitely many places lie in finitely many rows, and in each row they are worth at most as much as the whole row. So together they are worth at most $R$. This is the common bound, and the theorem gives the same number columns first. If columns first is finite, the same argument with rows and columns exchanged shows that rows first is finite too. For the second part take the sizes as the table. Their finite sums are at most $R$, and this is the bound that the theorem asks for.
:::

::drills total

## Turned over on purpose

If the order does not matter, one can choose it. This is a very good way to calculate.

You throw a fair coin until it shows heads for the first time. Whatever has come before, the next throw shows heads with the chance $\frac12$. For every throw you pay one euro. How much do you pay on average? You pay $n$ euros if the first $n - 1$ throws show tails and the next one heads, and the chance of this is $\frac1{2^n}$. So the average is

$$\frac12 + \frac24 + \frac38 + \frac4{16} + \frac5{32} + \cdots$$

Write the term $\frac n{2^n}$ as a row: the number $\frac1{2^n}$ in the first $n$ places, and $0$ in all the others. [This gives a staircase][^stairs].

[^stairs]: ![stairs]
  In row $n$ the number $\frac1{2^n}$ stands in the first $n$ places. The empty places are $0$. Green is the first column.

:::pause
Add it up by columns. What does a column mean for the person who throws?
+++
In the first column stands $\frac12 + \frac14 + \frac18 + \cdots = 1$, in the second $\frac14 + \frac18 + \cdots = \frac12$, in the third $\frac18 + \frac1{16} + \cdots = \frac14$, and so on. Together $1 + \frac12 + \frac14 + \cdots = 2$. You pay two euros on average.

The first column is the first euro, which is always paid. The second column is the second euro. It is paid exactly if the first throw does not show heads, and the chance of this is $\frac12$. So by rows one asks how long the game lasts, and by columns one asks for each throw whether it takes place at all.
:::

No entry is negative, so the turn was allowed. (That the chances $\frac1{2^n}$ add up to $1$ says that the game ends, except with the chance $0$.) [For finite tables][^count] one does the same all the time.

[^count]: [What does one learn by counting the same thing twice?](/read/dev.comb.tally.double-count.two-ways)

::drills turn

::live ana-exchange/staircase

## The coin that walks away

An infinite sum can also stand *under* a limit. This is a second exchange. Look at the rows of this table: in row $n$ there is one coin, at place $n$. Each row is worth one coin. Now go down in any column. Sooner or later there are only empty places. So every column has the limit $0$, and the row of these limits is empty and worth nothing.

:::atom ana.exchange.false-termwise-limit | A limit in every term
Let every row of a table without negative entries have a sum, and let the entries in every column have a limit. If these limits have a sum, then the row sums go to it.
:::

This is false too. The row sums are $1, 1, 1, \dots$, and the limits add up to $0$. The coin has not disappeared at any moment. It has walked away along the rows.

What would hold it? If the entries in every column have a limit, it is enough to have one ceiling for all rows. For every place $k$ let there be a number $M_k$ such that in *no* row the entry at the place $k$ is larger than $M_k$ in size, and let $M_1 + M_2 + M_3 + \cdots$ have a finite value. For the coin that walks away $M_k = 1$ is the lowest ceiling, and this has no finite sum.

With such a ceiling a finite part again holds nearly everything, and now for all rows at the same time. Choose $K$ so that $M_{K + 1} + M_{K + 2} + \cdots < \varepsilon$. *Keep $K$.* Then in every row the sizes behind the place $K$ add up to less than $\varepsilon$, and in the row of the limits too, because the limits lie under the ceiling as well. Up to it there are only $K$ places. For each of them there is a row from which on the entry differs from its limit by less than $\frac\varepsilon K$. From the latest of these rows on the sizes of the $K$ differences add up to less than $\varepsilon$. So the row sum differs by less than $3\varepsilon$ from the sum of the limits, and $3\varepsilon$ is as small as we like.

:::atom ana.exchange.termwise-limit | A limit under a ceiling
Let $a_{nk}$ be real or complex numbers. For all $n$ and $k$ let $|a_{nk}| \le M_k$, and let $M_1 + M_2 + M_3 + \cdots$ have a finite value. For every $k$ let $a_{nk}$ go to $a_k$ if $n$ grows. Then the sum of the $a_k$ converges absolutely, and
$$\lim_{n \to \infty}\ \sum_{k = 1}^\infty a_{nk} = \sum_{k = 1}^\infty a_k .$$
:::

So we can settle a debt of our own. [A generous bank][^bank] pays the interest $x$ in $n$ parts. One coin becomes $\left(1 + \frac xn\right)^n$. Multiplied out, this is a sum of heaps, and the heap number $k$ is $\binom nk\frac{x^k}{n^k}$, for $k = 0, 1, \dots, n$. (For negative $x$ think of the formula, and not of a bank.)

[^bank]: [What is $e$?](/read/dev.ana.series.e.the-generous-bank) There we could do it by hand for $x = 1$, because no heap was negative, none was larger than $\frac1{k!}$, and each went to $\frac1{k!}$ if $n$ grows.

:::pause
Which ceiling is there for the heaps, if $x$ is any real number? And what follows?
+++
Keep $x$, and let $n \ge 1$. For $0 \le k \le n$ the number $\binom nk\frac1{n^k}$ is $\frac1{k!}$ times the product of $\frac nn, \frac{n - 1}n, \dots, \frac{n - k + 1}n$. These are $k$ factors, and for $k = 0$ there are none and the product is $1$. Each factor lies between $0$ and $1$. (For $k > n$ there is no heap, and we put $0$ in its place.) So $M_k = \frac{|x|^k}{k!}$ is a ceiling for all $n$. It has a finite sum. For $M_{k + 1} = \frac{|x|}{k + 1} M_k$, so from $k + 1 \ge 2|x|$ on each term is at most half of the one before. And for a fixed $k$ each of the $k$ factors goes to $1$ if $n$ grows. So every heap goes to $\frac{x^k}{k!}$, and by the theorem, with the places counted from $0$,
$$\left(1 + \frac xn\right)^n \longrightarrow\ 1 + x + \frac{x^2}{2!} + \frac{x^3}{3!} + \cdots$$
for every real number $x$. (For [complex numbers](/atom/ana.exchange.eg-exponential) nothing in this changes, if one takes their sizes.)
:::

::live ana-exchange/heaps

## A ceiling for functions

In the last section $n$ was the number of a row. But for what is missing behind the place $K$, nobody has used that it was a number. Take a point $x$ in its place. Then a row is an infinite sum of functions at the point $x$, and the ceiling says: $|f_k(x)| \le M_k$ for *all* points $x$, and the $M_k$ have a finite sum. For $\varepsilon > 0$ choose $K$ with $M_{K + 1} + M_{K + 2} + \cdots < \varepsilon$ for these numbers. What is missing behind the place $K$, or behind any later place, then has a size of less than $\varepsilon$ everywhere at once.

:::atom ana.exchange.majorant | A ceiling for functions
Let $f_1, f_2, f_3, \dots$ be functions on a set $D$, with real or complex values and with $|f_k(x)| \le M_k$ for all $k$ and all $x$ in $D$, and let $M_1 + M_2 + \cdots$ have a finite value. Then $f_1 + f_2 + f_3 + \cdots$ converges uniformly on $D$: for every $\varepsilon > 0$ there is one $K$ such that for all $n \ge K$ and all $x$ in $D$ the first $n$ terms give the sum with an error of less than $\varepsilon$. If $D$ is a metric space and all $f_k$ are continuous, the sum is continuous too.
:::

The last sentence holds because the finite sums are continuous, and [a uniform limit of continuous functions is continuous](/read/dev.ana.exchange.limits.syrup-and-water).

With this one can build strange things. Let $s(x)$ be the distance from $x$ to the nearest whole number, where $0, -1, -2, \dots$ count as well. Its graph is a zigzag. Make it twice as fine and half as high, again and again, and [put everything on top of each other][^takagi]:

$$T(x) = s(x) + \frac{s(2x)}2 + \frac{s(4x)}4 + \frac{s(8x)}8 + \cdots$$

[^takagi]: ![takagi]
  The sums of the first one, two and three terms, and as a strong line the sum of ten, for $x$ from $0$ to $1$.

The function $s$ is continuous, for if $x$ moves by $h$, its distance from the nearest whole number changes by at most $|h|$: if $z$ is nearest to $x$, then $s(x + h) \le |x + h - z| \le s(x) + |h|$, and the same holds with the two points exchanged. The term with $2^kx$ is never larger than $\frac1{2^k} \cdot \frac12$, and these numbers have a finite sum. So $T$ is continuous. But the term with $2^kx$ makes new corners in the sum, at the odd multiples of $\frac1{2^{k + 1}}$, and these lie closer and closer together. (Old corners can vanish in the sum.) That is not yet a proof, but in fact [$T$ has a finite slope at no point at all](/atom/ana.deriv.nowhere). One sees it with shorter and shorter chords. A ceiling keeps the *heights* together. For the slopes it promises nothing.

::proofs nearly-everything

::drills ceiling

:::recall guess
Both have added correctly, and still the table has no worth on which all agree. For each height your sister's pieces become wider than high sooner or later, and then they stay worth $0$. For each width your brother's pieces become at least as high as wide, and then they stay worth $1$. In the last column one coin is left without a partner in its row, because its debt lies just outside, directly at the border. And whoever goes from place to place, to each place once, comes to no number at all, for again and again there is a coin or a debt, and the sum moves by $1$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To change from rows first to columns first means to exchange two limits. It can change the result.
- If the sizes of finitely many entries, added up, never pass a common bound, there is one total: by rows, by columns, and in every order in which each place has its turn exactly once.
- If no entry is negative, rows first and columns first give the same finite number, or neither gives one. So try it with the sizes first.
- A sum is often easy the other way round.
- If every term has a limit, and one ceiling with a finite sum lies over all rows, the limit may be taken in every term.
- Behind the three theorems with a bound stands one thought: a finite part holds nearly everything, for all orders, all rows, or all points at once.
:::

## Problems

:::write all-powers proof | All the powers
For a whole number $s \ge 2$ let $\zeta(s) = 1 + \frac1{2^s} + \frac1{3^s} + \frac1{4^s} + \cdots$

1. Find the exact value of $(\zeta(2) - 1) + (\zeta(3) - 1) + (\zeta(4) - 1) + \cdots$
2. Find the exact value of $(\zeta(2) - 1) - (\zeta(3) - 1) + (\zeta(4) - 1) - \cdots$
3. Why is the exchange allowed in the second part?
+++ hint
Write $\zeta(s) - 1$ as a row. Every column is then a geometric sum.
+++
1. In row $s$ and column $n$ write $\frac1{n^s}$, for $s = 2, 3, \dots$ and $n = 2, 3, \dots$ No entry is negative. The column $n$ has the sum $\frac1{n^2} \cdot \frac1{1 - \frac1n} = \frac1{n(n - 1)} = \frac1{n - 1} - \frac1n$. In the sum for $n = 2, \dots, N$ everything cancels but $1 - \frac1N$. So the value is $1$. (That each $\zeta(s)$ is finite is seen here too, since $\frac1{n^s} \le \frac1{n(n - 1)}$.)
2. Now the entry gets the sign $(-1)^s$. The column $n$ has the sum $\frac1{n^2} \cdot \frac1{1 + \frac1n} = \frac1{n(n + 1)} = \frac1n - \frac1{n + 1}$. For $n = 2, \dots, N$ this gives $\frac12 - \frac1{N + 1}$, so the value is $\frac12$.
3. The sizes are the entries of the first part, and their total is $1$. This is a common bound.
:::

:::write mirror proof | A table and its mirror image
In a table of real numbers, with rows and columns numbered $1, 2, 3, \dots$, let always $a_{jk} = -a_{kj}$: if one exchanges rows and columns, every entry changes its sign. So on the diagonal there are zeros, since $2a_{jj} = 0$.

1. Your sister adds the rows first and finds a number $R$. What does your brother find?
2. What do you know about $R$ if the sizes of finitely many entries, added up, never pass a common bound?
3. For $j \ne k$ let $a_{jk} = \frac1{j^2 - k^2}$. Show that the row $j$ has the sum $-\frac3{4j^2}$. What do your sister and your brother find, and what does this say about the sums of finitely many sizes?
+++ hint
$\frac1{k^2 - j^2} = \frac1{2j}\left(\frac1{k - j} - \frac1{k + j}\right)$. Add this for $k = 1, \dots, N$ without $k = j$, for a large $N$.
+++
1. The column $k$ has the entries $a_{jk} = -a_{kj}$, so its sum is minus the sum of the row $k$. So he finds $-R$.
2. Then the two totals agree. So $R = -R$, that is $2R = 0$, and $R = 0$.
3. Let $N > 2j$. (For $j = 1$ the first bracket in the next sentence is $0$.) The sum of all $\frac1{k - j}$ for $k = 1, \dots, N$ without $k = j$ is $-\left(1 + \frac12 + \cdots + \frac1{j - 1}\right) + \left(1 + \frac12 + \cdots + \frac1{N - j}\right)$. The sum of all $\frac1{k + j}$ for the same $k$ is $\frac1{j + 1} + \cdots + \frac1{N + j}$, without $\frac1{2j}$. In the difference remain $\frac1j + \frac1{2j}$ and, with a minus, the $2j$ terms from $\frac1{N - j + 1}$ to $\frac1{N + j}$. Their number stays the same, and each goes to $0$ if $N$ grows. So the sum of all $\frac1{k^2 - j^2}$ with $k \ne j$ is $\frac1{2j} \cdot \frac3{2j} = \frac3{4j^2}$, and with the other sign we have the row. The sum $1 + \frac14 + \frac19 + \cdots$ is finite, because $\frac1{j^2} \le \frac1{j - 1} - \frac1j$ for $j \ge 2$. Hence $R = -\frac34\left(1 + \frac14 + \frac19 + \cdots\right)$, and this is not $0$. Your brother finds $-R$, another number. So the sums of finitely many sizes have no common bound. And yet the entries become small in every direction: off the diagonal the size is $\frac1{|j - k|(j + k)} \le \frac1{j + k}$.
:::
