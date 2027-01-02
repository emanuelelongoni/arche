title: Forbidden primes
question: Why do two primes know about each other?
design: reciprocity
needs: remainders and how to calculate with them; primes; from the last chapters on the complex numbers and the corners of a regular polygon as powers of one of them
colour: #a3195b
form: chapters

# Forbidden primes
@ Which primes can divide a square minus five?

Take a whole number, square it, take away $5$, and split what is left into primes. For $4$ you get $11$, a prime. For $7$ you get $44 = 2 \cdot 2 \cdot 11$, for $9$ you get $76 = 2 \cdot 2 \cdot 19$, and for $18$ you get $319 = 11 \cdot 29$. Go on for a while, and collect the primes.

:::piece values
:::

:::try collect
Leave out $2$ and $5$. What do all the other primes have in common that divide a number $x^2 - 5$? Which primes never come?
+++ Ours
They end in $1$ or in $9$: $11, 19, 29, 31, 41, 59, 61, 71, 79, 89, \dots$ And all of these seem to come. A prime that ends in $3$ or in $7$ never seems to come, however far one goes.
:::

That is odd. The number $x^2 - 5$ may have a hundred digits, and you may choose $x$ as you like. Its factors are then primes that nobody has seen before. And still they seem to obey: no $3$ and no $7$ at the end. Who tells them?

First one can make sure that the search ends. If $p$ divides $x^2 - 5$, then it also divides $(x + p)^2 - 5$ and $(p - x)^2 - 5$. So for each prime $p$ it is enough to try the numbers $x$ from $0$ to $\frac{p-1}2$. For $p = 7$ these are $0, 1, 2, 3$, with the values $-5, -4, -1, 4$. None is divisible by $7$. So $7$ is forbidden for ever, and that much is proved. But there are infinitely many primes that end in $7$, and this way takes them one by one.

Let us give the question a short name. Let $p$ be a prime and $a$ a whole number. *$a$ is a square for $p$* if $p$ divides $x^2 - a$ for some whole number $x$. In other words, $a$ and some square leave the same remainder on division by $p$. So $5$ is a square for $11$, because $4^2 = 16$ leaves $5$. And $5$ is not a square for $7$.

## Turn it round

Now a small thing with large consequences. We asked for which primes $p$ the number $5$ is a square. Ask the other way round: for which primes $p$ is *$p$ a square for $5$*?

:::try turned
For which primes $p$, other than $2$ and $5$, does $5$ divide $y^2 - p$ for some $y$? Look at the last digit of $p$.
+++ A hint
Which remainders can $y^2$ leave on division by $5$?
+++ Ours
The squares $0, 1, 4, 9, 16$ leave the remainders $0, 1, 4, 4, 1$. So $p$ is a square for $5$ exactly if it leaves $1$ or $4$, for $p = 5$ is left out. These are the numbers that end in $1$, $6$, $4$ or $9$, and $p$ is odd. So the primes are those that end in $1$ or in $9$.
:::

These are the same primes. It took one line to find out for which $p$ the number $p$ is a square for $5$, because there are only five remainders to look at. For which $p$ the number $5$ is a square for $p$ seems to be a new question for each $p$. And the answers agree, as far as we have looked.

:::answer 0
$5$ is a square for $11$, and $11$ is a square for $5$. $5$ is not one for $7$, and $7$ is not one for $5$. The two calculations have nothing in common: one is about eleven remainders, the other about five. **Why do two primes know about each other?** A first guess, however wild.
:::

## Other numbers

:::try three
Now take $x^2 - 3$, and then $x^2 - 2$. Do the last digits still decide? If not, sort the primes by their remainders on division by something else, until the allowed and the forbidden ones stand in different columns.
+++ A hint
For $x^2 - 3$ the remainder on division by $3$ is not enough. Both $7$ and $13$ leave $1$, and $13$ divides $4^2 - 3$, but $7$ never comes.
+++ Ours
For $3$ one has to divide by $12$. The primes that come, besides $2$ and $3$, leave $1$ or $11$: they are $11, 13, 23, 37, 47, 59, 61, \dots$ The remainders $5$ and $7$ are forbidden.

For $2$ one has to divide by $8$. The primes that come, besides $2$, leave $1$ or $7$: they are $7, 17, 23, 31, 41, 47, \dots$ The remainders $3$ and $5$ are forbidden.

Each time the first remainder and the last one are allowed. And each time a few primes seem to decide for all.
:::

Turning round does not always give the same answer now. $13$ divides $4^2 - 3$, and $3$ divides $1^2 - 13$. But $11$ divides $5^2 - 3$, and $3$ divides none of the numbers $y^2 - 11$. One should look at more pairs.

# The table
@ Is it always so?

Here are the first odd primes, each against each. A dark field in the row $p$ and the column $q$ says that $q$ is a square for $p$.

:::piece table
:::

*Press a field, and look at the one that lies opposite it across the diagonal.*

:::try pattern
When do the two fields agree, and when not? Sort the primes in the other order, and say it in one sentence.
+++ A hint
Which primes have opposite answers with $3$? With $7$? Look at their remainders on division by $4$.
+++ Ours
The two fields agree if at least one of the two primes leaves $1$ on division by $4$. If both leave $3$, they are opposite: exactly one of the two is dark.
:::

This is a rule for all pairs of primes, seen in a small table. Leonhard Euler and Adrien-Marie Legendre both conjectured it. The first proof was found by Carl Friedrich Gauss. In his diary it stands under 8 April 1796, and in private he called it the *golden theorem*. He came back to it again and again, and left eight proofs. Today more than two hundred are known. Nobody collects two hundred proofs because of a doubt that it is true. One would like to know *why*.

Before we look for the reason, let us look at a single row.

## Half of them

:::try half
Let $p$ be an odd prime. Show that among the remainders $1, 2, \dots, p - 1$ exactly half are squares.
+++ A hint
When do $x^2$ and $y^2$ leave the same remainder?
+++ Ours
If $p$ divides $x^2 - y^2 = (x - y)(x + y)$, it divides one of the two factors, because it is a prime. So $x^2$ and $y^2$ leave the same remainder only if $y$ is $x$ or $-x$, as remainders. The two are different, because $p$ is odd and $x$ is not $0$. So the $p - 1$ remainders $x$ go in pairs to their squares, and there are $\frac{p-1}2$ squares.
:::

A square times a square is a square, for $x^2y^2 = (xy)^2$. And a square times a nonsquare is a nonsquare: if $b^2c = d^2$, then $c = \left(\frac db\right)^2$. We may divide by $b$, because each remainder of a prime, except $0$, has an inverse. What about two nonsquares?

:::try nonsquares
For whole numbers all is possible: $2 \cdot 3 = 6$ is no square, and $2 \cdot 8 = 16$ is one. Look for two nonsquares for $7$ whose product is a nonsquare. Then look for them for $11$. What do you find, and why?
+++ A hint
Multiply all remainders $1, \dots, p-1$ by one nonsquare $c$. Where do the squares go? How much room is left?
+++ Ours
There are none. Multiplication by a nonsquare $c$ sends different remainders to different ones. It sends the $\frac{p-1}2$ squares to nonsquares. There are only $\frac{p-1}2$ of these, so all places are taken. So the nonsquares must go to the squares.
:::

Write $+$ for a square and $-$ for a nonsquare. Then the last remarks say that these signs multiply like signs: plus times plus is plus, plus times minus is minus, and minus times minus is plus.

:::try everyprime
None of $2$, $3$, $6$ is a square, so $(x^2 - 2)(x^2 - 3)(x^2 - 6)$ is never $0$ for a whole number $x$. Show that nevertheless *every* prime divides one of its values.
+++ Ours
For $p = 2$ and $p = 3$ take $x = 0$. For every other prime look at the signs of $2$, $3$ and $6 = 2 \cdot 3$. If both $2$ and $3$ have the sign $-$, then $6$ has the sign $+$. So one of the three is a square for $p$, and $p$ divides $x^2 - 2$, $x^2 - 3$ or $x^2 - 6$ for some $x$.
:::

## There is only one

The next remark is short, and everything hangs on it.

:::try only
Let $p$ be an odd prime. Somebody gives a sign, $+$ or $-$, to each of the remainders $1, \dots, p-1$. You do not know how they do it. You only know that the signs multiply, that is, the sign of $ab$ is the sign of $a$ times the sign of $b$, and that at least one sign is $-$. Show that you know all the signs.
+++ A hint
What is the sign of $b \cdot b$?
+++ Another hint
Let $c$ be a remainder with the sign $-$. Every nonsquare is $c$ times something. Times what?
+++ Ours
The sign of $b^2$ is the square of a sign, so it is $+$. So all squares have the sign $+$. Let $c$ have the sign $-$. Then $c$ is a nonsquare. If $d$ is any nonsquare, then $\frac dc$ is a square, since a nonsquare times a nonsquare is one, and $\frac1c$ is a nonsquare with $c$. So $d$ is $c$ times a square, and has the sign $-$. So it is $+$ for the squares and $-$ for the nonsquares.
:::

:::law There is only one sign
For an odd prime $p$ there is only one way to give signs to the remainders $1, \dots, p-1$ so that they multiply and are not all $+$. The squares get $+$, and the nonsquares get $-$.
:::

So whoever meets signs that multiply, anywhere in mathematics, has met the squares, if the signs belong to the remainders of a prime and are not all plus. It does not matter where they come from. One need not even know what a square is.

Now we can look for the reason in a place where nobody has asked about squares.

# Shuffles
@ Where else do signs multiply?

Take $n$ cards with the numbers $0, 1, 2, \dots, n-1$ in a row, and bring them into another order. From the place of each card draw a string to its new place. Some strings cross. *Two strings cross exactly if the two cards change their order.*

:::try compose
Shuffle twice, and compare with the single shuffle that has the same effect. Show: if both shuffles have an odd number of crossings, then the whole has an even number. And in general?
+++ A hint
Look at one pair of cards. It may cross in the first shuffle, in the second, in both, or in neither. When has it changed its order at the end?
+++ Ours
A pair that crosses in both shuffles is in its old order at the end. A pair that crosses in exactly one of them has changed its order. So the crossings of the whole are the crossings of the first plus those of the second, less two for each pair that crosses twice. So the *parity* of the numbers adds up: even and even is even, odd and odd is even, even and odd is odd.
:::

Give a shuffle the sign $+$ if it has an even number of crossings, and $-$ if it has an odd number. Then the signs multiply. That is just what we want. Only the remainders are missing. How does a number shuffle cards?

It multiplies. Let $n$ be odd, and let $a$ be a whole number that has no prime factor in common with $n$. *The card $x$ goes to the place $ax$,* or rather to the remainder of $ax$ on division by $n$. No two cards get the same place: if $ax$ and $ay$ leave the same remainder, then $n$ divides $a(x - y)$, and so it divides $x - y$. So this is a shuffle. Its sign shall be called
$$s_n(a) .$$

:::piece shuffle
:::

If one multiplies first by $a$ and then by $b$, one has multiplied by $ab$. So $s_n(ab) = s_n(a)\,s_n(b)$. The signs of these shuffles multiply. In particular $s_n(b^2) = +$, for every $b$ that has no factor in common with $n$.

:::try compare
Take $n = 7$ in the piece, and go through $a = 1$ to $6$. Compare with the squares. Then do it for $n = 11$. What do you suspect, and what is left to show?
+++ Ours
For $7$ the signs are $+, +, -, +, -, -$, and the squares are $1, 2, 4$. For $11$ the sign is $+$ for $1, 3, 4, 5, 9$, and these are the squares. So for a prime $p$ the sign $s_p(a)$ seems to be the sign of the squares. By the law that there is only one sign, it is enough to show that *not all* these shuffles are even.
:::

## All differences at once

:::try differences
Let $p$ be an odd prime. The product of all differences $y - x$ with $0 \le x < y \le p - 1$ is a whole number $D$. Before the shuffle by $a$ and after it, look at the product of the differences of the places, for the same pairs of cards. Compare the two products in two ways, and show that $s_p(a)$ and $a^{(p-1)/2}$ leave the same remainder on division by $p$. (Here $s_p(a)$ counts as the number $1$ or $-1$.)
+++ A hint
After the shuffle the same differences appear, in another order. But some have changed their sign. Which ones?
+++ Another hint
On the other hand the card $x$ is now at the place $ax$, as a remainder. So each difference has been multiplied by $a$. How many pairs are there? And $a^p$ and $a$ leave the same remainder.
+++ Ours
Let $x'$ be the new place of the card $x$. The numbers $x'$ are again $0, \dots, p-1$, so the differences $y' - x'$ are the old ones in another order, except that $y' - x'$ is negative whenever the cards have changed their order. So the product of all $y' - x'$ is $s_p(a) \cdot D$.

As remainders, $y' - x' = a(y - x)$. There are $\frac{p(p-1)}2$ pairs. So the same product leaves the remainder of $a^{p(p-1)/2}D$. No factor of $D$ is divisible by $p$, so we may divide by $D$. This gives
$$s_p(a) = a^{p(p-1)/2} = (a^p)^{(p-1)/2} = a^{(p-1)/2}$$
as remainders. The last step is Fermat's theorem $a^p = a$. (It follows in the same way: $a \cdot 2a \cdots (p-1)a$ has the same factors as $1 \cdot 2 \cdots (p-1)$, in another order, so $a^{p-1} = 1$.)
:::

So a count of crossings is a power. And now it is easy to see that not all signs are $+$. For that would mean that the equation $a^{(p-1)/2} = 1$ has $p - 1$ solutions. But an equation of degree $h$ has at most $h$ solutions among the remainders of a prime.

:::law Squares and shuffles
Let $p$ be an odd prime that does not divide $a$. The shuffle that brings the card $x$ to the place $ax$, for $p$ cards, has an even number of crossings exactly if $a$ is a square for $p$. As a remainder its sign is $a^{(p-1)/2}$.
:::

Egor Ivanovich Zolotarev proved the law of the table with this idea in 1872. Nothing in the picture tells you what $x^2 = a$ would be. The strings know whether there is a solution, and they do not show it.

:::read R:dev.grp.permutations.sign.twenty-five-exchanges | What is the sign of a permutation?
There is another way to the sign, by exchanging two cards at a time. It explains why the sign does not depend on the names of the places.
:::

## Two old friends

Some shuffles are so simple that one can count the crossings.

:::try minus
Take $a = -1$. The card $0$ stays, and $x$ goes to $n - x$. How many crossings are there? For which primes is $-1$ a square? Which primes can divide $x^2 + 1$?
+++ Ours
The cards $1$ to $n - 1$ are reversed, so each pair of them crosses. The card $0$ crosses with none. That makes $\frac{(n-1)(n-2)}2$ crossings. As $n - 2$ is odd, this is even exactly if $\frac{n-1}2$ is even, that is, if $n$ leaves $1$ on division by $4$.

So $-1$ is a square for the primes that leave $1$ on division by $4$, and for $2$. The primes that leave $3$ can never divide a number $x^2 + 1$.
:::

:::try two
Take $a = 2$. Which cards go to the even places, and which to the odd ones? Count the crossings. For which primes is $2$ a square?
+++ A hint
Let $n = 2m - 1$. The cards $0, \dots, m - 1$ go to $0, 2, 4, \dots, 2m - 2$. Where do the others go? Cards of the same part keep their order.
+++ Ours
The other cards $m, m+1, \dots, 2m - 2$ go to $1, 3, 5, \dots, 2m - 3$, because $2m = n + 1$ leaves $1$. Cards of the same part do not cross. The card $x < m$ goes to the place $2x$. It crosses with those cards of the second part that go to an odd place below $2x$, and these are $x$ cards. So there are
$$0 + 1 + 2 + \dots + (m - 1) = \frac{m(m-1)}2 = \frac{n^2 - 1}8$$
crossings. For $n = 1, 3, 5, 7$ this is $0, 1, 3, 6$. If $n$ grows by $8$, then $m$ grows by $4$, and the number changes by $4m + 6$, which is even. So the sign is $+$ if $n$ leaves $1$ or $7$ on division by $8$, and $-$ if it leaves $3$ or $5$.
:::

This is a real shuffle. Cut a pack into two halves and let them fall into each other, card by card, so that the first card stays the first. That is multiplication by $2$. (If the pack is even, the last card stays too, and one leaves it out.) And it answers the question about $x^2 - 2$: *no* prime that leaves $3$ or $5$ on division by $8$ will ever divide such a number, and every prime that leaves $1$ or $7$ does divide some.

:::law The first two
For every odd $n \ge 1$ the sign $s_n(-1)$ is $+$ if $n$ leaves $1$ on division by $4$, and $-$ if it leaves $3$. The sign $s_n(2)$ is $+$ if $n$ leaves $1$ or $7$ on division by $8$, and $-$ if it leaves $3$ or $5$.
:::

For $a = 3$ one can still count, and for $a = 5$ it becomes tedious. But the cards have more to say.

# Three ways to deal
@ What do two primes have in common?

We have a shuffle of $p$ cards that belongs to $q$, and a shuffle of $q$ cards that belongs to $p$. To compare them one needs a table on which both can be seen. How many cards should lie on it?

Take $m \cdot n$ cards, with the numbers $0$ to $mn - 1$, and lay them out in $m$ rows and $n$ columns. Let $m$ and $n$ be odd, and let them have no prime factor in common. There are three simple ways.

- **By rows.** Fill the first row from left to right, then the second, and so on.
- **By columns.** Fill the first column from top to bottom, then the second, and so on.
- **Along the diagonal.** Put each card one row below and one column to the right of the last one. Whoever leaves the table at the bottom comes in again at the top, and whoever leaves it on the right comes in again on the left.

:::piece deal
:::

Number the rows from $0$ to $m-1$ and the columns from $0$ to $n - 1$. By rows, the place in the row $i$ and the column $j$ gets the card $ni + j$. By columns it gets $i + mj$.

:::try diagonal
Along the diagonal, in which row and which column does the card $k$ lie? Why does no place get two cards?
+++ Ours
After $k$ steps one has gone down $k$ rows and to the right $k$ columns. So the row is the remainder of $k$ on division by $m$, and the column is the remainder of $k$ on division by $n$. If two cards $k$ and $l$ had the same place, both $m$ and $n$ would divide $k - l$. As they have no common factor, $mn$ would divide $k - l$. But both numbers lie between $0$ and $mn - 1$.
:::

Now let the cards *move* on the table from one layout to the next. Each time this is a shuffle of $mn$ places, and it has a sign. (To count crossings one has to number the places. But if one numbers them in another way, the sign stays. For that means to change the names first, then to shuffle, and then to change the names back, and the two changes of names have the same sign.)

:::try fromrows
Let the cards go from the layout by rows to the layout along the diagonal. In which column does a card arrive? Look at a single column. What happens in it? Conclude that the sign of this shuffle is $s_m(n)$.
+++ A hint
The card $ni + j$ was in the row $i$ and the column $j$. In which row and column does it lie now?
+++ Another hint
In the column $j$ the card from the row $i$ goes to the row $ni + j$, as a remainder of $m$. That is a multiplication, and after it all cards of the column move on by $j$ places in a round. How many crossings has a round of $m$ cards that moves on by one place?
+++ Ours
The card $ni + j$ leaves the remainder $j$ on division by $n$. So it stays in its column. In this column it goes from the row $i$ to the row $ni + j$. This is multiplication by $n$, with the sign $s_m(n)$, followed by moving on by $j$ places in a round.

If $m$ cards move on by one place in a round, the last one becomes the first, and it crosses all $m - 1$ others. As $m$ is odd, this is an even number. So moving on does not change the sign, and each column has the sign $s_m(n)$.

There are $n$ columns, and strings of different columns do not cross, if one numbers the places column by column. So the whole sign is $s_m(n)$ multiplied $n$ times by itself. As $n$ is odd, this is $s_m(n)$.
:::

:::try fromcolumns
And the shuffle from the layout by columns to the layout along the diagonal?
+++ Ours
Exchange the roles. The card $i + mj$ stays in its row $i$. In this row it goes from the column $j$ to the column $mj + i$. So the sign is $s_n(m)$.
:::

There they are, the two signs that we wanted to compare. They belong to two ways to the same layout. What is left is the way between the other two.

:::try rowscolumns
Let the cards go from the layout by rows to the layout by columns. Which pairs of places have changed their order? Count them.
+++ A hint
Try it with $3$ rows and $5$ columns. Take two places, one further down and the other further to the right. Which one comes first by rows, and which by columns?
+++ Ours
Two places in the same row or in the same column are in the same order both times. If one place lies further down *and* further to the right, it comes later both times. There remain the pairs in which one place lies further down and the other further to the right. By rows the upper one comes first, by columns the left one, and these are different places. So exactly these pairs change their order.

Such a pair is found by choosing two rows and two columns. In the four fields where they cross there is exactly one such pair: the upper right field and the lower left one. So there are
$$\frac{m(m-1)}2 \cdot \frac{n(n-1)}2$$
crossings. As $m$ and $n$ are odd, this is odd exactly if $\frac{m-1}2$ and $\frac{n-1}2$ are both odd, that is, if both $m$ and $n$ leave $3$ on division by $4$.
:::

Whoever goes from the rows to the columns and from there to the diagonal has gone from the rows to the diagonal. So the first sign times the second is the third.

:::law The law of reciprocity
Let $m$ and $n$ be odd positive whole numbers without a common prime factor. Then
$$s_m(n) = s_n(m),$$
unless both leave $3$ on division by $4$. In that case the two signs are opposite.
:::

Zolotarev's proof has been told with cards by Matthew Baker, and this is nearly his way. For two primes it is the golden theorem. *Two different odd primes $p$ and $q$ are squares for each other or not, both alike, unless both leave $3$ on division by $4$. Then exactly one is a square for the other.* The table is explained. And so is the exception, which looked so arbitrary: it counts whether one can choose two rows and two columns in an odd number of ways.

And $x^2 - 5$? As $5$ leaves $1$ on division by $4$, there is no exception with $5$. So $5$ is a square for $p$ exactly if $p$ is a square for $5$, and that can be seen from the last digit. *No* number $x^2 - 5$, however large, has a prime factor that ends in $3$ or in $7$. Now it is proved, for all primes at once, and also that each prime ending in $1$ or $9$ does come.

:::try closing
Which primes divide the numbers $x^2 - 3$? Prove the rule with the remainders of $12$.
+++ A hint
There are two cases, according to the remainder of $p$ on division by $4$. For which primes is $p$ a square for $3$?
+++ Ours
$2$ divides $1 - 3$, and $3$ divides $0 - 3$. Let $p$ be another prime. It is a square for $3$ exactly if it leaves $1$ on division by $3$.

If $p$ leaves $1$ on division by $4$, the answers agree. So $3$ is a square for $p$ exactly if $p$ leaves $1$ on division by $3$, and then it leaves $1$ on division by $12$. If $p$ leaves $3$ on division by $4$, the answers are opposite, because $3$ leaves $3$ too. So $3$ is a square for $p$ exactly if $p$ leaves $2$ on division by $3$, and then it leaves $11$ on division by $12$.
:::

:::answer 1
Two primes, a table with rows and columns, and three ways to deal. **Why do two primes know about each other?** Try to say it to somebody who has not seen the cards.
:::

# Without factors
@ What do the cards know if the numbers are not primes?

Look at the law again. Nowhere did we need that $m$ and $n$ are primes. The cards do not care. At first this seems a small bonus. It is worth more.

Is $1001$ a square for the prime $9907$? With the law for primes one would split $1001 = 7 \cdot 11 \cdot 13$ and ask three times. But for a number with four hundred digits perhaps nobody can find the factors. With cards one need not look for them. There are three moves.

1. **Take the remainder.** In $s_n(a)$ only the remainder of $a$ on division by $n$ matters.
2. **Take out a $2$.** $s_n(2b) = s_n(2)\,s_n(b)$, and $s_n(2)$ is known from the remainder of $n$ on division by $8$.
3. **Turn it over.** If $a$ is odd, $s_n(a)$ is $s_a(n)$, or its opposite if both leave $3$ on division by $4$.

:::piece stairs
:::

:::try stairs
Bring $s_{9907}(1001)$ down to the end. Is $1001$ a square for $9907$? Why does one always come to an end, and quickly?
+++ Ours
One turns over, takes the remainder $898$ of $9907$ on division by $1001$, takes out the $2$, turns over $449$, and so on. Every time one turns over, one has two smaller numbers than before. In the end there is $s_n(1) = +$. The signs on the way multiply to $-$. So $1001$ is not a square for $9907$.

It goes as fast as the search for a common divisor with Euclid's algorithm, for the two moves "take the remainder" and "turn it over" *are* this algorithm. If one divides twice, the number is less than half as large as before. So for numbers with four hundred digits a few thousand steps are enough.
:::

On the way one meets signs such as $s_{1001}(449)$. The number $1001$ is not a prime. What does this sign say?

:::try fifteen
Is $s_{15}(2)$ plus or minus? Is $2$ a square on division by $15$, that is, does $15$ divide some $x^2 - 2$? And what does it mean if a sign $s_n(a)$ is $-$?
+++ Ours
The shuffle has $\frac{15^2-1}8 = 28$ crossings, so the sign is $+$. But if $15$ divided $x^2 - 2$, then $3$ would divide it, and $2$ is not a square for $3$.

So for a number $n$ that is not a prime, $+$ does not mean "square". But $-$ still means "not a square". For if $n$ divides $x^2 - a$, then the shuffle by $a$ is the shuffle by $x$, done twice, and its sign is $+$.
:::

So on the way down we use signs that no longer say what we want to know. Only at the beginning, for the prime $9907$, does the sign speak of squares. On the way it only has to obey the rules, and it does. *The sign of a shuffle is what remains of "being a square" if one is not allowed to ask whether a number is a prime.*

What it says can be made precise.

:::try blocks
Let $m$ and $n$ be odd, and let $a$ have no common factor with either. Show that $s_{mn}(a) = s_m(a)\,s_n(a)$. (Here $m$ and $n$ may have common factors.)
+++ A hint
Lay the cards $0, \dots, mn - 1$ by rows in $m$ rows and $n$ columns, so that the card $ni + j$ lies in the row $i$ and the column $j$. Where does multiplication by $a$ send a column?
+++ Another hint
First exchange the columns as $a$ does, so that $j$ goes to the remainder $j'$ of $aj$. Then see what is still to be done inside each column.
+++ Ours
Let $aj = j' + nc$, where $j'$ is the remainder. Then $a(ni + j) = n(ai + c) + j'$. So the card from the row $i$ and the column $j$ goes to the column $j'$ and the row $ai + c$, as a remainder of $m$.

Do it in two steps. First each card goes from the column $j$ to the column $j'$ in its own row. In each of the $m$ rows this is the shuffle by $a$ for $n$ cards. The sign is $s_n(a)$, multiplied $m$ times by itself, and that is $s_n(a)$. Then each card goes in its column from the row $i$ to the row $ai + c$, where $c$ depends only on the column. That is multiplication by $a$, followed by moving on in a round, which is even. There are $n$ columns, so the sign is $s_m(a)$.
:::

So the sign for a number $n$ is the product of the signs for its prime factors, each taken as often as it occurs. For $15$ and $2$ it was minus times minus. So the sign for $15$ is $+$, although $2$ is not a square for $3$ and not for $5$.

## The few that decide

:::try period
Let $a \ge 1$. Show that $s_n(a)$ depends only on the remainder of $n$ on division by $4a$. So a few primes decide about all others. (Let $n$ be odd and without a common factor with $a$.)
+++ A hint
Begin with odd $a$, and turn it over.
+++ Another hint
If $a$ is even, take out the twos. Then $4a$ is divisible by $8$.
+++ Ours
If $a$ is odd, $s_n(a)$ is $s_a(n)$ or its opposite. The first depends only on the remainder of $n$ on division by $a$. Whether it is the opposite depends only on the remainder of $n$ on division by $4$. Both are known if one knows the remainder on division by $4a$.

If $a = 2^k b$ with odd $b$ and $k \ge 1$, then $s_n(a)$ is made from $s_n(b)$ and from $s_n(2)$, taken $k$ times. The first depends on the remainder for $4b$, the second on the remainder for $8$. Both $4b$ and $8$ divide $4a$.
:::

So for each $a$ the allowed primes stand in certain columns, if one sorts by $4a$. For $5$ one even gets by with the last digit, because there is never an opposite.

:::law The columns
Let $a \geq 1$ be a whole number. Whether $a$ is a square for a prime $p$ that does not divide $2a$ depends only on the remainder of $p$ on division by $4a$.
:::

## Is it a prime at all?

A number with four hundred digits is given. Is it a prime? Trying divisors would take longer than the world has existed. But now one can calculate $s_n(a)$ without knowing anything about $n$. And if $n$ is a prime, then the sign must be the remainder of $a^{(n-1)/2}$. That can be calculated too, by squaring again and again. *If the two differ, $n$ is not a prime.*

For $n = 15$ and $a = 2$ the sign is $+$, and $2^7 = 128$ leaves $8$. So $15$ is not a prime, and we did not find a factor. But could a number that is not a prime agree by accident? Yes. For $n = 561 = 3 \cdot 11 \cdot 17$ and $a = 2$ both are $1$. For $a = 5$ the power leaves $67$, and $561$ is found out.

:::try halfwitness
Let $n$ be an odd number that is not a prime. Suppose that at least one $a$ finds it out. (All $a$ here are remainders of $n$ without a common factor with $n$.) Show that then at least half of all $a$ find it out.
+++ A hint
Let $b$ be one that finds it out. Multiply by $b$ all those that do not.
+++ Ours
If $a$ does not find it out, then $a^{(n-1)/2} = s_n(a)$ as remainders. Let $b$ find it out. If $ab$ did not, then $(ab)^{(n-1)/2} = s_n(a)\,s_n(b)$. Dividing by the equation for $a$ would give $b^{(n-1)/2} = s_n(b)$, which is false. So $ab$ finds it out. Different $a$ give different $ab$. So at least as many find it out as do not.
:::

:::try onewitness
Show that there always is one. First let $n = p \cdot m$ with an odd prime $p$ that does not divide $m$, and $m \ge 3$. Then let $n$ be divisible by the square of a prime $p$.
+++ A hint
In the first case choose $a$ so that it leaves a nonsquare on division by $p$ and $1$ on division by $m$.
+++ Another hint
In the second case take $a = 1 + \frac np$. What is $a^2$, as a remainder of $n$? And $a^k$?
+++ Ours
*First case.* There is such an $a$, because $p$ and $m$ have no common factor (the layout along the diagonal). Then $s_n(a) = s_p(a)\,s_m(a) = -$. If $a^{(n-1)/2}$ were $-1$ on division by $n$, it would be $-1$ on division by $m$. But there it is $1$, and $m \ge 3$. So $a$ finds $n$ out.

*Second case.* Let $u = \frac np$. As $p$ divides $u$, the number $n$ divides $u^2$. So $a^2 = 1 + 2u$ as remainders of $n$, and in general $a^k = 1 + ku$. Every prime factor of $n$ divides $u$, so $a$ has no common factor with $n$. With $k = \frac{n-1}2$ the power is $1 + ku$. If this were $1$, then $n$ would divide $ku$, and $p$ would divide $k$. But $p$ divides $n = 2k + 1$, so it does not divide $k$. If it were $-1$, then $n$ would divide $2 + ku$, and so $p$ would divide $2$. Neither can be.
:::

:::law A test with a coin
Let $n > 1$ be odd and not a prime. If one chooses $a$ at random among the remainders that have no common factor with $n$, then with a probability of at least $\frac12$ the sign $s_n(a)$ and the power $a^{(n-1)/2}$ leave different remainders.
:::

Twenty choices let a number that is not a prime pass less than once in a million times. (If one happens to choose an $a$ with a common factor, $n$ is found out at once.) Robert Solovay and Volker Strassen published this test in 1977. For $n = 1729$ exactly half of the choices find it out, so the theorem cannot promise more.

:::read R:dev.ring.cancel.square-roots.more-than-two | How many numbers have the square one?
For a prime only two remainders have the square $1$. For $15$ there are four. This is where a number that is not a prime shows itself most easily.
:::

# Nobody passes everywhere
@ Can a number deceive all primes?

The number $211$ leaves $1$ on division by $2$, by $3$, by $5$ and by $7$. So it is a square for all four. Whoever has only these four primes will take it for a square. But $14^2 = 196$ and $15^2 = 225$. It is not one.

:::piece suspects
:::

:::try deceive
Which prime finds out that $211$ is not a square? Now make a number that is not a square and that passes for one with all primes up to $1000$.
+++ A hint
How is $211$ made from $2$, $3$, $5$ and $7$?
+++ Another hint
Can the product of the first primes, plus $1$, be a square? Look at its remainder on division by $4$.
+++ Ours
For $11$ the number $211$ leaves $2$, and the squares leave $1, 3, 4, 5, 9$. So $11$ finds it out.

$211 = 2 \cdot 3 \cdot 5 \cdot 7 + 1$. Let $P$ be the product of all primes up to $1000$. Then $P + 1$ leaves $1$ on division by each of them, and $1$ is a square. But $P$ is even and not divisible by $4$. So $P + 1$ leaves $3$ on division by $4$, and no square does that.
:::

So every finite number of primes can be deceived. The product $(x^2-2)(x^2-3)(x^2-6)$ has even deceived all of them together. Can a single number $a$, not a square, do that? It would be a square for every prime, each prime would find its own $x$, and still there would be no whole number behind it.

One would like to do this: choose a prime $p$ for which $a$ is a nonsquare. By the law one knows which remainders $p$ must have. But is there a prime with these remainders? That is so, but it is a deep theorem, and not a short one. There is a way round it. *We have signs for numbers that are not primes.*

:::try six
Let $a = 6$. Find an odd number $n$, prime or not, with $s_n(6) = -$. Why does it follow that $6$ is not a square for some prime factor of $n$?
+++ A hint
$s_n(6) = s_n(2)\,s_n(3)$. Choose $n$ so that it leaves $1$ on division by $8$. What is then left to choose?
+++ Ours
If $n$ leaves $1$ on division by $8$, then $s_n(2) = +$ and $s_n(3) = s_3(n)$. This is $-$ if $n$ leaves $2$ on division by $3$. So take $n = 17$, or $n = 65$.

$s_{65}(6) = -$ is the product of the signs for $5$ and for $13$. So one of the two is $-$. (It is the one for $13$.) In general, if the sign for $n$ is $-$, then it is $-$ for some prime factor of $n$.
:::

:::try unmask
Now let $a$ be any whole number, not a square, positive or negative. Show that there is an $n$ with $s_n(a) = -$.
+++ A hint
Take out of $a$ the largest square $b^2$. What is left is a product of different primes, perhaps with a minus sign, and it is not $1$.
+++ Another hint
If an odd prime $q$ is among them, let $n$ leave $1$ on division by $8$ and by all other odd primes that divide $a$, and a nonsquare on division by $q$. If there is no odd prime, only $-1$, $2$ and $-2$ are left.
+++ Ours
Let $a = b^2c$, where $c$ is not divisible by the square of a prime, and $c \ne 1$. If $n$ has no common factor with $a$, then $s_n(a) = s_n(c)$.

*An odd prime $q$ divides $c$.* Choose a positive number $n$ that leaves $1$ on division by $8$ and by every odd prime factor of $a$ other than $q$, and that leaves a nonsquare on division by $q$. There is such a number, because these divisors have no common factors. It has no common factor with $a$. As it leaves $1$ on division by $8$, we have $s_n(-1) = s_n(2) = +$, and turning over never changes the sign. So for the odd primes $r$ in $c$ we have $s_n(r) = s_r(n)$. This is $+$ for $r \neq q$ and $-$ for $r = q$. So $s_n(c) = -$.

*No odd prime divides $c$.* Then $c$ is $-1$, $2$ or $-2$. Let $n$ leave $1$ on division by all odd primes that divide $a$. On division by $8$ let it leave $3$ if $c$ is $-1$ or $2$, and $5$ if $c = -2$. Then $s_n(c) = -$ by the rules for $-1$ and $2$.
:::

:::law Nobody deceives every prime
If a whole number is a square for every prime, then it is a square.
:::

:::try infinitely
Show more: if $a$ is not a square, then infinitely many primes find it out.
+++ A hint
Suppose that you have found some. Choose $n$ so that none of them divides it.
+++ Ours
Let $p_1, \dots, p_k$ be odd primes that have found it out already. None of them divides $a$, for then $a$ would be a square for it, namely $0^2$. In the last proof let $n$ also leave $1$ on division by $p_1, \dots, p_k$. That is possible, because none of these primes occurs among the other divisors. Then $s_n(a) = -$ as before. So some prime factor of $n$ finds $a$ out, and it is none of $p_1, \dots, p_k$.
:::

So for each $a$ that is not a square there are infinitely many forbidden primes. *An equation $x^2 = a$ has a solution in whole numbers as soon as it has one for each prime.* The primes do not pass on their solutions to each other. They have only signs. And yet they cannot agree on a lie. For whatever $a$ is, the signs of $a$ for all odd numbers hang together by the law, and somewhere there is a minus.

:::read R:dev.nt.places.quartic.one-sign-too-many | Where does the principle fail?
For other equations the primes can all say yes, and there is still no solution. There you see one of them, and a sign that explains it.
:::

# Where the root lives
@ Is there a reason without cards?

The cards have proved the law. But they never touched a root. If $5$ is a square for $p$, there is a number $x$ with $x^2 = 5$ among the remainders of $p$, and nobody has seen it. Is there a place where $\sqrt5$ is made of something, so that one can watch what a prime does to it?

There is. Look at the regular pentagon.

## Signs at the corners

Let $\zeta$ be the first corner of a regular $p$-gon with its centre at $0$ and one corner at $1$, as a complex number. Its powers $1, \zeta, \zeta^2, \dots, \zeta^{p-1}$ are all the corners, and $\zeta^p = 1$. The sum of all corners is $0$, for if one turns the polygon by one step, the sum turns too and yet stays the same. Now write at the corner $\zeta^t$, for $t = 1, \dots, p-1$, the sign of $t$ for $p$, and add up:
$$g = \sum_{t=1}^{p-1} s_p(t)\,\zeta^t .$$
For the pentagon this is $g = \zeta - \zeta^2 - \zeta^3 + \zeta^4$.

:::try pentagon
Calculate $g^2$ for the pentagon.
+++ A hint
Let $A = \zeta + \zeta^4$ and $B = \zeta^2 + \zeta^3$. What are $A + B$ and $A \cdot B$?
+++ Ours
$A + B = -1$, because all five corners together give $0$. And $AB = \zeta^3 + \zeta^4 + \zeta^6 + \zeta^7 = \zeta^3 + \zeta^4 + \zeta + \zeta^2 = -1$. So $g^2 = (A - B)^2 = (A + B)^2 - 4AB = 1 + 4 = 5$.
:::

And $g = 2\cos 72° - 2\cos 144°$ is positive. So $\sqrt5 = \zeta - \zeta^2 - \zeta^3 + \zeta^4$. *The root of $5$ is made of the corners of the pentagon, and the signs of the squares for $5$ tell how.*

:::try gausssquare
Show in general that $g^2 = s_p(-1) \cdot p$. So it is $p$ if $p$ leaves $1$ on division by $4$, and $-p$ if it leaves $3$.
+++ A hint
$g^2$ is the sum of all $s_p(t)\,s_p(u)\,\zeta^{t+u}$. For each fixed $t$ write $u = tv$, where $v$ runs through $1, \dots, p-1$ as well.
+++ Another hint
Then the signs give $s_p(t)\,s_p(tv) = s_p(v)$. What is the sum of all $\zeta^{t(1+v)}$ over $t = 1, \dots, p-1$?
+++ Ours
We have $s_p(t)\,s_p(tv) = s_p(t^2)\,s_p(v) = s_p(v)$. So
$$g^2 = \sum_{v=1}^{p-1} s_p(v) \sum_{t=1}^{p-1} \zeta^{t(1+v)} .$$
For $v = p - 1$ each of the inner terms is $1$, and their sum is $p - 1$. For any other $v$ the powers run through all corners except $1$, and their sum is $-1$. So the inner sum is $-1$ for all $v$, and for $v = p-1$ there is an additional $p$. As there are as many signs $+$ as $-$, the terms with $-1$ cancel, and $g^2 = s_p(-1) \cdot p$ remains.
:::

Let us write $p^*$ for this number, so $5^* = 5$, $13^* = 13$, but $3^* = -3$ and $7^* = -7$. So $g^2 = p^*$, and in the heptagon there lives the root of $-7$.

## A prime turns the polygon

Now another odd prime $q$ comes, and we ask whether $q$ divides some number $x^2 - p^*$. What can $q$ do with corners? It can raise them to the power $q$.

We calculate with all sums of whole multiples of the corners. Sums and products of such numbers are again of this kind. Let us call them the *corner numbers*. We say that two of them *agree up to $q$* if their difference is $q$ times a corner number. With this one can calculate as with remainders. Two things are known from ordinary remainders and stay true.

1. $(x + y)^q$ and $x^q + y^q$ agree up to $q$. For all the other terms have binomial numbers in front that are divisible by the prime $q$.
2. For every corner number $x$ the product $x(x-1)(x-2)\cdots(x-(q-1))$ and $x^q - x$ agree up to $q$. For the difference of the two polynomials has a degree less than $q$, and among the remainders of $q$ all $q$ numbers are zeros of it. So all its coefficients are divisible by $q$.

And if two whole numbers agree up to $q$, then $q$ divides their difference, as it should. The point is that a fraction which is a corner number is whole. (A corner number $r$, multiplied by the corners $1, \zeta, \dots, \zeta^{p-1}$, gives whole combinations of them. So $r$ solves the characteristic equation of a matrix of whole numbers. This equation begins with $x^p$, and a fraction that solves it is whole.)

:::try power
Show that $g^q$ and $s_p(q)\,g$ agree up to $q$. What does the $q$-th power do to the corners of the polygon?
+++ A hint
By the first rule one may raise each term to the power by itself. The signs are $1$ or $-1$, and $q$ is odd.
+++ Ours
Up to $q$ we have $g^q = \sum s_p(t)\,\zeta^{qt}$. The corner $t$ goes to the corner $qt$. So it is the shuffle by $q$, on $p$ cards, once more. The sign $s_p(t)$ now stands at the corner $qt$, where before there was $s_p(qt) = s_p(q)\,s_p(t)$. So every sign has been multiplied by $s_p(q)$, and the sum is $s_p(q)\,g$.
:::

:::piece corners
:::

*Choose a polygon and a prime, and let it move the signs.* Either all signs stay, or all are exchanged. There is nothing between, and that is what a square root is: a thing with two values, and a prime can only keep it or turn it over.

:::try allvalues
Now look at all values at once. Let $N$ be the product of the $q$ numbers $x^2 - p^*$ for $x = 0, 1, \dots, q-1$. Show that $N$ and $-(g^q - g)^2$ agree up to $q$. For which $q$ does $q$ divide $N$?
+++ A hint
$x^2 - p^* = (x - g)(x + g)$. Use the second rule.
+++ Another hint
If $s_p(q) = +$, then $g^q - g$ is $0$ up to $q$. And if it is $-$?
+++ Ours
The product of all $g - x$ for $x = 0, \dots, q-1$ is $g^q - g$ up to $q$. So the product of all $x - g$ is $-(g^q - g)$, as $q$ is odd. The numbers $x$ and $-x$ run through the same remainders. So the product of all $x + g$ is also $g^q - g$. Together $N = -(g^q - g)^2$ up to $q$.

If $s_p(q) = +$, then $g^q = g$ up to $q$, and $N = 0$ up to $q$. So $q$ divides $N$. If $s_p(q) = -$, then $g^q = -g$, and $N = -(2g)^2 = -4p^*$ up to $q$. This is not divisible by $q$, because $q$ is odd and different from $p$.
:::

But $q$ is a prime, so it divides the product $N$ exactly if it divides one of the factors. That was the question of the first page.

:::law The law without an exception
Let $p$ and $q$ be different odd primes, and let $p^*$ be the one of $p$ and $-p$ that leaves $1$ on division by $4$. Then $q$ divides some number $x^2 - p^*$ exactly if $q$ is a square for $p$.
:::

So the exception has gone. It sat in the question. One should not ask about $3$ and $7$, but about $-3$ and $-7$, for their roots live in the polygons.

:::try same
Show that this law and the law of reciprocity for primes say the same.
+++ Ours
The new law says $s_q(p^*) = s_p(q)$. If $p$ leaves $1$ on division by $4$, then $p^* = p$, and this is $s_q(p) = s_p(q)$, as it should be. If $p$ leaves $3$, then $p^* = -p$, and $s_q(-p) = s_q(-1)\,s_q(p)$. The factor $s_q(-1)$ is $-$ exactly if $q$ leaves $3$ on division by $4$. So $s_q(p)$ and $s_p(q)$ are opposite exactly if both primes leave $3$.
:::

:::answer 2
Once the two primes met on a table with rows and columns, once in a polygon with $p$ corners. **Why do two primes know about each other?** What is the part of $p$ now, and what is the part of $q$?
:::

## Beyond squares

Nothing in this argument needs a square. Take any polynomial whose zeros are made of the corners of a polygon. A prime $q$ moves the corners, and so it moves the zeros. Leave out finitely many primes. Then $q$ divides a value of the polynomial exactly if some zero stays where it is.

:::piece cubes
:::

:::try nine
The three zeros of $f(x) = x^3 - 3x + 1$ are $2\cos40°$, $2\cos80°$ and $2\cos160°$. Which primes divide the numbers $x^3 - 3x + 1$? Collect some, and then prove the rule.
+++ A hint
Let $\zeta$ be the first corner of a regular polygon with nine corners. The zeros are $z_1 = \zeta + \zeta^{-1}$, $z_2 = \zeta^2 + \zeta^{-2}$ and $z_3 = \zeta^4 + \zeta^{-4}$. What does the $q$-th power do to them?
+++ Another hint
The product $N$ of $f(0), \dots, f(q-1)$ is, up to $q$ and up to the sign, the product of the three numbers $z_i^q - z_i$. If the zeros move, use $z_2 = z_1^2 - 2$, $z_3 = z_2^2 - 2$, $z_1 = z_3^2 - 2$.
+++ Ours
The primes are $3$ and those that leave $1$ or $8$ on division by $9$: $17, 19, 37, 53, 71, 73, \dots$

The value of $f$ at $1$ is $-1$ and at $-1$ is $3$, so $3$ occurs, and $2$ does not, since all values are odd. Let $q$ be another prime. Up to $q$ we have $z_1^q = \zeta^q + \zeta^{-q}$. If $q$ leaves $1$ or $8$ on division by $9$, this is $z_1$, and in the same way $z_2$ and $z_3$ stay. So $N = 0$ up to $q$, and $q$ divides one of the values.

Otherwise $q$ leaves $2$, $4$, $5$ or $7$, and the three zeros move in a round. If $q$ leaves $2$ or $7$, then $z_1$ goes to $z_2$, $z_2$ to $z_3$ and $z_3$ to $z_1$. Then $N$ is, up to the sign, the product of the numbers $z^2 - 2 - z = (z - 2)(z + 1)$ for the three zeros $z$. As $f(x)$ is the product of the $x - z_i$, this is $f(2) \cdot f(-1) = 3 \cdot 3 = 9$. If $q$ leaves $4$ or $5$, they go round the other way, and again one gets $9$ or $-9$. So $q$ does not divide $N$.
:::

So for this cubic polynomial, too, a remainder decides. Is it so for all? Try $x^3 - 2$.

:::try cubic
Show that every prime that leaves $2$ on division by $3$ divides some number $x^3 - 2$. Then collect primes that leave $1$, and look for a rule.
+++ A hint
For such a prime, when do $x^3$ and $y^3$ leave the same remainder? Write $p = 3k + 2$ and calculate $(x^3)^{2k+1}$.
+++ Ours
$(x^3)^{2k+1} = x^{6k+3} = x^{2(p-1)} \cdot x$, for $2(p - 1) = 6k + 2$. By Fermat's theorem this is $x$ as a remainder, and for $x = 0$ it is clear. So one can calculate $x$ back from $x^3$. So different $x$ have different cubes, and every remainder is a cube, $2$ as well.

Among the primes that leave $1$, those that divide a value begin with $31, 43, 109, 127, 157$. All others up to $157$ fail. Sort them by their remainders on division by $7$, by $9$ or by any small number: allowed and forbidden ones stand in the same columns.
:::

[There is no such list](A:nt.dedekind-zeta.no-list), however large the divisor. Gauss knew the rule that takes its place. A prime $p$ that leaves $1$ on division by $3$ [divides some $x^3 - 2$](A:nt.finite-equations.two-is-a-cube) exactly if $p = u^2 + 27v^2$ with whole numbers $u$ and $v$. Indeed $31 = 4 + 27$, $43 = 16 + 27$, $109 = 1 + 108$ and $127 = 100 + 27$. That is a law too, but one of another kind.

What is the difference? If the zeros of a polynomial are made of corners of some polygon, a prime moves them as it moves the corners, and for that only its remainder counts. The zeros of $x^3 - 2$ are not made of corners. The symmetries of the corners can be exchanged, for to multiply by $a$ and then by $b$ is the same as first by $b$ and then by $a$. The symmetries of the three zeros of $x^3 - 2$ are all the shuffles of three things, and with these the order matters.

:::read R:dev.nt.whole.splitting.no-number-to-divide | What does a prime split into if there is no number to divide it?
If $5$ is a square for $p$, then $p$ falls into two parts among the numbers that one gets from $\sqrt5$. If not, it stays whole. The allowed primes are those that fall apart.
:::

# Your turn
@ Where are the two primes hidden?

In each of these problems a sign decides, though none of them speaks of signs. Which one it is, you have to find out yourself.

## Four problems

:::try endnine
**Primes that end in nine.** Prove that there are infinitely many primes whose last digit is $9$.
+++ A hint
Which primes can divide $5y^2 - 1$? What is the last digit of this number if $y$ is even?
+++ Another hint
Can a number that ends in $9$ be a product of primes that all end in $1$?
+++ Ours
Let $q$ be a prime that divides $5y^2 - 1$ for an even $y \neq 0$. Then $q$ is odd and not $5$, and it divides $5(5y^2 - 1) = (5y)^2 - 5$. So it ends in $1$ or $9$. As $y$ is even, $5y^2$ ends in $0$, and $5y^2 - 1$ ends in $9$. A product of numbers that end in $1$ ends in $1$. So at least one prime factor ends in $9$.

Suppose that there were only finitely many such primes. Let $y$ be twice their product. (The product is not empty, as $19$ is one of them.) Then none of them divides $5y^2 - 1$, but one of them should. That is a contradiction.
:::

:::try mersenne
**A factor without a search.** The numbers $2^{11} - 1$, $2^{23} - 1$ and $2^{83} - 1$ look as if they might be primes. Show, without dividing, that $23$, $47$ and $167$ are factors of them. What is the rule?
+++ A hint
$23 = 2 \cdot 11 + 1$. What is $2^{(q-1)/2}$ as a remainder of $q$?
+++ Ours
Let $p$ be a prime that leaves $3$ on division by $4$, and let $q = 2p + 1$ be a prime too. Then $q$ leaves $7$ on division by $8$. So $2$ is a square for $q$, and $2^{(q-1)/2} = 2^p$ leaves $1$. So $q$ divides $2^p - 1$. For $11$, $23$ and $83$ all this is true. (For $p = 3$ one gets $7$, which is $2^3 - 1$ itself.)
:::

:::try fibonacci
**The rabbits.** In the sequence $1, 1, 2, 3, 5, 8, 13, 21, 34, 55, \dots$ each number is the sum of the two before it. Call the $n$-th one $F_n$. Let $p$ be a prime other than $2$ and $5$. Show that $p$ divides $F_{p-1}$ if $p$ ends in $1$ or $9$, and $F_{p+1}$ if $p$ ends in $3$ or $7$.
+++ A hint
Let $u = -(\zeta^2 + \zeta^3)$ and $v = -(\zeta + \zeta^4)$ with the corners of the pentagon. Then $u + v = 1$ and $uv = -1$. So both solve $x^2 = x + 1$, and $F_n = \frac{u^n - v^n}{u - v}$.
+++ Another hint
What is $u^p$ up to $p$?
+++ Ours
We have $u - v = \zeta - \zeta^2 - \zeta^3 + \zeta^4 = g$ with $g^2 = 5$. The formula holds for $n = 1$. For $n = 2$ it gives $u + v = 1$. And because $u^{n+1} = u^n + u^{n-1}$, and $v$ does the same, it holds for all $n$.

Up to $p$ we have $u^p = -(\zeta^{2p} + \zeta^{3p})$, since $p$ is odd. If $p$ ends in $1$ or $9$, it leaves $1$ or $4$ on division by $5$, and this is $u$. If it ends in $3$ or $7$, it leaves $3$ or $2$, and this is $v$. In the same way $v^p$ is $v$ or $u$.

In the first case multiply $u^p = u$ by $-v$. As $-uv = 1$, one gets $u^{p-1} = 1$ up to $p$, and in the same way $v^{p-1} = 1$. In the second case $u^{p+1} = uv = -1$ and $v^{p+1} = -1$. So with $n = p - 1$ in the first case and $n = p + 1$ in the second, $g\,F_n = u^n - v^n = 0$ up to $p$. Multiply by $g$. Then $5F_n = 0$ up to $p$, so $p$ divides $5F_n$, and as $p \ne 5$ it divides $F_n$.
:::

:::try longrun
**How long can it go well?** For the prime $71$ the numbers $1, 2, 3, 4, 5, 6$ are all squares. For $311$ the first ten are. Let $p$ be an odd prime, and let $n$ be the smallest positive number that is not a square for $p$. Show that $n < 1 + \sqrt p$.
+++ A hint
Take the first multiple of $n$ that is larger than $p$, say $kn$. How large is $kn - p$?
+++ Another hint
Is $kn - p$ a square for $p$? What does that say about $k$?
+++ Ours
We have $1 < n < p$. Let $kn$ be the first multiple beyond $p$. As $p$ is a prime, $(k-1)n$ is not equal to $p$, so $(k - 1)n < p < kn$. So $kn - p$ is one of the numbers $1, \dots, n - 1$. These are squares for $p$. So $kn$ is a square for $p$. As $n$ is a nonsquare, $k$ is one too, and so $k \ge n$. Therefore $(n-1)^2 < (n - 1)n \le (k-1)n < p$.
:::

## Still open

**The values themselves.** We know which primes *divide* the numbers $x^2 - 5$. Is $x^2 - 5$ itself a prime infinitely often? It begins with $11, 31, 59, 139, 191, 251$. Nobody has proved that it goes on, neither here nor for $x^2 + 1$. In fact no polynomial of degree two or more with one variable is known to have infinitely many primes among its values.

**The first nonsquare.** We have seen that it is not much larger than $\sqrt p$. It is expected to be smaller than every fixed power of $p$, if $p$ is large. The best bound in the textbooks is a little more than the power $p^{0.152}$. If a more general form of the Riemann hypothesis is true, then the first nonsquare is at most a fixed multiple of $(\ln p)^2$, which is far less. [Nesmith Ankeny proved this](https://en.wikipedia.org/wiki/Quadratic_residue). In November and December 2026 two proofs of this form were announced, both found with the help of computer systems. Computers have checked them step by step, and mathematicians are now working to understand them.

**Other polynomials.** For $x^3 - 2$ there is a law with $u^2 + 27v^2$. What takes the place of the remainders for an arbitrary polynomial? There is a great plan of conjectures for it, which began with Robert Langlands in the 1960s. Parts of it are proved, and most of it is not.

:::answer 3
**Why do two primes know about each other?** Answer for the last time. Say where they meet, and what each of them does there.
:::

:::ours
**Our answer.** Because they do not meet in the question, but in a thing that belongs to both.

Whether $a$ is a square for $p$ is a sign, and for each odd prime $p$ there is only one sign that multiplies and is not always $1$. So it may be calculated wherever such signs turn up. One place is a pack of $p$ cards that is shuffled by $a$. If one lays $p \cdot q$ cards on a table with $p$ rows and $q$ columns, then $q$ shuffles in each column and $p$ shuffles in each row. Both shuffles lead to the same layout, and so they can differ only by the way from the rows to the columns. This way is a count of crossings, and it is odd only if both primes leave $3$ on division by $4$.

Another place is the polygon with $p$ corners. The root of $p^*$ is made of its corners. The prime $q$ moves the corners, by the same shuffle. It keeps the root or turns it over. If it keeps it, then the root can already be found among the remainders of $q$. So $p$ brings the root, and $q$ brings the motion.

For the motion only the remainder of $q$ matters. That is why the last digit of a prime with a hundred digits can decide what it divides. It works for all numbers that are made of corners of polygons, and it ends where the symmetries of the zeros can no longer be exchanged.
:::

:::found
- For each prime only one sign that multiplies, the sign of the squares
- That the sign of a shuffle is a power, by looking at all differences at once
- Which primes divide the numbers $x^2 + 1$, $x^2 - 2$, $x^2 - 3$ and $x^2 - 5$
- The law of reciprocity, from three ways to deal cards
- A calculation that needs no factors, and a test for primes with a coin
- That a number which is a square for every prime is a square
- The root of $5$ in the pentagon and of $-7$ in the heptagon
- The law without an exception, and the same idea for a cubic polynomial
- Where remainders stop deciding
:::
