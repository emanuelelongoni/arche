title: What can be paid
question: When does an infinite sum have a value, and may its terms be moved?
design: series
needs: fractions, inequalities, how to follow a proof; vectors in the plane, and a little chance
colour: #3f6212
form: chapters

# What can be paid
@ What amounts are there in a purse with infinitely many coins?

Somebody gives you a purse with infinitely many coins. There is one coin worth $\frac12$, one worth $\frac14$, one worth $\frac18$ and so on, each half as much as the one before. You may put as many of them on the table as you like, even infinitely many. Which amounts can you pay exactly?

:::piece pay
:::

*Choose an amount, and look which coins are taken. Then try the other purses.* The rule is simple. Go through the coins from the largest on, and take each one that still fits. With the first purse nothing is left over, or only what the coins still to come will cover. With the coins $1, \frac12, \frac13, \dots$ it is the same, and there you may even go far beyond $1$. With the third purse, $\frac13, \frac19, \frac1{27}, \dots$, something remains for most amounts, and no later coin helps.

What does it mean to put *infinitely many* coins on the table? Nobody can do it. But one can say what they are worth.

:::law The value
Let $a_1, a_2, a_3, \dots$ be positive numbers. If there is a number that no sum $a_1 + a_2 + \cdots + a_n$ exceeds, then the *value* $a_1 + a_2 + a_3 + \cdots$ is the least such number. If there is none, we say that the total is *endless*.
:::

That there is a least one is [the promise that the line has no gaps](Q:line-gaps). The finite sums rise and come as near to the value as one likes. The first purse is worth $1$ altogether: after $n$ coins there is $\frac1{2^n}$ missing.

:::try halves
Show that the purse $\frac12, \frac14, \frac18, \dots$ can pay each amount from $0$ to $1$. Are there amounts that it can pay in two ways?
+++ A hint
How much can be left over at most, after it has been decided about the first $n$ coins?
+++ Ours
Let $0 \le x < 1$. Go through the coins, and take each one that still fits. Claim: after $n$ coins the rest is less than $\frac1{2^n}$. This is so for $n = 0$. If the rest before the next coin is less than $\frac1{2^n}$, then either it is less than $\frac1{2^{n + 1}}$, and we do not take the coin, or we take the coin, and less than $\frac1{2^{n+1}}$ remains. So the rest becomes as small as one likes, and the coins taken are worth exactly $x$. For $x = 1$ take all coins.

Two ways: $\frac12$ is one coin, and also $\frac14 + \frac18 + \frac1{16} + \cdots$ The same is true for every sum of finitely many coins except $0$: replace the last coin by all those after it. No other amount has two ways. For suppose that two selections differ first at the coin $n$, and that the first one has it. Then it is worth at least as much as the second one. Equality holds only if the first takes nothing after the coin $n$ and the second takes everything.
:::

This is how computers write numbers. And it shows how strange infinite sums are. An amount can be paid completely, without any single coin being the last.

:::answer 0
A first answer, however rough. **When does an infinite sum have a value, and may its terms be moved?**
:::

:::read R:dev.ana.series.blocks.over-the-edge | How can one see whether a sum has a value?
A tower of books leans over the edge of a table, as far as one likes. There you find out how one decides, by blocks, which totals are endless.
:::

# When everything can be paid
@ Which purses can pay every amount?

What distinguishes the third purse from the first? Look at its first coin, $\frac13$. All the later ones together are worth $\frac19 + \frac1{27} + \cdots = \frac16$. So an amount between $\frac16$ and $\frac13$ is out of reach: with the first coin it is too much, and without it one does not get so far. A coin that is worth more than all the smaller ones together leaves a hole.

It is remarkable that nothing else can go wrong.

:::law No hole
Let the coins $a_1 \ge a_2 \ge a_3 \ge \cdots$ be positive and become as small as one likes. Each amount between $0$ and the total, or each amount at all if the total is endless, can be paid exactly if no coin is worth more than all the coins after it together.
:::

:::try kakeya
Prove it.
+++ A hint
Take each coin that still fits. If something remains in the end, look at the last coin that you did not take.
+++ Another hint
What if there is no last one that you did not take?
+++ Ours
*A coin that is worth more than all later ones leaves a hole.* Let $r_n$ be the total of the coins after $a_n$, and let $a_n > r_n$. A payment that contains one of the coins $a_1, \dots, a_n$ is worth at least $a_n$. All others are worth at most $r_n$. So nothing strictly between $r_n$ and $a_n$ can be paid, although it is less than the total.

*Otherwise everything can be paid.* Let $x$ be an amount, not larger than the total. Take each coin that still fits, and let $q \ge 0$ be what is left over in the end.

If infinitely many coins were not taken, then $q$ is smaller than each of them, since it was too small at that time and has only become smaller. As the coins become as small as one likes, $q = 0$.

If only finitely many were not taken, but at least one, let $a_n$ be the last of them. Then $q < a_n$, or more exactly, what was left at that time was smaller than $a_n \le r_n$. But after that all coins were taken, together $r_n$. This is more than there was. So this case does not occur.

If all were taken, $x$ is at least the total, so it is the total, and $q = 0$.
:::

If the total is endless, no coin can be worth more than all later ones. So *a purse with an endless total, whose coins become as small as one likes, can pay everything*. Take the coins $1, \frac12, \frac13, \frac14, \dots$ [Their total is endless](A:ana.series.harmonic). So every positive number is a sum of different fractions of this kind: also $\sqrt2$, also $\pi$, also a million. For $\pi$ the rule from above takes $1, \frac12, \frac13, \dots, \frac1{12}$, leaves out $\frac1{13}$, and goes on.

Even the primes are enough. [The sum of their reciprocals is endless](A:nt.primes.reciprocals), so every positive number can be paid with the coins $\frac12, \frac13, \frac15, \frac17, \frac1{11}, \dots$, each used at most once. And if somebody steals a thousand coins from the purse, or a million, nothing changes. What is left is still endless.

:::try egypt
Let $x$ be a fraction between $0$ and $1$, and pay it with the coins $1, \frac12, \frac13, \dots$, taking each one that still fits. Show that after finitely many coins nothing remains.
+++ A hint
Write what remains as a fraction, and watch the number above the line.
+++ Ours
Let $\frac pq$ remain, with $0 < \frac pq < 1$, and let $\frac1n$ be the next coin taken, so the largest with $\frac1n \le \frac pq$. Then $\frac1{n-1} > \frac pq$, so $q > p(n - 1)$, and
$$\frac pq - \frac1n = \frac{pn - q}{qn}, \qquad 0 \le pn - q < p .$$
So the number above the line becomes smaller with each coin, and after at most $p$ coins it is $0$. The coins are different, as they must be: what remains is less than $\frac1{n-1} - \frac1n = \frac1{n(n-1)}$, so it is less than $\frac1n$, and the coin $\frac1n$ would not fit again.
:::

This is how the scribes of ancient Egypt wrote fractions, as sums of different reciprocals. The rule from above is not always the shortest way, but it always ends.

One needs patience for large amounts. The total has no end, but it grows slowly.

:::piece patience
:::

:::try longwait
Show that one needs more than $2^{99}$ of the coins $1, \frac12, \frac13, \dots$ to pay $100$.
+++ A hint
Put the coins together in groups: $1$, then $\frac12$ and $\frac13$, then $\frac14$ to $\frac17$, and so on.
+++ Ours
The group that begins with $\frac1{2^k}$ and ends before $\frac1{2^{k+1}}$ has $2^k$ coins, and none of them is worth more than $\frac1{2^k}$. So it is worth at most $1$. The first $99$ groups have $2^{99} - 1$ coins and are worth at most $99$. With one coin more, one has the first $2^{99}$ coins, and they are worth at most $99 + \frac1{2^{99}}$. Any other $2^{99}$ coins are worth less. So they are not enough.
:::

:::try squares
Now the coins $1, \frac14, \frac19, \frac1{16}, \dots$, the reciprocals of the squares. [Their total is $\frac{\pi^2}6$](A:ana.series.basel), about $1.6449$. Which amounts can be paid?
+++ A hint
Compare $\frac1{n^2}$ with $\frac1{(n+1)^2} + \frac1{(n+2)^2} + \cdots$. The later sum is larger than
$$\frac1{(n+1)(n+2)} + \frac1{(n+2)(n+3)} + \cdots$$
+++ Ours
As $\frac1{k(k+1)} = \frac1k - \frac1{k+1}$, the sum in the hint is exactly $\frac1{n+1}$. So the coins after $\frac1{n^2}$ are worth more than $\frac1{n+1}$. For $n \ge 2$ we have $n^2 \ge n + 1$, so $\frac1{n^2} \le \frac1{n+1}$, and there is no hole. So the coins without the first one pay everything from $0$ to $\frac{\pi^2}6 - 1$, which is about $0.6449$. The first coin is worth more than all the others together. With it one gets everything from $1$ to $\frac{\pi^2}6$. So exactly the amounts in these two stretches can be paid, and nothing between them.
:::

If one allows only finitely many coins, then only fractions can be paid. One might expect that some fractions in the two stretches are difficult. But Ronald Graham proved in the 1960s that [every fraction in them, the upper ends left out, is a sum of finitely many different reciprocals of squares](https://arxiv.org/abs/2109.12217). So $\frac12$ is such a sum, and $\frac23$ is not.

# Purses full of holes
@ What does the set of all possible amounts look like?

If one coin leaves a hole, then it leaves many. For the coins $\frac13, \frac19, \frac1{27}, \dots$ each coin is worth twice as much as all later ones together. The first leaves the hole between $\frac16$ and $\frac13$. The second leaves one to the left of it, and one to the right, for it does not matter whether the first coin lies on the table. The third leaves four. What remains?

:::piece holes
:::

*Decide about one coin after the other, from top to bottom.* Each row shows where the amounts can lie that are still possible after so many decisions. In the end the stretches of all rows have to be laid over one another, and what lies in all of them is what can be paid.

:::try dust
Suppose that *each* coin is worth more than all the later ones together. Show that no amount can be paid in two ways, and that between any two different amounts that can be paid there is one that cannot. How much of the line do the payable amounts of the purse $\frac13, \frac19, \dots$ cover?
+++ A hint
Let two payments differ first at the coin $n$.
+++ Ours
Let $s$ be what both have paid with the first $n - 1$ coins, and let the second one take $a_n$ and the first one not. Then the first is worth at most $s + r_n$ and the second at least $s + a_n$, and $r_n < a_n$. So they are different.

Nothing strictly between $s + r_n$ and $s + a_n$ can be paid. For let a third payment be given. If its first $n - 1$ coins are the same, it is one of the two kinds just mentioned. If it differs from them first at an earlier coin, then by the same reason it is above both of our payments or below both. If it is above, it is larger than all payments that begin like ours, and so larger than $s + a_n$. If it is below, it is smaller than $s$.

For the purse $\frac13, \frac19, \dots$ there are $2^n$ stretches after $n$ decisions, each of the length $\frac1{2 \cdot 3^n}$. Together that is $\frac12\left(\frac23\right)^n$, and this becomes as small as one likes. So the payable amounts cover nothing that one could measure. And yet there are as many of them as there are sequences of yes and no, [more than fit into a list](A:top.trace.interval-uncountable).
:::

Such a set is called a *Cantor set*. One may think of dust. But two purses full of dust can make a full one.

:::try pairs
You have the coins $\frac13, \frac19, \frac1{27}, \dots$, and your friend has the same ones. Show that together you can pay each amount from $0$ to $1$.
+++ Ours
Together you have $\frac13, \frac13, \frac19, \frac19, \dots$ The coins after the second $\frac1{3^n}$ are worth twice $\frac1{2 \cdot 3^n}$, that is $\frac1{3^n}$. So neither of the two coins $\frac1{3^n}$ is worth more than all that come after it. There is no hole, and the total is $1$.
:::

So every number from $0$ to $1$ is a sum of two numbers from the dust, although the dust covers nothing.

## Neither the one nor the other

In 1914 Soichi Kakeya asked what sets of amounts can come out. If only finitely many coins are worth more than all that come after them, then the payable amounts are finitely many full stretches. If all but finitely many are, one gets a Cantor set. And if some are and some are not, again and again? Kakeya believed that infinitely many holes always make dust. He could not prove it, and said so. It is false.

:::law A purse that is both
Take the coins $\frac34, \frac24, \frac3{16}, \frac2{16}, \frac3{64}, \frac2{64}, \dots$ They can pay each amount from $\frac23$ to $1$. And yet there are holes as near to $0$ as one likes.
:::

:::try both
Prove it. Multiply everything by $4^k$, and look at the whole numbers that can be paid with the first $k$ pairs of coins. For $k = 1$ they are $0, 2, 3, 5$. What are they for $k = 2$?
+++ A hint
The numbers $0, 2, 3, 5$ leave all four remainders when they are divided by $4$.
+++ Another hint
Show that with $k$ pairs one gets all whole numbers from $\frac23(4^k - 1)$ to $4^k - 1$.
+++ Ours
*Holes.* After the first two coins the others are worth $\frac5{16} + \frac5{64} + \cdots = \frac5{12}$. This is less than the coin $\frac24$. So nothing between $\frac5{12}$ and $\frac12$ can be paid. The coins after the first $k$ pairs are the same as all of them, only $4^k$ times smaller. So there are holes between $\frac5{12 \cdot 4^k}$ and $\frac1{2 \cdot 4^k}$. An earlier coin does not help, since it is larger.

*A full stretch.* Let $A_k$ be the set of the whole numbers that one gets with $k$ pairs, after multiplying by $4^k$. Then $A_1 = \{0, 2, 3, 5\}$, and $A_{k+1}$ consists of the numbers $4a + e$ with $a$ in $A_k$ and $e$ in $A_1$. Let $u_k = \frac23(4^k - 1)$, so $u_1 = 2$ and $u_{k+1} = 4u_k + 2$. We claim that $A_k$ contains all whole numbers from $u_k$ to $4^k - 1$. For $k = 1$ these are $2$ and $3$. Let it hold for $k$, and let $4u_k + 2 \le m \le 4^{k+1} - 1$. Choose $e$ from $0, 2, 3, 5$ with the same remainder as $m$, and let $a = \frac{m - e}4$. If the remainder is $2$ or $3$, then $m \ge 4u_k + 2$, or $m \ge 4u_k + 3$, gives $a \ge u_k$. If it is $0$ or $1$, then $m \ge 4u_k + 4$, or $m \ge 4u_k + 5$, and again $a \ge u_k$. And $a \le \frac m4 < 4^k$. So $a$ is in $A_k$, and $m$ in $A_{k+1}$.

Now let $\frac23 \le x \le 1$. For each $k$ there is a payment with $k$ pairs that differs from $x$ by at most $\frac1{4^k}$. So $x$ has payable amounts as near as one likes. In the picture it lies in the stretches of each row. That is enough: decide about one coin after the other, each time so that there are still payable amounts as near to $x$ as one likes. After all decisions the amount on the table is $x$.
:::

This purse was found by John Guthrie and John Nymann. They also showed, in 1988, that there is no further surprise: [finitely many full stretches, dust, or a mixture like this one](https://arxiv.org/abs/2512.17285), and that is all. Later it was found that all mixtures look alike, if one may stretch the line here and there. But if somebody gives you a purse, it may be very hard to say of which kind it is.

:::answer 1
A sum of positive numbers is something like a payment. **When does an infinite sum have a value, and may its terms be moved?** Compare with your first answer.
:::

# With debts
@ What happens if one throws a coin for each sign?

So far each coin was used or not used. Now all are used, but for each one it is decided whether you get it or give it away. The sum is $\pm a_1 \pm a_2 \pm a_3 \pm \cdots$, and its value is the number that its finite beginnings approach, if there is one.

If the total $T$ is finite, this is nothing new. To get all the coins $T$ and then to give some back, each of them twice, is the same as to choose signs. So one gets $T - 2x$ for all amounts $x$ that can be paid.

If the total is endless, and the coins become as small as one likes, then a new freedom arises.

:::try anysign
Let $a_1, a_2, a_3, \dots$ be positive, let their total be endless, and let them approach $0$. Let $x$ be any real number. Show that the signs can be chosen so that $\pm a_1 \pm a_2 \pm a_3 \pm \cdots$ has the value $x$.
+++ A hint
Always go towards $x$.
+++ Ours
If the sum so far is at most $x$, choose plus, otherwise minus. As the total is endless, one passes $x$ again and again, in one direction and in the other. In the step in which one passes $x$, one gets no farther away from it than the last coin is worth. In every other step one comes nearer, or stays on the same side at a smaller distance. So after a passage the distance is never larger than the largest coin since then. As the coins become as small as one likes, the sums approach $x$.
:::

And if you do not choose at all? Throw a fair coin for each sign.

:::piece throws
:::

*Throw some times for each kind of coins.* With $\frac1n$ all the paths come to rest, each one somewhere else. With $\frac1{\sqrt n}$ they do not seem to. In both cases the total of the coins is endless. Something else decides.

:::try meansquare
Take the first $n$ coins and all $2^n$ choices of signs. Show that the average of the squares of the $2^n$ sums is $a_1^2 + a_2^2 + \cdots + a_n^2$.
+++ A hint
Multiply out. What is the average of $\pm a_i \cdot \pm a_j$ for $i \ne j$?
+++ Ours
The square of $\pm a_1 \pm \cdots \pm a_n$ is the sum of all $a_i^2$ and of the products $2\,(\pm a_i)(\pm a_j)$ with $i < j$. For half of the choices the two signs are equal, and for the other half they are different. So the products cancel in the average, and the squares remain.
:::

So a random sum is typically about as large as $\sqrt{a_1^2 + \cdots + a_n^2}$. It is the theorem of Pythagoras, as if each new coin were laid down at a right angle to all the others. For the coins $\frac1n$ the sum of the squares is $\frac{\pi^2}6$, for the coins $\frac1{\sqrt n}$ it is endless.

:::law Signs at random
Let the sum $a_1^2 + a_2^2 + a_3^2 + \cdots$ be finite, and let the signs be chosen by independent throws of a fair coin. Then $\pm a_1 \pm a_2 \pm a_3 \pm \cdots$ [has a value with probability $1$](A:prob.limits.random-signs).
:::

For coins that become as small as one likes this is exactly the border. If the squares have an endless total, then the random sum has a value [with probability $0$](https://en.wikipedia.org/wiki/Kolmogorov%27s_three-series_theorem).

So $1 + \frac12 + \frac13 + \cdots$ is endless only because all signs agree. Among all ways to give signs to these numbers, those without a value are the exception. There are infinitely many of them, but nobody would meet one by accident.

## How much can pile up?

If the coins are not small, there is no value. But one can ask how the finite sums are spread. Take $n$ coins, each worth at least $1$, and throw for the signs. Can one choose the coins so cleverly that many of the $2^n$ sums fall into one short stretch?

:::try pile
Let $a_1, \dots, a_n \ge 1$. Show that a stretch of the length $2$, without its right end, contains at most $\binom n{\lfloor n/2\rfloor}$ of the sums $\pm a_1 \pm \cdots \pm a_n$, counted once for each choice of signs.
+++ A hint
Describe a choice by the set of the coins with the sign plus. What happens to the sum if this set becomes larger?
+++ Another hint
[Sperner's theorem](A:comb.order.sperner): if none of the given subsets of a set with $n$ members contains another one, there are at most $\binom n{\lfloor n/2\rfloor}$ of them.
+++ Ours
If the set of the plus signs grows by one coin or more, then the sum grows by at least $2 \cdot 1 = 2$. So two sums in the same stretch belong to two sets of which neither contains the other. By Sperner's theorem there are at most $\binom n{\lfloor n/2\rfloor}$ such sets. If all coins are worth $1$, so many sums are indeed equal, namely all those with $\lfloor n/2\rfloor$ plus signs.
:::

For $n = 100$ this is less than $8$ per cent of all choices. So chance cannot be made to agree with itself, whatever coins one takes. The question comes from John Littlewood and Cyril Offord, and [the short answer from Paul Erdős](A:comb.order.littlewood-offord).

:::try uniform
Throw a coin for each sign in $\pm\frac12 \pm \frac14 \pm \frac18 \pm \cdots$ Here there is always a value, between $-1$ and $1$. How probable is it that the value lies between $u$ and $v$, if $-1 \le u < v \le 1$?
+++ A hint
What are the $2^n$ possible sums of the first $n$ coins?
+++ Ours
The sums of the first $n$ coins are $-1 + \frac1{2^n}, -1 + \frac3{2^n}, \dots, 1 - \frac1{2^n}$, equally spaced, each for exactly one choice of signs. What comes after them is at most $\frac1{2^n}$ in size. So the value lies in one of $2^n$ equal stretches of the length $\frac2{2^n}$, each with the same probability. As $n$ grows, one sees that the probability is the length of the stretch divided by the whole length, so $\frac{v - u}2$. No place is preferred.

With the coins $\frac13, \frac19, \dots$ instead, the value always lies in a dust of total length $0$. The same throws, only other coins.
:::

## A golden purse

What lies between the two? Let each coin be worth $q$ times the one before, so $q, q^2, q^3, \dots$ with $0 < q < 1$.

:::try ratio
For which $q$ can this purse pay every amount up to its total?
+++ Ours
The coins after $q^n$ are worth $q^{n+1} + q^{n+2} + \cdots = q^n \cdot \frac q{1-q}$. This is at least $q^n$ exactly if $q \ge 1 - q$, so if $q \ge \frac12$. If $q < \frac12$, each coin leaves a hole, and there is only dust.
:::

So for $q > \frac12$ everything can be paid, and most amounts in many ways. One might think that with random signs the value is then spread even more smoothly than for $q = \frac12$. But look at the golden purse. In it $q = \frac{\sqrt5 - 1}2 = 0.618\dots$, and this number satisfies $1 = q + q^2$. So each coin is worth exactly as much as the next two together. Whoever exchanges one for two has the same amount. So many choices fall on the same place.

:::try golden
Let $\varphi = \frac1q = 1.618\dots$, so $\varphi^2 = \varphi + 1$. Show that with the first $n \ge 1$ coins of the golden purse one can pay at most $7\varphi^n$ different amounts, although there are $2^n$ choices.
+++ A hint
Multiply by $\varphi^n$. You get a sum of different powers $1, \varphi, \dots, \varphi^{n-1}$, and this is $a + b\varphi$ with whole numbers $a$ and $b$. What happens if you put the other solution of $x^2 = x + 1$ for $\varphi$, namely $\psi = -0.618\dots$?
+++ Ours
With $\varphi^2 = \varphi + 1$ each power of $\varphi$ is $a + b\varphi$ with whole numbers $a, b$, and so is each amount $A$ after multiplying by $\varphi^n$. The same calculation with $\psi$ gives $B = a + b\psi$, the sum of the same powers of $\psi$. Now $0 \le A < \varphi^n(q + q^2 + \cdots) = \varphi^{n+1}$. And $B$ is less than $1 + \psi^2 + \psi^4 + \cdots = \varphi$ and larger than $\psi + \psi^3 + \cdots = -1$.

As $A - B = b(\varphi - \psi) = b\sqrt5$, the number $b$ lies in a stretch of the length $\frac{\varphi^{n+1} + \varphi + 1}{\sqrt5}$. This leaves at most $\frac{\varphi^{n+1} + \varphi + 1}{\sqrt5} + 1$ values for $b$. For each $b$ the number $a = B - b\psi$ lies in a stretch of the length $\varphi + 1 < 3$, and this leaves at most $3$ values. Together there are at most $2.2\,\varphi^n + 6.6$ amounts, and this is at most $7\varphi^n$ for $n \ge 1$.
:::

So on average more than $\frac17\left(\frac2\varphi\right)^n$ choices fall on each place, and this grows without bound. In 1939 Paul Erdős showed what becomes of it in the limit: the random value $\pm q \pm q^2 \pm q^3 \pm \cdots$ has [no density at all](https://arxiv.org/abs/2612.39357). It lies with probability $1$ in a set of the total length $0$, although no stretch between the smallest and the largest value is left out. For almost all $q$ between $\frac12$ and $1$ this does not happen, as Boris Solomyak proved in 1995. But for which exactly? For decades one knew only the reciprocals of certain whole algebraic numbers, the golden one among them. [In October 2026 further ones were found](https://github.com/openai/math/blob/main/CONTENTS.md), number 153 of the collection.

# The order counts
@ What changes if the same payments come in another order?

With positive coins the order does not matter. The value is the least number that no finite sum exceeds, and finite sums do not know in what order they were made. With debts it is different. You are given $1$, give back $\frac12$, are given $\frac13$, give back $\frac14$, and so on. That leads to $0.693\dots$, the logarithm of $2$. Now let the same payments come in another rhythm, for example always one gift and then four returns.

:::piece rhythm
:::

*Choose how many gifts and how many returns come in turn.* No payment is left out, and none comes twice. But the value changes. Whoever gets the gifts earlier is ahead, and this advantage does not melt away, although each single payment becomes tiny.

:::try pattern
Let $p$ gifts and $q$ returns come in turn, so that first the gifts $1, \frac13, \frac15, \dots, \frac1{2p - 1}$ come, then the returns $\frac12, \dots, \frac1{2q}$, and so on. Show that the value is
$$\log 2 + \tfrac12\log\tfrac pq .$$
You may use that $H_n = 1 + \frac12 + \cdots + \frac1n$ differs from $\log n$ by a number that [approaches a fixed value $\gamma$](A:ana.integral.integral-test).
+++ A hint
After $m$ rounds you have received the first $pm$ gifts and given the first $qm$ returns. Write both with $H$.
+++ Ours
The first $k$ gifts are $1 + \frac13 + \cdots + \frac1{2k-1} = H_{2k} - \frac12H_k$, and the first $k$ returns are $\frac12H_k$. After $m$ rounds one has
$$H_{2pm} - \tfrac12H_{pm} - \tfrac12H_{qm} .$$
Put $\log n + \gamma$ for $H_n$, with an error that approaches $0$. The number $\gamma$ cancels, and there remains
$$\log(2pm) - \tfrac12\log(pm) - \tfrac12\log(qm) = \log 2 + \tfrac12\log\tfrac pq .$$
Between two rounds the sum changes by at most $p + q$ payments, each of which becomes as small as one likes.
:::

With one gift and four returns the value is $\log 2 - \frac12\log 4 = 0$. The same payments, and in the end you have nothing. So it is the *rhythm* that is paid for. If one gets the gifts four times as often as the returns, one is ahead by the logarithm of $2$, however late one looks.

:::law Two kinds of sums
Let $a_1 + a_2 + a_3 + \cdots$ have a value, with positive and negative numbers. If the sizes $|a_1| + |a_2| + \cdots$ have a finite total, then the sum has [the same value in each order](A:ana.series.rearrangement). If the total of the sizes is endless, then for each real number there is [an order with this value](A:ana.second-proofs.rearrangement).
:::

The second part was found by Bernhard Riemann. The way to it is the one that we have just used for the signs. The gifts have an endless total, and so have the returns, for if one of them were finite, the other could not be endless, as the sum has a value. Take gifts until you are above the number that you want, then returns until you are below, then gifts again. All payments get their turn, and as they become small, you close in on the number.

There is nothing between the two kinds. Either the order never matters, or it can do everything.

:::read R:dev.ana.series.rearrangement.the-head-start | May the terms of an infinite sum be moved?
Two friends get the same payments in a different order, and one ends up with half as much again as the other. There you find why finite totals of the sizes forgive every order.
:::

# Arrows
@ What can the order do if payments have a direction?

Someone who trades in two currencies has payments with two entries, so arrows in the plane. If one adds up finitely many arrows, one arrives at the same point in each order. But the way there is different. Here are ten arrows of the length $1$ that lead back to the start.

:::piece arrows
:::

*Press the end of an arrow to go along it.* Can you lay all ten one after the other and never leave the circle? In the order in which they are given one goes far away.

On a line, with numbers instead of arrows, there is a simple rule.

:::try onaline
Let finitely many numbers with the sum $0$ be given, each between $-1$ and $1$. Put them in an order so that all sums on the way lie between $-1$ and $1$.
+++ Ours
If the sum so far is $s \le 0$, then the remaining numbers have the sum $-s \ge 0$. So if any are left, one of them is not negative. Take it. The new sum is at least $s$ and at most $s + 1 \le 1$. If $s > 0$, there is a negative one among the remaining numbers. Take it. The new sum is less than $s$ and at least $s - 1 > -1$. So one never leaves the stretch.
:::

:::law Short arrows in a good order
Let $d \ge 1$, and let finitely many arrows in $d$ dimensions, each of length at most $1$, have the sum $0$. Then [they can be ordered so that one is never more than $d$ away from the start](A:ana.second-proofs.steinitz-lemma).
:::

:::try steinitz
Prove it for the plane, so for $d = 2$ and $n \ge 2$ arrows. Choose the order from the end: which arrow may come last, which one before it?
+++ A hint
Give weights to the arrows, between $0$ and $1$. Suppose that $k$ arrows are still there, and that they have weights with the sum $k - 2$, for which the weighted sum of the arrows is $0$. How far from $0$ can the sum of these $k$ arrows be?
+++ Another hint
Lower the sum of the weights to $k - 3$. There are three equations for $k$ weights. Move the weights as far as the equations allow, until as many as possible are $0$ or $1$. Then one of them is $0$.
+++ Ours
Call a set of $k \ge 2$ arrows *good* if there are weights $w_v$ with $0 \le w_v \le 1$ for its arrows $v$, such that $\sum w_v = k - 2$ and $\sum w_v v = 0$.

*A good set has a short sum.* For $\sum v = \sum (1 - w_v) v$, and the numbers $1 - w_v$ are not negative and have the sum $2$. As no arrow is longer than $1$, the length is at most $2$.

*The set of all $n$ arrows is good.* Take the weight $\frac{n - 2}n$ for each one.

*From a good set with $k \ge 3$ arrows one can take one away so that a good one remains.* Multiply all weights by $\frac{k - 3}{k - 2}$. Now their sum is $k - 3$, and still $\sum w_v v = 0$. These are three equations, one for the sum and two for the coordinates. As long as at least four weights lie strictly between $0$ and $1$, there is a direction in which one can change these four without violating the equations. Go in this direction until one of them becomes $0$ or $1$. Repeat this until at most three weights lie strictly between. If none of the weights were $0$, then at least $k - 3$ of them would be $1$. If exactly $k - 3$ are $1$, the three others are positive, and the sum is more than $k - 3$. If more than $k - 3$ are $1$, the sum is also too large. So some weight is $0$. Take away this arrow. The others keep their weights, and $k - 1$ arrows have weights with the sum $(k - 1) - 2$.

So we get good sets with $n, n - 1, \dots, 2$ arrows, each contained in the one before. Put the arrows in the order in which they come in if one reads this backwards. After $k \ge 2$ steps one stands at the sum of a good set, at most $2$ away. After one step one is at most $1$ away.
:::

The astonishing thing is what the bound does not depend on. A million arrows in the plane do not need more room than ten: a circle with the radius $2$ is enough. In fact in the plane the radius $\frac{\sqrt5}2 = 1.118\dots$ is enough, [as Wojciech Banaszczyk found](https://arxiv.org/abs/2505.09465), and nothing smaller. What is the right bound in $d$ dimensions? Viktor Bergström supposed in 1931 that it grows only like $\sqrt d$. For more than ninety years nobody could prove it. [In September 2026 a proof appeared](https://github.com/openai/math/blob/main/CONTENTS.md), number 97 in a large collection of new results.

This is more than a game. If work has to be sent through several machines, and none of them may wait for long or have too much in store, then one is looking for such an order.

## Always turning

:::try turning
Walk $1$ step, turn by a fixed angle, walk $\frac12$, turn by the same angle, walk $\frac13$, and so on. The way is endless. Show that you nevertheless arrive somewhere, if the angle is not a multiple of the full turn.
+++ A hint
First let all steps have the length $1$. How far can you get then?
+++ Another hint
Let $e_n$ be the direction of the step number $n$, and $U_n = e_1 + \cdots + e_n$. Write $e_n = U_n - U_{n-1}$, and collect what belongs to the same $U_n$.
+++ Ours
With steps of equal length one walks on a circle: all the points $U_0 = 0, U_1, U_2, \dots$ lie on it, since each step is the one before, turned. (If the angle is half a turn, one goes to and fro between two points.) So there is a bound $R$ with $|U_n| \le R$ for all $n$.

Now let the steps have the lengths $a_1 \ge a_2 \ge \cdots$, approaching $0$. For $M \le N$
$$\begin{aligned}\sum_{n=M}^N a_n e_n = {}&a_N U_N - a_M U_{M-1}\\ &+ \sum_{n=M}^{N-1} (a_n - a_{n+1})\,U_n .\end{aligned}$$
The numbers $a_n - a_{n+1}$ are not negative and have the sum $a_M - a_N$. So the length is at most $R\,(a_N + a_M + a_M - a_N) = 2Ra_M$. From the step $M$ on one gets no farther than $2Ra_M$ from the place where one is, and this approaches $0$. So the places have a limit.
:::

If the angle is half a turn, this is the sum $1 - \frac12 + \frac13 - \cdots$ again. If it is the full turn, all steps go in the same direction, and one never arrives. It is enough to turn by one degree each time, and the endless way has an end.

## All values of one sum

With infinitely many arrows one can now ask Riemann's question again. A sum of arrows has a value. Which other points can it reach in another order? On the line the answer was: one point, or all.

:::law A point, a line, a plane
Let the sum of infinitely many arrows in the plane have a value. The points that it reaches in all the orders in which it has a value are [a single point, or a whole line, or the whole plane](A:ana.second-proofs.levy-steinitz).
:::

It is never two points, or a stretch, or a disc. Paul Lévy found this in 1905, and Ernst Steinitz gave a complete proof in 1913, for any number of dimensions. For this he needed the finite arrows above: one cuts the infinite sum into pieces and must keep each piece from running away.

:::try planes
Which of the three is it for the following sums? The signs are alternately plus and minus.
1. $\pm\left(\frac1n, \frac1n\right)$
2. $\pm\left(\frac1{n^2}, \frac1{2^n}\right)$
3. East by $1$, north by $1$, west by $\frac12$, south by $\frac12$, east by $\frac13$, north by $\frac13$, west by $\frac14$, and so on.
+++ A hint
Look for directions in which nothing can change: numbers $u$ and $v$ such that the sizes of $ux + vy$, over all arrows $(x, y)$, have a finite total.
+++ Ours
1. *A line.* All arrows lie on the line $x = y$. On it the sum is $1 - \frac12 + \frac13 - \cdots$ in both coordinates, and by Riemann each number can be reached. So one gets all points $(t, t)$.

2. *A point.* In both coordinates the sizes have a finite total. So neither of them changes in any order.

3. *The plane.* The east and west arrows are the payments $1 - \frac12 + \frac13 - \cdots$, and so are the north and south ones. Order the first kind so that they lead to $s$, and the second kind so that they lead to $t$. Then take one arrow of the first kind and one of the second in turn. This leads to $(s, t)$.
:::

# Without any order
@ Can one add without saying what comes first?

If the order makes so much trouble, one can try to do without it. Suppose that there is a number for each member of some set, without a first and a second. What should their sum be?

:::law A sum without order
Let a number $a_i$ be given for each $i$ in a set $I$. The sum *has the value $S$ without order* if for each $\varepsilon > 0$ there is a finite part $F$ of $I$, such that the sum over each finite part that contains $F$ differs from $S$ by less than $\varepsilon$.
:::

It says: a certain finite part is important, and whatever one adds to it no longer matters much. For real numbers this happens [exactly if the sizes have a finite total](A:top.filters.unordered-sums), so if there is a bound that no finite sum of sizes exceeds. We are in the first of the two kinds, and Riemann's freedom is gone.

:::try countable
Let $a_i$ be positive for each $i$ in $I$, and let no finite sum exceed the number $B$. Show that the members of $I$ can be written in a list. So a sum over more than a list, with all its terms positive, is always endless.
+++ A hint
How many $i$ can there be with $a_i \ge \frac1{100}$?
+++ Ours
There are at most $100B$ of them, for otherwise finitely many of them would have a sum above $B$. In the same way for each $n$ only finitely many $i$ have $a_i \ge \frac1n$. Each $a_i$ is positive, so it is at least $\frac1n$ for some $n$. Write down first those for $n = 1$, then the new ones for $n = 2$, and so on.
:::

So nobody can give a positive weight to each point of the line and have a finite total. If one wants to say how probable the single points of a stretch are, and all are to be alike, there remains only $0$ for each of them.

## At right angles

In the plane and in space the same is true: a sum of arrows without order has a value exactly if the lengths have a finite total, since one can look at the coordinates one by one. Must it be so?

Take infinitely many directions, each at a right angle to all others. For this one needs a space of infinitely many dimensions. Its points are the rows $(x_1, x_2, x_3, \dots)$ of numbers whose squares have a finite total, and the length of a row is the square root of this total. The arrow number $n$ has the length $a_n$ and points in the direction number $n$: it is $a_n$ at the place $n$ and $0$ elsewhere.

:::try perpendicular
Let $a_1, a_2, \dots$ be positive. Show that these arrows have a sum without order exactly if $a_1^2 + a_2^2 + \cdots$ is finite. Find an example in which the lengths have an endless total.
+++ A hint
If there is a value, what is it? How far is a finite sum from it?
+++ Ours
Let the total of the squares be finite. Then $s = (a_1, a_2, a_3, \dots)$ is a point of the space. The sum over a finite part $G$ has the entry $a_n$ for $n$ in $G$ and $0$ elsewhere. So the square of its distance from $s$ is the sum of all $a_n^2$ with $n$ not in $G$. If $G$ contains the numbers up to $N$, this is at most $a_{N+1}^2 + a_{N+2}^2 + \cdots$, and that is as small as one likes for large $N$.

Conversely, let there be a value $s$. Each large finite sum has the entry $a_n$ at the place $n$, and comes as near to $s$ as one likes. So the entry of $s$ is $a_n$ as well. As $s$ is a point of the space, the squares have a finite total.

For $a_n = \frac1n$ the lengths have an endless total, and the squares have the total $\frac{\pi^2}6$.
:::

So here an endless walk has an end, in each order, although the way is infinitely long. One turns at each step at a right angle to everything before, and gets less and less far. The condition is the same as for random signs, and this is no accident. Signs that are independent of each other behave on average like arrows at right angles. For both, the square of the whole is the sum of the squares.

In 1950 Aryeh Dvoretzky and Claude Ambrose Rogers [showed that this is always so](https://en.wikipedia.org/wiki/Unconditional_convergence). In every space with infinitely many dimensions in which nothing is missing, however lengths are measured there, some sum has a value in each order, although its lengths have an endless total. Only in finitely many dimensions are the two the same.

:::read R:dev.top.filters.unordered-sums.no-first-term | Can one add without a first term?
There the sum without order is a limit of a more general kind. One goes forward not from number to number but from finite part to finite part.
:::

:::answer 2
Now there are payments with signs, with directions, and without an order. **When does an infinite sum have a value, and may its terms be moved?** Which quantity decides?
:::

# Your turn
@ What helps here?

You have the rule of taking what fits, the step towards a goal, the sum of squares, and the comparison of a coin with all that come after it. In each of the following problems you have to choose.

## Four problems

:::try heirs
**Three heirs.** The coins $\frac12, \frac14, \frac18, \dots$ are to be divided among three heirs, so that each gets the same amount. Show that this is impossible. Then show that it can be done if there are two coins of each kind.
+++ A hint
Who gets the coin $\frac12$?
+++ Ours
The total is $1$, so each would get $\frac13$. But whoever gets the coin $\frac12$ has more than that.

With two coins of each kind the total is $2$, and each has to get $\frac23$. Two of the heirs take one coin of each of the kinds $\frac12, \frac18, \frac1{32}, \dots$ That is $\frac12 \cdot \frac1{1 - \frac14} = \frac23$ for each. For the third there remain two coins of each of the kinds $\frac14, \frac1{16}, \dots$, and that is $2 \cdot \frac14 \cdot \frac1{1 - \frac14} = \frac23$.
:::

:::try factorial
**Never a fraction.** Take the coins $\frac1{1!}, \frac1{2!}, \frac1{3!}, \dots$, where $n! = 1 \cdot 2 \cdots n$. Show that an amount that is paid with infinitely many of them is never a fraction.
+++ A hint
Suppose that it is $\frac pq$, and multiply by $q!$. What becomes of the coins up to $\frac1{q!}$? How much are the others worth?
+++ Ours
Let the amount be $x = \frac pq$ with whole numbers $p, q \ge 1$. Then $q!\,x$ is a whole number, and $q!$ times each coin up to $\frac1{q!}$ is a whole number too. So $q!$ times the sum of the coins used after $\frac1{q!}$ is a whole number. It is positive, since infinitely many coins are used. But it is at most
$$\begin{aligned}\frac1{q+1} &+ \frac1{(q+1)(q+2)} + \cdots\\ &< \frac1{q+1} + \frac1{(q+1)^2} + \cdots = \frac1q \le 1 .\end{aligned}$$
There is no whole number strictly between $0$ and $1$.
:::

:::try everypart
**Each part.** The sum $a_1 + a_2 + a_3 + \cdots$ of real numbers has the property that each choice of infinitely many of its terms, in the given order, has a value too. Show that the sizes have a finite total.
+++ Ours
Suppose that $|a_1| + |a_2| + \cdots$ is endless. Then the positive terms alone have an endless total, or the negative terms alone. For if both totals were finite, the total of the sizes would be finite too. Choose just these terms. There are infinitely many of them, and their sum has no value. This contradicts the property.
:::

:::try everywhere
**Everywhere at once.** Put the payments $1, -\frac12, \frac13, -\frac14, \dots$ in an order in which the sums have no value, but come as near as one likes to *each* real number, again and again.
+++ A hint
A list of goals. Each goal has to occur again and again.
+++ Ours
Write a list $t_1, t_2, t_3, \dots$ of fractions in which each fraction occurs infinitely often. Do the following for $k = 1, 2, 3, \dots$ First take the first payment that has not been used. Then go towards $t_k$: take gifts not yet used, in their order, as long as you are below $t_k$, or returns, as long as you are above, until you have reached or passed $t_k$. This happens, since the gifts that are left have an endless total, and so have the returns. If you are at $t_k$ already, do nothing.

Each payment is used at some time, since at the beginning of each step the first unused one is taken. Whenever a goal has been reached or passed, the distance to it is at most the last payment. In the step $k$ this payment may be the one taken at the beginning of the step, but all payments become as small as one likes, as each is used only once. So near each fraction there are, again and again, sums as near as one likes, and with the fractions one is near to all real numbers. As the sums come near to different numbers again and again, they have no value.
:::

## Still open

**Which kind?** Somebody writes down the coins of a purse with a finite total. Are the payable amounts full stretches, dust, or the mixture? Kakeya's comparison decides only if from some place on each coin leaves a hole or none does. Otherwise no general way is known. [A survey of December 2025](https://arxiv.org/abs/2512.17285) collects problems of this kind that have resisted several attempts.

**A sum over the primes.** Let $p_1 = 2, p_2 = 3, p_3 = 5, \dots$ be the primes. Has the sum
$$-\frac1{p_1} + \frac2{p_2} - \frac3{p_3} + \frac4{p_4} - \cdots$$
a value? Paul Erdős asked this. The terms become as small as one likes, but not in a regular way. Terence Tao showed in 2023 that [there is a value if a certain conjecture on the distribution of the primes is true](https://arxiv.org/abs/2308.07205). Without it, [the question was open in December 2026](https://zenodo.org/records/24732143).

**One less than a factorial.** The coins $\frac1{n!}$ never pay a fraction with infinitely many coins. Now take $\frac1{n! - 1}$ for $n = 2, 3, 4, \dots$, all of them together. That is $1 + \frac15 + \frac1{23} + \frac1{119} + \cdots$ Is this a fraction? [Nobody knows](https://terrytao.wordpress.com/2024/11/27/on-several-irrationality-problems-for-ahmes-series/), although one can calculate as many of its digits as one likes. The proof above needs that the denominators divide each other, and these do not.

:::answer 3
**When does an infinite sum have a value, and may its terms be moved?** Answer for the last time. Say what decides, for positive terms, for signs, and for arrows.
:::

:::ours
**Our answer.** If all terms are positive, their sum has a value as soon as the finite sums stay below some bound, and the order does not matter at all. Then one can also leave out terms at will. Which amounts one gets in this way depends on a simple comparison: does a coin weigh more than all that come after it?

With signs, the total of the sizes decides about the order. If it is finite, each order gives the same value. If it is endless and there is a value, then this value belongs to the order, and for real numbers another order gives any value one likes. For arrows in the plane one gets a point, a line, or everything.

Whether there is a value is another question than whether the sizes have a finite total. With random signs the sum of the squares decides, and so it is for arrows at right angles. In finitely many dimensions a sum with a value in each order has a finite total of lengths, and in infinitely many it need not.

What is lost in the step from finite to infinite sums is only one thing. A finite sum has an end, at which everybody has been paid. An infinite one has only a limit, and the limit remembers who was ahead.
:::

:::found
- What the value of an infinite sum of positive numbers is
- When a purse with infinitely many coins can pay every amount up to its total
- That payable amounts can also be dust, or full stretches with infinitely many holes around them
- That with an endless total, and terms that become as small as one likes, one can reach any number by choosing the signs
- That the sum of the squares decides whether random signs lead to a value
- That another order can change a value, by how much for a regular rhythm, and when it cannot
- That short arrows with the sum zero can be ordered so that one never goes far
- That at right angles a sum can have a value in every order, although its lengths have an endless total
:::
