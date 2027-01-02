title: All of it in one line
question: What does a power series remember of a sequence?
design: series-memory
needs: polynomials and fractions; the series of 1/(1 - x); for one chapter the exponential function and derivatives
colour: #6b3a1f
form: chapters

# Two rare words
@ If two words are equally frequent, does one wait for them equally long?

Toss a coin again and again, and write down H for heads and T for tails. Wait until HT appears, heads and directly after it tails. Another time wait until HH appears. Both have the chance $\frac14$ at every place. And yet one waits for HT four tosses on average, and for HH six.

Write down all words of length $n$ in which HT does *not* occur. After a T there may be an H, but after an H never again a T. So these are TT…T HH…H, and there are $n + 1$ of them. In which words does HH not occur? For $n = 3$ these are HTH, HTT, THT, TTH, TTT. That is five, and for $n = 10$ there are $144$, and only $11$ without HT.

:::piece avoid
:::

*Put a word together.* The strip shows how it can overlap with itself, and the table how many words of each length do without it. Which words of three letters are avoided most often?

What is special about HH? It can overlap with itself. In HHH it stands twice. So its appearances come in crowds, and since in all there are just as many as of HT, there must be longer gaps between the crowds.

Can one calculate this, for every word at once? Here is a means that seems too simple. Let $a_n$ be how many words of length $n$ do without a given word $w$. Write all these numbers into one line:
$$S = a_0 + a_1 x + a_2 x^2 + a_3 x^3 + \cdots$$
Nobody puts in a number for $x$ at first. The $x^n$ only holds the place. Every word of length $n$ that does without $w$ gives one $x^n$, and $S$ is the sum over all of them. Such lines can be added and multiplied like polynomials, and if the first term is not $0$, one can divide by them.

Let $w$ have $k$ letters. Besides $S$ we need $F$, the same sum for the words in which $w$ occurs *for the first time at the very end*.

:::try equation
Show that $1 + 2x\,S = S + F$.
+++ A hint
Take a word without $w$ and add one more letter.
+++ Ours
On the left stand the empty word and all words that one gets from a word without $w$ by adding one letter. There are two letters, and each makes the word longer by one, so this is $2x\,S$. What kind of words are these? Either $w$ still does not occur, and then the word belongs to $S$. Or it occurs now, for the first time and at the end, and the word belongs to $F$. And every word in $S$ and $F$ is obtained in exactly one way.
:::

For a second equation append not one letter, but the whole word $w$. Then it certainly occurs. But perhaps it has already occurred before the end!

A number $\ell$ with $1 \le \ell \le k$ is called an *overlap* of $w$ if the last $\ell$ letters of $w$ are the same as the first $\ell$. So $k$ itself is always one. HH has the overlaps $1, 2$, and HT only $2$. Put
$$c = \text{the sum of } x^{k - \ell} \text{ over all overlaps } \ell .$$
So $c = 1 + x$ for HH, and $c = 1$ for HT.

:::try overlaps
Show that $x^k S = c \cdot F$.
+++ A hint
Take $u$ without $w$, and look at $u\,w$. Where does $w$ end for the first time?
+++ Ours
In $u\,w$ let $w$ end for the first time $j$ letters before the end. It does not end within $u$, so $0 \le j < k$. Then the last $k - j$ letters of this first $w$ are the first $k - j$ letters of the $w$ at the end. So $k - j$ is an overlap. If one cuts off the last $j$ letters, a word in $F$ remains.

Conversely take a word in $F$ and an overlap $\ell$, and append the last $k - \ell$ letters of $w$. Then it ends in $w$, and what stands before this $w$ does not contain $w$, since it is shorter than the word in $F$. So each word $u\,w$ comes from exactly one word in $F$ and one overlap. The overlap $\ell$ makes it longer by $k - \ell$.
:::

Two equations with two unknowns. From the second, $F = x^k S / c$, and in the first
$$S = \frac{c}{x^k + (1 - 2x)\,c} .$$

:::law The overlaps know everything
Let $w$ be a word with $k \ge 1$ letters H and T, and $c$ the sum of $x^{k - \ell}$ over its overlaps. Then the numbers of words of length $0, 1, 2, \dots$ that do without $w$ are the coefficients of $\dfrac{c}{x^k + (1 - 2x)c}$. And on average one waits for $w$ as many tosses as the sum of $2^\ell$ over its overlaps.
:::

*Proof.* The first part we have shown. For the second, put in $x = \frac12$. After $n$ tosses $w$ has not yet come with the chance $a_n / 2^n$. The average waiting time is the sum of these chances for $n = 0, 1, 2, \dots$, because each toss that is needed is counted once. So it is $S(\frac12)$. There $1 - 2x = 0$, and $c / x^k$ becomes the sum of $2^{k} \cdot 2^{\ell - k} = 2^\ell$. The sum has a meaning: in each block of $k$ tosses $w$ comes with a chance of at least $2^{-k}$, so $a_n / 2^n$ falls at least as fast as a geometric series. $\square$

For HT this is $4$, for HH it is $4 + 2 = 6$, and for HHH it is $8 + 4 + 2 = 14$. A line that held only the places for some numbers has become a function, and the function has answered a question about time.

Where do the powers of two come from? One can also see them without any line.

:::try bets
At every toss a new player comes with one coin. They bet it that the next letter is the first letter of $w$. If they win, they have two coins, and bet both on the second letter, and so on. Whoever loses goes away with nothing. The bets are fair, and the bank stops when $w$ appears. How much does the bank have to pay out at the end? Why is this the average waiting time?
+++ A hint
Who is still playing at the moment when $w$ is complete?
+++ Ours
At the end those players still have money whose bets have all been right until now. If a player came $\ell$ tosses before the end, the last $\ell$ letters must be the first $\ell$ of $w$. But the last letters are those of $w$. So $\ell$ is an overlap, and this player has $2^\ell$ coins. So the bank pays the sum of all $2^\ell$, always the same amount.

In each toss one coin comes in. Since all bets are fair, the bank wins and loses nothing on average. So on average as many coins come in as go out, and as many come in as there are tosses. (That "on average nothing" is also true when one stops at a moment that depends on chance needs a proof. Here it is right because the waiting time has a finite average and no player ever has more than $2^k$ coins.)
:::

:::answer 0
**What does a power series remember of a sequence?** You have seen one that counted words, and into which one then put $\frac12$. Give a first answer.
:::

# A bet
@ Which word comes first?

Now there are two of you. You choose a word of three letters, and then I choose another one. We toss a coin until one of the two appears. Whoever has chosen it wins.

:::piece bet
:::

*Choose your word.* Then I choose mine. Let us play a thousand times.

You may choose first, so you could take the best word. But whatever you choose, I win more often, at least twice as often as you. How is this possible?

:::try firstthree
You have chosen HHH, and I take THH. Show without any calculation that I win seven times out of eight.
+++ A hint
Suppose that HHH appears for the first time, but not at the very beginning. What stood directly before it?
+++ Ours
If HHH appears for the first time later than at the first three tosses, a letter stood before it. If this was H, HHH would have been there one toss earlier. So it was T, and then THH came before. So you win only if the first three tosses are HHH, and that has the chance $\frac18$.

This shows the whole trick. My word ends with the beginning of yours. Before your word is complete, mine has often just gone by.
:::

For other words it is not so simple, as you may win later too. But the two equations can be repeated with two words.

:::try two
Let $a$ and $b$ be two different words with $k$ letters. Let $S$ now belong to the words that do without both, $A$ to those in which $a$ appears at the end and neither had appeared before, and $B$ the same for $b$. For two words $v$ and $w$ let $\langle v, w \rangle$ be the sum of $2^\ell$ over all $\ell \ge 1$ such that the last $\ell$ letters of $v$ are the first $\ell$ of $w$. Show that at $x = \frac12$
$$S = A \langle a, a \rangle + B \langle b, a \rangle \quad \text{and} \quad S = A \langle a, b \rangle + B \langle b, b \rangle .$$
+++ A hint
Append $a$ to a word that does without both, and look which of the two appears first.
+++ Ours
In $u\,a$ one of the two words ends for the first time, $j$ letters before the end, with $0 \le j < k$. It may be $a$ or $b$. Its last $k - j$ letters are the first $k - j$ of $a$. So with $\ell = k - j$
$$x^k S = A \cdot \textstyle\sum x^{k - \ell} + B \cdot \sum x^{k - \ell},$$
where the first sum is over the overlaps of $a$ with $a$, and the second over those of $b$ with $a$. Put in $x = \frac12$ and multiply by $2^k$. This is the first equation, and if one appends $b$, one gets the second.
:::

At $x = \frac12$ the number $A$ is the chance that $a$ comes first, and $B$ the chance that $b$ does. If one subtracts the two equations, $S$ goes away.

:::law Who comes first
Let $a$ and $b$ be different words of the same length. The chances that $b$ comes before $a$ and that $a$ comes before $b$ are to each other as
$$\langle a, a \rangle - \langle a, b \rangle \quad \text{to} \quad \langle b, b \rangle - \langle b, a \rangle .$$
:::

*Proof.* From the two equations $A \big(\langle a, a \rangle - \langle a, b \rangle\big) = B \big(\langle b, b \rangle - \langle b, a \rangle\big)$. Both brackets are positive: $\langle a, a \rangle \ge 2^k$, and in $\langle a, b \rangle$ there are only $\ell < k$, so it is at most $2 + 4 + \dots + 2^{k-1} < 2^k$. $\square$

John Conway found this rule. The game is by Walter Penney, 1969.

:::try circle
Calculate for HHT against HTT, HTT against TTH, TTH against THH, and THH against HHT. What does this say about the best word?
+++ Ours
None of the four words overlaps itself, except with all three letters. So $\langle w, w \rangle = 8$ for each.

HHT and HTT: $\langle \text{HHT}, \text{HTT} \rangle = 4$, since HT stands at the end of the first and at the beginning of the second. $\langle \text{HTT}, \text{HHT} \rangle = 0$. So HHT wins against HTT as $8 - 0$ to $8 - 4$, that is two to one.

HTT and TTH: $\langle \text{HTT}, \text{TTH} \rangle = 4 + 2$, from TT and from T, and $\langle \text{TTH}, \text{HTT} \rangle = 2$, from H. So HTT wins as $8 - 2$ to $8 - 6$, that is three to one.

In the same way, with H and T exchanged, TTH wins against THH two to one, and THH against HHT three to one.

So each of the four loses against another one. There is no best word, as there is no best hand in rock, paper, scissors. That is why the one who chooses second has the advantage.
:::

:::try longer
THTH has the waiting time $16 + 4 = 20$, and HTHH has $16 + 2 = 18$. Which of the two comes first more often?
+++ Ours
$\langle \text{THTH}, \text{HTHH} \rangle$: HTH gives $8$ and H gives $2$, so $10$. $\langle \text{HTHH}, \text{THTH} \rangle = 0$, since HTHH ends in H. So THTH wins as $18 - 0$ to $20 - 10$, that is nine to five.

The word for which one waits longer on average comes first more often! That is no contradiction. When HTHH loses, it is often nearly there. And when THTH loses, it may still have to wait very long.
:::

# Things that fall
@ What does it mean to divide one by a polynomial?

The series of $\frac1{1 - x}$ is $1 + x + x^2 + \cdots$ One over something often counts *rows* of things. But what does $\frac{1}{1 - 3x + x^2}$ count, in which something is subtracted and something is added?

Let dominoes fall on a strip of four squares. Each covers two neighbouring squares, so there are three places for it: left, middle, right. It falls until it lies on the ground or on another domino.

:::piece fall
:::

*Let dominoes fall.* In which order left and right have fallen, one cannot see afterwards. How many different piles are there with two dominoes, and how many with three?

With three dominoes there are $27$ orders and only $21$ piles. In general one cannot simply divide, for some piles come from many orders and some from a single one.

Let there be finitely many *kinds* of pieces. Of any two different kinds it is settled whether they *touch*, so that the later one lies on the earlier one, or pass each other. Two pieces of the same kind always touch. A *pile* is what one sees: for each piece, on which others it lies. For the dominoes left and right do not touch.

Let $t_j$ be the number of ways to choose $j$ different kinds of which no two touch. So $t_0 = 1$, and $t_1$ is the number of kinds. For the dominoes $t_1 = 3$ and $t_2 = 1$.

:::try ontop
Let $P$ be the series of all piles, counted by the number of pieces. Show that
$$(1 - t_1 x + t_2 x^2 - t_3 x^3 + \cdots) \cdot P = 1 .$$
+++ A hint
A term of this product is a pile, and a set of $j$ kinds of which no two touch, with the sign $(-1)^j$. Let this set fall on the pile.
+++ Another hint
How many such pairs give the same pile at the end? Look at the pieces on which nothing lies.
+++ Ours
Let the $j$ pieces fall on the pile. A new pile comes out, and the $j$ pieces lie *free* in it: nothing lies on them. In which ways can a given pile $Q$ have arisen? One has to choose some of its free pieces and take them off. Each choice is possible, as two free pieces never touch. So if $Q$ has $f$ free pieces, it arises from $2^f$ pairs, one for each set of free pieces.

A pile that is not empty has at least one free piece, the last that fell. Call one of them $q$. The sets with $q$ and the sets without $q$ form pairs, and in each pair the signs are opposite. So everything cancels for $Q$. Only the empty pile is left, and it arises once, from nothing.
:::

:::law One over the things that do not touch
The numbers of piles with $0, 1, 2, \dots$ pieces are the coefficients of $\dfrac1{1 - t_1 x + t_2 x^2 - \cdots}$.
:::

For the dominoes this is $\frac1{1 - 3x + x^2} = 1 + 3x + 8x^2 + 21x^3 + 55x^4 + \cdots$ These are the Fibonacci numbers $1, 3, 8, 21, 55, \dots$, every second one. If all kinds touch, a pile is a row, and the law says $\frac1{1 - t_1x}$. If no two different kinds touch, each kind makes a tower of its own, and the law says $\frac1{(1 - x)^{t_1}}$. Between these two lies everything else.

:::try recur
Show directly, by looking at the piles, that for the dominoes $p_n = 3 p_{n-1} - p_{n-2}$ for $n \ge 2$.
+++ A hint
Let one domino fall on each pile with $n - 1$. Which piles do you get twice?
+++ Ours
One gets $3p_{n-1}$ piles with $n$ dominoes, one for each pile and each place. A pile comes as often as it has free dominoes, for each of them may have been the last. A pile has at most two free ones, and it has two exactly if one is free on the left and one on the right. Take both away, and a pile with $n - 2$ remains, and every such pile occurs here once. So $p_{n-2}$ piles have been counted twice.
:::

:::try once
Draw the kinds as points, and join two of them by a line if they touch. Show: the piles in which every kind occurs *exactly once* are as many as the ways to put an arrow on each line so that one can never walk along arrows in a ring. How many are there for the three dominoes?
+++ A hint
Let the arrow lead from the piece below to the piece above.
+++ Ours
In a pile with one piece of each kind, of two that touch one lies above the other. The arrow leads to the upper one. Along arrows one only comes to pieces that have fallen later, so there is no ring.

Now let arrows without a ring be given. Then there is a point to which no arrow leads, as otherwise one could walk back for ever, and would come to a point twice. Let this piece fall first, take the point away, and go on. One gets a pile with the given arrows. And the pile is settled by them, since it says nothing but which piece lies on which.

For the dominoes left touches middle and middle touches right. Two lines, no ring possible, so there are four piles, from six orders.
:::

Pierre Cartier and Dominique Foata thought of this in 1969, not with dominoes, but with letters some of which may be exchanged. Today the same piles describe what happens in a machine that does several things at once: two steps touch if one has to wait for the other.

:::read R:dev.comb.genfun.operations.series-multiply | What happens to objects when their series are multiplied?
Sums, products and rows of things, a pair of strange dice, and rows of coins.
:::

# Up and down
@ What does a sequence know that is made by nothing but adding?

Put the numbers $1, 2, \dots, n$ into a row so that it goes up, down, up, down in turn. For $n = 4$ there are five: $1324$, $1423$, $2314$, $2413$, $3412$. Let $z_n$ be how many there are. It begins with $1, 1, 1, 2, 5, 16, 61, 272$.

There is a way to find these numbers by adding. In each line begin with $0$, and then go along the line above, from its other end, and add up.

:::piece zigzag
:::

*Each new line runs against the one before.* At the end of each line stands the next $z_n$.

:::try triangle
Why does this work? For $0 \le k \le n$ let $E(n, k)$ be the number of rows of $1, \dots, n + 1$ that begin with $k + 1$ and go *down*, up, down in turn. Show that $E(n, k) = E(n, k-1) + E(n-1, n-k)$ for $1 \le k \le n$, and that $E(n, 0) = 0$ and $E(n, n) = z_n$ for $n \ge 1$.
+++ A hint
In a row that begins with $k + 1$, exchange the numbers $k$ and $k + 1$. When does this go wrong?
+++ Another hint
If $k$ stands directly behind $k + 1$, take $k + 1$ away.
+++ Ours
Nothing is smaller than $1$, so $E(n, 0) = 0$. If the row begins with the largest number, the rest is any row of $n$ numbers that begins with up, so $E(n, n) = z_n$.

Let the row begin with $k + 1$. If $k$ does not stand second, exchange $k$ and $k + 1$. All other comparisons remain as they were, so one gets every row that begins with $k$, each once. That is $E(n, k-1)$. If $k$ stands second, take away the $k + 1$. What remains is a row of $n$ numbers that begins with the $k$th smallest and goes up first. Turn it upside down, so that the largest becomes the smallest. Then it begins with the $(n + 1 - k)$th smallest and goes down. That is $E(n-1, n-k)$.
:::

:::try largest
Let $n \ge 1$. Show that $2 z_{n+1} = \sum_{k=0}^n \binom nk z_k z_{n-k}$.
+++ A hint
Look at the largest number. What stands to the left of it, and what to the right?
+++ Ours
Take all rows of $1, \dots, n+1$ that go up and down in turn, whether they begin with up or with down. If one puts $n + 2 - m$ in place of each $m$, the two kinds are exchanged. So there are $2 z_{n+1}$ of them.

The largest number stands somewhere, with $k$ numbers on the left and $n - k$ on the right. Read both parts away from it. The neighbour is smaller, so the next one must be larger, and so on. So both parts, read like this, begin with up. For the left part one can choose the $k$ numbers in $\binom nk$ ways and arrange them in $z_k$ ways, and the right one in $z_{n-k}$ ways. And each such choice gives a row that goes up and down in turn.
:::

The binomial numbers suggest to divide by factorials. Put
$$y = z_0 + z_1 x + z_2 \frac{x^2}{2!} + z_3 \frac{x^3}{3!} + \cdots$$
For in $y^2$ the coefficient of $\frac{x^n}{n!}$ is exactly $\sum \binom nk z_k z_{n-k}$. And the derivative $y'$ has $z_{n+1}$ there. So what we have found says $2y' = y^2$, except for $n = 0$, where $2 z_1 = 2$ and $z_0^2 = 1$. So
$$2 y' = 1 + y^2, \qquad y(0) = 1 .$$

:::law Counting up and down gives the tangent
We have $y = \tan\left(\dfrac x2 + \dfrac\pi4\right) = \dfrac1{\cos x} + \tan x$.
:::

*Proof.* The equation determines every coefficient from those before, so there is only one series that solves it. The function $\tan\left(\frac x2 + \frac\pi4\right)$ has the derivative $\frac12(1 + \tan^2)$, and at $0$ it is $1$. So it is this one. With $\cos x = \sin\left(x + \frac\pi2\right)$ and the formulas for the double angle one gets the second form. $\square$

The even places give $\frac1{\cos x}$ alone, since this function has only even powers, and the tangent only odd ones. And $\frac1{\cos x}$ is one over
$$1 - \frac{x^2}{2!} + \frac{x^4}{4!} - \cdots$$
This looks like the dominoes! Once more something with changing signs stands below the line. And once more there is a crowd in which everything cancels.

:::try cancel
Let $n \ge 1$. Look at all rows of $1, \dots, 2n$ that consist of two parts, each with an even number of terms, perhaps $0$. The first part goes up, down, up, … and the second part goes up all the time. Give the row the sign $(-1)^j$ if the second part has $2j$ terms. Put the rows into pairs, so that everything cancels. What does this say about $\frac1{\cos x}$?
+++ A hint
Move two numbers over the border between the parts.
+++ Ours
Compare the last number of the first part with the first number of the second. If the last is larger, or if the first part is empty, move the first two numbers of the second part over to the first. It was going up at its end, now it goes down and up again. If the last is smaller, or if the second part is empty, move the last two numbers of the first part over to the second. They go up, and then it goes up further. Each of these undoes the other, and the sign changes.

So $\sum_j (-1)^j \binom{2n}{2j} z_{2n-2j} = 0$ for every $n \ge 1$, as one chooses the numbers for the second part, and then only the first can be arranged. This says that $z_0 + z_2 \frac{x^2}{2!} + z_4 \frac{x^4}{4!} + \cdots$ multiplied by $1 - \frac{x^2}{2!} + \frac{x^4}{4!} - \cdots$ is $1$.
:::

Désiré André found this in the nineteenth century. Nobody had thought of a circle. We have put numbers into a row, and out comes the tangent.

:::read R:dev.comb.genfun.labelled.names-change | What changes when the objects have names?
Why one divides by a factorial, and how one counts sets, blocks and permutations like this.
:::

:::answer 1
The same numbers stand in a triangle, in a product, in an equation with a derivative, and in the tangent. **What does a power series remember of a sequence?**
:::

# The nearest hole
@ How fast does a sequence grow?

The tangent has holes. At $x = \frac\pi2$ the function $y$ becomes infinite. What does the sequence know of this?

Near this place, $y$ is nearly $\dfrac{2}{\frac\pi2 - x} = \dfrac4\pi \cdot \dfrac1{1 - \frac{2x}\pi}$. And this is a geometric series, with the coefficients $\frac4\pi \left(\frac2\pi\right)^n$.

:::law The nearest hole decides
Let $a_0 + a_1 x + a_2 x^2 + \cdots$ be a power series that near $0$ is equal to a function $f$. Let $\varrho \neq 0$ and $c$ be numbers such that $f(x) - \dfrac c{1 - x/\varrho}$ has a power series that converges for all $|x| < R$, where $R > |\varrho|$. Then for each $s < R$ there is an $M$ with
$$\left| a_n - \frac c{\varrho^n} \right| \le \frac M{s^n} \qquad \text{for all } n .$$
:::

*Proof.* The coefficients of the difference are $d_n = a_n - c/\varrho^n$. Let $0 < s < R$. Then $d_0 + d_1 s + d_2 s^2 + \cdots$ converges, so its terms are bounded. If $M$ is a bound, $|d_n| \le M / s^n$. $\square$

One can choose $s$ larger than $|\varrho|$. Then the error is not only small. Compared with $c / \varrho^n$ it becomes smaller by a fixed factor with each step.

But how does one see that the difference converges so far? Here one has to look at complex numbers. A function that has a complex derivative in a whole disc has a power series that [converges in all of this disc](A:ana.complex.analytic). So one only has to ask: where is the *next* hole? For $y$ the holes are at $\frac\pi2$, then at $-\frac{3\pi}2$, then at $\frac{5\pi}2$, and so on, and there are no others. So the second is three times as far away as the first. So in
$$z_n \approx \frac4\pi \left(\frac2\pi\right)^n n!$$
the error, compared with $z_n$, becomes about three times smaller with each step.

:::piece growth
:::

*Compare the number with its nearest hole.* Behind the three sequences stand up and down, races in which ties are allowed, and words without HH.

:::try pi
Let somebody only know the numbers $z_{10} = 50\,521$ and $z_{11} = 353\,792$. How can they calculate $\pi$?
+++ Ours
From the formula $\dfrac{z_n}{z_{n+1}} \approx \dfrac{\pi}{2(n+1)}$. So
$$\pi \approx 2 \cdot 11 \cdot \frac{50\,521}{353\,792} = 3.14157 .$$
The numbers were made by adding, beginning with a single $1$. So $\pi$ can be found by sorting rows of numbers and counting.
:::

:::try race
In a race ties are allowed. Let $r_n$ be the number of possible results with $n$ named runners. So $r_1 = 1$, $r_2 = 3$, $r_3 = 13$. Show that $r_0 + r_1 x + r_2 \frac{x^2}{2!} + \cdots = \dfrac1{2 - e^x}$, and find out how $r_n$ grows.
+++ A hint
Who shares the first place? Let it be $k \ge 1$ runners. The others run a race of their own.
+++ Another hint
Near $x = \ln 2$ one has $2 - e^x \approx -2(x - \ln 2)$.
+++ Ours
If $k$ runners share the first place, there are $\binom nk$ ways to choose them, and $r_{n-k}$ results for the rest. So $r_n = \sum_{k \ge 1} \binom nk r_{n-k}$ for $n \ge 1$. For the series $g$ this says $g - 1 = (e^x - 1)\,g$. So $g = \frac1{2 - e^x}$.

The holes are where $e^x = 2$. That is at $\ln 2$, and then only at complex places, $\ln 2 \pm 2\pi i$ and further ones, at a distance of more than $6$. Near $\ln 2$ the function is like $\frac1{2 (\ln 2 - x)} = \frac1{2 \ln 2} \cdot \frac1{1 - x / \ln 2}$. So
$$r_n \approx \frac{n!}{2\,(\ln 2)^{n+1}} .$$
The next holes are nine times as far away, so this is extremely good. For $n = 3$ it gives $12.996$, and $r_3 = 13$. Up to twelve runners one gets the exact number by rounding.
:::

:::try rarest
Calculate how the numbers of words without HHT, without HTH and without HHH grow. Which word of three letters is the easiest to avoid in a long row?
+++ A hint
The holes are where $x^3 + (1 - 2x)\,c = 0$. For HHT this is $1 - 2x + x^3$, and $x = 1$ is one of the solutions.
+++ Ours
For HHT: $1 - 2x + x^3 = (1 - x)(1 - x - x^2)$. The nearest hole is at $\frac{\sqrt5 - 1}2 = 0.618\ldots$, so the numbers grow like $1.618^n$.

For HTH, with $c = 1 + x^2$: $1 - 2x + x^2 - x^3 = 0$ at $x = 0.5698\ldots$, so like $1.755^n$.

For HHH, with $c = 1 + x + x^2$: here $x^3 + (1 - 2x)(1 + x + x^2) = 1 - x - x^2 - x^3$, which is $0$ at $x = 0.5437\ldots$, so like $1.839^n$.

So HHH is the easiest to avoid, and the more a word overlaps with itself, the nearer the hole lies to $\frac12$. In a hundred tosses HHH is missing with a chance of about $3$ in ten thousand, and HHT with a chance of about one in a thousand million.
:::

So the series remembers how fast its sequence grows, and it keeps this at a place where nobody would look: outside, where it stops converging. The nearest hole gives the growth. The next ones give the corrections. This is why one should look at a sequence of whole numbers from far away. Nearby one sees only that it is growing. From outside one sees the place at which everything together becomes infinite, and this place may be $\ln 2$ or $\frac\pi2$, although each single term is a whole number.

If a function has no holes at all, like $e^x$, then its coefficients fall faster than every geometric series.

# Only odd or even
@ What is left if one forgets everything except whether a number is odd?

Let $C_n$ be the number of ways to put brackets into a product of $n + 1$ factors, so that always two things are multiplied: $1, 1, 2, 5, 14, 42, 132, 429, 1430, \dots$ Which of them are odd? $1, 1, 5, 429$, then for a long time nothing, and then $C_{15} = 9\,694\,845$.

One could calculate some hundreds of them and stare at the numbers. But we have the line. In the last multiplication two products are multiplied, so
$$C = 1 + x\,C^2, \qquad C = C_0 + C_1x + C_2x^2 + \cdots$$
Now forget everything except odd and even. So calculate with $0$ and $1$, and let $1 + 1 = 0$. In this world the following holds, and it is worth gold.

:::try freshman
Show that, if only odd and even count, $(a_0 + a_1x + a_2x^2 + \cdots)^2 = a_0 + a_1x^2 + a_2x^4 + \cdots$
+++ Ours
In the square $a_i a_j x^{i+j}$ occurs for $i \ne j$ twice, as $a_ia_j$ and as $a_ja_i$. So it is even and falls away. What is left are the $a_i^2x^{2i}$, and $a_i^2$ is odd exactly if $a_i$ is.
:::

So to square means: pull the sequence apart. Put $B = x\,C$. Then $B = x + B^2$, and so, for odd and even,
$$B(x) = x + B(x^2) .$$
Put the equation into itself: $B = x + x^2 + B(x^4) = x + x^2 + x^4 + B(x^8)$, and so on.

:::law The odd ones
$C_n$ is odd exactly if $n + 1$ is a power of two.
:::

*Proof.* So $B = x + x^2 + x^4 + x^8 + \cdots$, as far as odd and even are concerned, and $C_n$ is the coefficient of $x^{n+1}$ in $B$. $\square$

Three lines, and infinitely many numbers are settled, and the millionth has more than six hundred thousand digits.

:::piece odd
:::

*Each square is one number of the sequence, from left to right and line by line. The odd ones are dark.* What do you see?

:::try fib
Which Fibonacci numbers are odd? Use $\frac1{1 - x - x^2}$.
+++ Ours
For odd and even minus is the same as plus. So it is $\frac1{1 + x + x^2}$. Multiply above and below by $1 + x$. In this world $(1 + x)(1 + x + x^2) = 1 + 2x + 2x^2 + x^3 = 1 + x^3$. So
$$\frac{1 + x}{1 + x^3} = (1 + x)(1 + x^3 + x^6 + \cdots) .$$
Two odd ones, one even, and so on for ever.
:::

:::try powers
In the expansion of $(1 + x)^m$, how many coefficients are odd? Begin with $m = 1, 2, 4, 8$, and then take $m = 13$.
+++ A hint
What does squaring do to $1 + x$?
+++ Another hint
$13 = 8 + 4 + 1$.
+++ Ours
For odd and even $(1 + x)^2 = 1 + x^2$, and if one squares again, $(1 + x)^4 = 1 + x^4$, and so on. So for a power of two only the two outermost coefficients are odd. And
$$(1 + x)^{13} = (1 + x^8)(1 + x^4)(1 + x) .$$
If one multiplies this out, one gets eight different powers, since a number is a sum of different powers of two in only one way. So eight coefficients are odd. In general it is $2$ to the number of ones in the binary digits of $m$. So it is always a power of two.
:::

Something general is behind this. Gilles Christol found around 1980: if the coefficients are only $0$ and $1$ with $1 + 1 = 0$, then a series satisfies an equation with polynomials, like $B = x + B^2$, *exactly if* a machine with finite memory can tell, from the binary digits of $n$, whether the $n$th coefficient is $1$. For the brackets: read the digits of $n$. If all are $1$, then $n + 1$ is a power of two.

:::try paper
Take a long strip of paper. Fold it in the middle, right over left, then again in the middle in the same way, and again and again. Unfold it. The creases now bend up or down. Number them from the left with $1, 2, 3, \dots$, and let $d_n = 1$ if the $n$th crease bends like the first one, and $0$ if not. Find an equation with polynomials for $D = d_1 x + d_2 x^2 + d_3 x^3 + \cdots$, for odd and even.
+++ A hint
The last folding has made every second crease: the first, the third, the fifth, and so on. How do they bend? And what are the others?
+++ Another hint
Before the last folding the strip lay in layers, and it ran to and fro in them.
+++ Ours
At the last folding all layers are bent in the same way. But the strip runs through them alternately from left to right and from right to left. So after unfolding, the creases $1, 3, 5, 7, \dots$ bend alternately: $d_1 = 1$, $d_3 = 0$, $d_5 = 1$, and so on. The creases $2, 4, 6, \dots$ are those that were there before the last folding, so $d_{2n} = d_n$. (If one folds once more, the pattern of the first creases remains the same. So one may think of a strip without end.)

So $D(x) = D(x^2) + x + x^5 + x^9 + \cdots = D(x^2) + \dfrac x{1 - x^4}$. For odd and even $D(x^2) = D^2$ and $1 - x^4 = (1 + x)^4$. So
$$(1 + x)^4 \,(D + D^2) = x .$$
And here is the machine: read the binary digits of $n$ from the end. Pass over all noughts, and then over the first $1$. The digit after it decides. If it is $0$, or if there is none, $d_n = 1$.
:::

So a short equation means a short memory here too. But it is a memory for the *digits* of $n$, not for the last few terms.

:::answer 2
**What does a power series remember of a sequence?** You have looked at the same line as a list, as a function with holes, and as a pattern of odd and even. Which of them is the series?
:::

# What the series does not know
@ How much does one have to know in order to know all?

Until now we have always known the equation first. Often it is the other way round. One has a few numbers, and would like to have the line.

Somebody counts something and gets $1, 2, 4, 8, 16$. How does it go on?

Count the words of H and T without HHHHH. One gets $1, 2, 4, 8, 16, 31, 61$. Or put $1, 2, 3, \dots$ points on a circle, join all of them by straight lines, and count into how many parts the disc falls, if no three lines meet in one point. One gets $1, 2, 4, 8, 16, 31, 57$. A beginning proves nothing.

But suppose that one knows in addition that the series is a fraction $\frac PQ$ of polynomials, where $Q$ has a degree of at most $r$ and $P$ a smaller one than $r$. That means: [each term is a fixed combination of the $r$ terms before it](A:comb.partitions.recurrence).

:::law Twice the memory is enough
Let $Q, Q'$ be polynomials of degree at most $r$ that are not $0$ at $x = 0$, and $P, P'$ polynomials of degree less than $r$. If the series of $\dfrac PQ$ and $\dfrac{P'}{Q'}$ agree in the first $2r$ terms, they are equal.
:::

*Proof.* The difference is $\dfrac{PQ' - P'Q}{QQ'}$, and in its series the first $2r$ terms are $0$. Multiply by $QQ'$. Then in $PQ' - P'Q$ the first $2r$ coefficients are $0$ as well. But this polynomial has a degree less than $2r$. So it is $0$. $\square$

:::piece memory
:::

*Show more and more terms.* For each beginning the shortest rule is sought that explains it, and the next term is predicted. When does the guess stay right?

:::try worse
Are $2r - 1$ terms enough?
+++ A hint
$r = 1$.
+++ Ours
No. For $r = 1$ one term would have to be enough, but $1, 1, 1, \dots$ and $1, 2, 4, \dots$ begin alike. In general take $x^{r-1}$ and $\dfrac{x^{r-1}}{1 - x^r}$. Both are of the allowed kind. They agree at the places $0, 1, \dots, 2r - 2$, and these are $2r - 1$ terms. At the place $2r - 1$ the first has $0$ and the second has $1$.
:::

So if one knows that the memory is short, a few terms say everything. If one does not know it, no number of terms helps.

In practice one does something in between. Somebody finds a rule from the first ten terms, calculates five more, and they agree. This is a good reason to look for a proof, for an accident of this kind is rare. But it is not a proof. In the picture the rule for the up and down numbers grows longer with every second term or so, and it never comes to rest. That is a good sign too: here there is *no* short memory. To prove it, one again needs the nearest hole. The terms of a fraction are at most like $M s^n$ for some $s$, and the numbers $z_n$ grow like $n!$ times such a power, so faster than that.

:::read R:dev.comb.genfun.solutions.recurrence-knows | What does a recurrence know about its solutions?
All sequences with the same rule, and how one finds the hundredth term without the ninety-nine before.
:::

## Who was counted?

Now something that no number of terms can repair. Take HHT and HTT. Both overlap themselves only completely. So they have the same $c$, and the same series:
$$\frac1{1 - 2x + x^3} .$$
For each length there are exactly as many words without HHT as without HTT. One also waits equally long for them on average, eight tosses. Everything that we have asked the series gives the same answer.

And if both play against each other, HHT wins two to one.

:::try same
Show: if two words of the same length have the same overlaps, then for each $n$ there are equally many words of length $n$ without the one as without the other. Is the converse true?
+++ A hint
How can one read $c$ from $S$?
+++ Ours
The first is clear, since $S$ depends only on $k$ and $c$.

The converse is true as well. From the formula one gets $\frac1S = \frac{x^k}c + 1 - 2x$. So from $S$ and $k$ one finds $c$, and from $c$ all overlaps.
:::

So the series remembers how many there are, for each size, and nothing more. It does not remember *who* was counted. Whatever two kinds of things have in common can be found in it if it only depends on numbers. Whether one of them beats the other depends on how they meet, and for this one needs a new series, in which both occur.

That is its strength too. Since it forgets what was counted, words, dominoes, brackets and races become the same kind of thing, and one may calculate with all of them at once.

# Your turn
@ Which line belongs to it?

## Four problems

:::try letters
**A very patient typist.** Somebody presses one of the $26$ letters at random, again and again. How long does one wait on average until ABRACADABRA appears?
+++ A hint
What changes in the two equations if there are $26$ letters?
+++ Ours
The first equation becomes $1 + 26x\,S = S + F$, the second stays. So $S = \frac c{x^k + (1 - 26x)c}$, and at $x = \frac1{26}$ it is the sum of $26^\ell$ over the overlaps.

ABRACADABRA has the overlaps $11$, $4$ (ABRA) and $1$ (A). So one waits $26^{11} + 26^4 + 26$ presses on average. That is about $3.67 \cdot 10^{15}$. With ten presses a second it takes more than ten million years.
:::

:::try five
**A wider strip.** How many piles of $n$ dominoes are there on a strip of *five* squares?
+++ A hint
There are four places. Which pairs do not touch?
+++ Ours
Call the places $1, 2, 3, 4$. Two touch if they are equal or neighbours. So the pairs $1, 3$ and $1, 4$ and $2, 4$ do not touch, and there are no three. So the series is
$$\frac1{1 - 4x + 3x^2} = \frac1{(1 - x)(1 - 3x)} .$$
Its coefficients are $1 + 3 + 9 + \dots + 3^n = \frac{3^{n+1} - 1}2$. So $1, 4, 13, 40, \dots$

Here the nearest hole is at $\frac13$, and so the number grows like $3^n$, and not like $4^n$.
:::

:::try threes
**Brackets for three.** Now let always *three* things be multiplied at once. Let $T_n$ be the number of ways to do this with $n$ multiplications, one after the other or inside each other, so $T = 1 + x\,T^3$, and $T_n = 1, 1, 3, 12, 55, 273, \dots$ Which $T_n$ are not divisible by three?
+++ A hint
Forget everything except the remainder on division by three. What is the third power of a series then?
+++ Ours
In the third power all mixed terms occur three or six times and fall away. What is left is $a_i^3 x^{3i}$, and $a^3$ has the same remainder as $a$. So $T(x)^3 = T(x^3)$ for the remainders, and
$$T(x) = 1 + x\,T(x^3) = 1 + x + x^4\,T(x^9),$$
and so $T(x) = 1 + x + x^4 + x^{13} + \cdots$
The exponents are $0, 1, 1 + 3, 1 + 3 + 9, \dots$, that is $\frac{3^j - 1}2$. So $T_n$ is divisible by three, except if $2n + 1$ is a power of three, and then it leaves the remainder $1$. Indeed $T_4 = 55$.
:::

:::try digits
**The last digit of a race.** For $1, 2, 3, \dots$ runners the numbers of results with ties are $1, 3, 13, 75$, then $541, 4683, 47293, 545835$, and then $7087261$. Their last digits are $1, 3, 3, 5$, again $1, 3, 3, 5$, and again $1$. Does it go on like this?
+++ A hint
Sort the results by how many places there are in the end. If there are five or more, what can you do with the places?
+++ Another hint
The number of ways to put $n$ runners on exactly $k$ places, none empty, is $\sum_j (-1)^{k-j} \binom kj j^n$.
+++ Ours
Yes. Let there be exactly $k$ places in the end. By exchanging the places, one makes from each such result $k!$ different ones. So their number is divisible by $k!$, and for $k \ge 5$ by $10$. So for the last digit only $k = 1, 2, 3, 4$ count.

Their numbers are $\sum_j (-1)^{k-j} \binom kj j^n$ with $j \le 4$. The last digit of $j^n$ repeats itself for $n \ge 1$ after four steps, for every $j$. So the last digit of the sum does, too.
:::

## Still open

Let $p(n)$ be the number of ways to write $n$ as a sum of positive whole numbers, without regard to order: $1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42, \dots$ from $n = 0$. Is $p(n)$ even about as often as odd? It looks like tossing a coin, as one sees in the picture of the odd ones. Here too one has a short rule: for odd and even, one over the series of $p$ is
$$1 + x + x^2 + x^5 + x^7 + x^{12} + \cdots,$$
with exponents that one can write down at once. But this is no equation of the kind that made the brackets so easy. Everybody believes that it is half and half. What is proved is far less. In December 2026 Liuquan Wang announced a proof that, for large $N$, there are among the first $N$ numbers at least $c \cdot N^{4/5} / \log N$ of each kind, with a fixed $c > 0$. As a share of all $N$ numbers, this bound still shrinks to $0$.

And words without a word have relatives. Take the rows of $1, \dots, n$ in which there are nowhere four numbers, not necessarily neighbours, that stand to each other as $1, 3, 2, 4$ do: the smallest first, the largest last, and the two in the middle exchanged. The $n$th root of their number tends to some $g$. Nobody knows $g$ exactly. It lies between $10$ and $13.5$. Nobody has a short line for these numbers either, and perhaps there is a reason. For the numbers $C_n$ of brackets one has $(n + 1)\,C_n = (4n - 2)\,C_{n-1}$ for $n \ge 1$: each term comes from the one before, with factors that are polynomials in $n$. In December 2026 Rong-Hua Wang and Michael Zhong announced a proof that here no such rule exists, however many earlier terms one allows, as long as their number is fixed.

:::answer 3
**What does a power series remember of a sequence?** Answer once more. What would you ask a series about a sequence of your own?
:::

:::ours
**Our answer.** As a list it remembers every term, and that is trivial. What counts is that one can calculate with the list as if it were *one* number. If things are put next to each other, their lines are multiplied, and if they fall on one another, one divides. So a plan according to which things are built becomes an equation for the line.

Then one may ask the equation instead of the sequence. If one puts in $\frac12$, it tells how long one waits. If one looks for its holes, it tells how fast the terms grow. If one forgets everything except odd and even, it tells at which places the odd ones stand. None of this can be seen in the first hundred terms.

What the line has forgotten is who was counted. Two different words can have the same line in every place, and yet the one wins against the other. And a beginning of the sequence is not the sequence. Only whoever knows that the memory is short can conclude from a few terms to all.

So a power series is not a better list. It is the sequence, seen as one thing.
:::

:::found
- Why one waits for HH longer than for HT, and a formula for every word
- A game in which every word has one that beats it
- Piles of dominoes, and why they are one over a polynomial
- Rows that go up and down, and the tangent
- A way to get $\pi$ and $\ln 2$ from whole numbers
- Which numbers of bracketings are odd, and an equation for a folded strip of paper
- How many terms one must know in order to know all
- Two words with the same series that are not equally strong
:::
