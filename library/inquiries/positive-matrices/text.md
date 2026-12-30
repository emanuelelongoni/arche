title: What may still follow
question: How much freedom does a rule leave?
design: positive-matrices
needs: eigenvalues, logarithms, a mean value of chances
colour: #4a2c8f
form: chapters

# Keep them apart
@ How many rows are left?

Write down a row of twenty signs, each of them $0$ or $1$. There is one rule: *no two ones may stand side by side.*

:::piece row
:::

Without the rule there are $2^{20} = 1\,048\,576$ rows. You are free twenty times. With the rule you still have something to decide, but after each $1$ you have nothing to decide at all.

:::answer 0
Some of the freedom is gone, and some is left. **How much freedom does a rule leave?** The half? Two thirds? And in which unit would you measure it?
:::

One can count. Let $a(n)$ be the number of allowed rows with $n$ signs.

:::try fibonacci
Find $a(1)$, $a(2)$, $a(3)$ and $a(4)$, and then a way to get to $a(20)$ without writing down all rows.
+++ A hint
How can an allowed row end?
+++ Another hint
If it ends with $1$, what stands before it?
+++ Ours
$a(1) = 2$ and $a(2) = 3$. An allowed row with $n$ signs ends with $0$, and before it stands any allowed row with $n - 1$ signs. Or it ends with $01$, and before it stands any allowed row with $n - 2$ signs. So $a(n) = a(n - 1) + a(n - 2)$. This gives $2, 3, 5, 8, 13, 21, \ldots$, the numbers of Fibonacci, and $a(20) = 17\,711$. *Of about sixty rows one is left.*
:::

One in sixty: is this much or little? With thirty signs it would be one in five hundred. Such a share says more about the length than about the rule. So let us ask in another way. How many signs that are really free would give the same number of rows? We have $2^{14} = 16\,384$, and this is a little less than $17\,711$. *Twenty signs under the rule carry about as much as fourteen free ones.*

This is a unit that can be used. If there are $N$ possibilities, we say that they carry $\log_2 N$ *bits*, and one free sign carries one bit. For our rule each sign carries on average $\frac1n\log_2a(n)$ bits. The numbers of Fibonacci grow like the powers of $\varphi = \frac{1 + \sqrt5}2 \approx 1.618$, because $\varphi^2 = \varphi + 1$. So in long rows a sign carries $\log_2\varphi \approx 0.694$ bits. *In long rows each further sign multiplies the number of rows by about $1.618$, neither by $2$ nor by $1$.*

:::try twins
Another rule: *no three equal signs in a row.* So $001101$ is allowed and $0111$ is not. How much does a sign carry now?
+++ A hint
Write under the row where the sign changes and where it does not.
+++ Another hint
What does the rule forbid in the lower row?
+++ Ours
Under each pair of neighbours write $0$ if they are different and $1$ if they are equal. Three equal signs give two ones side by side. So the lower row has $n - 1$ signs and obeys the old rule, and each such lower row comes from exactly two upper ones, as the first sign is free. So there are $2a(n - 1)$ rows, and in the long run each sign carries again $\log_2\varphi$. *Two rules that look different leave the same freedom, because one can be translated into the other.*
:::

Has every rule such a number? A rule, for us, is a list of forbidden blocks. The list may be long, and it may even go on for ever. A row is allowed if none of these blocks stands in it. Let $a(n)$ be the number of allowed rows with $n$ signs.

:::try cut
Show that $a(m + n) \le a(m)\,a(n)$. Conclude for $a(1) \le 2$: if $a(m) \le 1.7^m$ for a single $m$, then $\sqrt[n]{a(n)}$ is less than $1.71$ for all large $n$.
+++ A hint
Cut an allowed row into two pieces. What is known of them?
+++ Another hint
Divide $n$ by $m$ and look at the remainder.
+++ Ours
If a row is allowed, so are its first $m$ signs and its last $n$ signs. Both pieces together determine the row. So there are at most $a(m)a(n)$ rows. (Not every pair of pieces will do, because a forbidden block may arise at the seam.)

Now let $n = qm + r$ with $0 \le r < m$. Then $a(n) \le a(m)^q\,2^r \le 1.7^{qm}\,2^m \le 1.7^n\,2^m$. The $n$-th root is at most $1.7 \cdot 2^{m/n}$, and this tends to $1.7$.
:::

The same proof with any number in place of $1.7$ shows [what Fekete found for all such sequences](A:ana.series.fekete): $\sqrt[n]{a(n)}$ has a limit, and the limit is the least of all these roots.

:::law Every rule has a number
If a rule leaves rows of every length, then $\sqrt[n]{a(n)}$ tends to a number $\lambda \ge 1$, and $a(n) \ge \lambda^n$ for every $n$.
:::

We call $\lambda$ the *growth* of the rule, and $\log_2\lambda$ its *freedom*, in bits for each sign.

:::found
Freedom can be counted. A rule has one number, however long the rows are. But we have it only as a limit. For our first rule we were lucky with Fibonacci.
:::

# What must one remember?
@ How does one calculate the number?

Somebody dictates an allowed row to you, sign by sign, and you want to go on with it. How much of it must you keep in mind? Not all of it. For our rule the last sign is enough. Whatever stands before it does not matter any more.

So there are two *places* where you can be: "the last sign was $0$" and "the last sign was $1$". From the first one can go to both, from the second one only back to the first. Write this as a table with a $1$ for each arrow, and with the place that one leaves on the left:
$$A = \begin{pmatrix}1 & 1\\ 1 & 0\end{pmatrix} .$$

A row is now a walk along the arrows. The entry of $A^n$ in the row $i$ and the column $j$ counts the walks with $n$ arrows from $i$ to $j$. This table has no negative entries, and for such tables one number decides about the growth: the largest eigenvalue $\rho$, if one can come from every place to every other one. [It has a column $v$ with only positive entries, $Av = \rho v$, and also such a row $u$.](A:lin.positive.frobenius)

:::try enclosed
Let $s_i(n)$ be the number of walks with $n$ arrows that begin at the place $i$. Show with the positive column $v$ that $s_i(n)$ lies between two fixed positive multiples of $\rho^n$. So the growth of the rule is $\rho$.
+++ A hint
$s_i(n)$ is a coordinate of $A^n\mathbf 1$, where $\mathbf 1$ is the column of ones. Compare $\mathbf 1$ with $v$.
+++ Ours
Let $c$ be the least and $C$ the greatest coordinate of $v$. Then $\frac1Cv \le \mathbf 1 \le \frac1cv$ in each coordinate. As $A$ has no negative entries, this stays true if we multiply by $A$: $\frac1C\rho^nv \le A^n\mathbf 1 \le \frac1c\rho^nv$. So each $s_i(n)$ lies between $\frac cC\rho^n$ and $\frac Cc\rho^n$. The $n$-th roots of both bounds tend to $\rho$.
:::

For our table $\rho^2 = \rho + 1$, and we have $\varphi$ again. But now it works for *every* finite list of forbidden blocks, at first if the places are connected. If the longest one has $m$ signs, it is enough to remember the last $m - 1$ of them.

:::piece rule
:::

:::try crossroads
Forbid the four blocks $100$, $010$, $110$ and $101$. Which rows are left, and what is the growth? And in general: how does one see from the arrows whether the growth is larger than $1$?
+++ A hint
In which rows does a $0$ never follow a $1$?
+++ Another hint
Look at the arrows. Can one come back to the same place in two different ways?
+++ Ours
All blocks with "$10$" are forbidden, so from three signs on the rows are $0\ldots01\ldots1$. There are $n + 1$ of them, and $\sqrt[n]{n + 1}$ tends to $1$. *There are more and more rows, and yet the freedom for each sign is $0$.* One decides only once.

The reason can be seen in the arrows. Suppose that one can leave a place and come back to it for the first time on two different ways, with $k$ and with $l$ arrows. Then $l$ rounds of the first kind and $k$ rounds of the second kind are both $kl$ arrows long, and they are different. So in $mkl$ steps one has at least $2^m$ possibilities, and $\rho \ge 2^{1/(kl)} > 1$.

If there is no such place, each round trip lives alone. Whoever leaves it never returns. So a walk is known if one knows where it begins, when it leaves its round trips, and by which arrows. For $n$ steps these are at most about $n^s$ possibilities, up to a fixed factor, where $s$ is the number of places. So the growth is not larger than $1$. It is $1$ if there is a round trip at all. Without any the rows come to an end.
:::

*So freedom needs a crossroads to which one can return.* (If the places are not all connected, each group of connected places has its own eigenvalue, and the largest one is the growth: a walk changes its group only a few times.)

Let all places be connected again. This gives another way to find the number, without a table. Look only at the ways that lead from a place back to itself for the first time. In our rule these are, seen from the place "last sign $0$", the way $0$ with one sign and the way $10$ with two signs. Every row that ends with $0$ is laid from these two bricks.

:::try bricks
There are bricks of the lengths $l_1, l_2, \ldots, l_k$ (some lengths may be equal). Let $b(n)$ be the number of rows of bricks that have together the length $n$, with $b(0) = 1$. Let $x \ge 1$ be the number with $x^{-l_1} + \cdots + x^{-l_k} = 1$. Show that $b(n) \le x^n$. And show that there is also a bound from below, $b(n) \ge c\,x^n$ with a fixed $c > 0$ for all large $n$, if $b(n)$ is positive from some $n$ on.
+++ A hint
Which brick is the last one? This gives $b(n)$ from earlier values.
+++ Another hint
For the second bound choose $c$ such that it is true for as many consecutive $n$ as the longest brick has units.
+++ Ours
If the last brick has the length $l_i$, there are $b(n - l_i)$ possibilities for the others. So $b(n) = \sum_ib(n - l_i)$ for $n \ge 1$, where $b$ is $0$ for negative numbers. If the bound is true for all smaller numbers, then $b(n) \le \sum_ix^{n - l_i} = x^n$.

Let $L$ be the length of the longest brick, and let $b$ be positive from $n_0$ on. Among the $L$ numbers $b(n)\,x^{-n}$ with $n_0 \le n < n_0 + L$ let $c$ be the least one. For the next $n$ all $n - l_i$ are at least $n_0$, so $b(n) \ge \sum_ic\,x^{n - l_i} = c\,x^n$, and so on.
:::

:::law The law of the bricks
If the rows of a rule are laid from bricks of the lengths $l_1, \ldots, l_k$ in exactly one way, up to a bounded piece at each end, if every row of bricks is allowed, and if the lengths have no common divisor except $1$, then its growth $\lambda$ is the number with
$$\lambda^{-l_1} + \lambda^{-l_2} + \cdots + \lambda^{-l_k} = 1 .$$
:::

(If the lengths have no common divisor, [all large numbers are sums of them](A:prob.chains.aperiodic.proof), so $b(n)$ is positive from some $n$ on.) For $0$ and $10$ we get $\frac1\lambda + \frac1{\lambda^2} = 1$, and this is $\varphi$ once more.

Claude Shannon wrote down this equation in [1948](https://people.math.harvard.edu/~ctm/home/text/others/shannon/entropy/entropy.pdf), for the telegraph. There a dot takes $2$ units of time, a dash $4$, the space between letters $3$ and the space between words $6$, and no two spaces may follow each other. So the bricks are a dot, a dash, and each of the two spaces together with the dot or the dash after it. Their lengths are $2$, $4$, $5$, $7$, $8$ and $10$. The equation gives $0.539$ bits for each unit of time. *This is what a telegraph can carry, and no skill of the operator will change it.*

:::found
A rule with a finite memory is a table without negative entries. Its largest eigenvalue is the growth, and if the places are connected, one finds it also from the round trips at a single place.
:::

# Room on a disc
@ Can one really use the freedom?

On a compact disc there is a spiral of small pits. A $1$ stands where a pit begins or ends, a $0$ where nothing changes. Two changes must not be too close, or the light does not see them. And they must not be too far apart, or the player loses count. So there is a rule: *between two ones there are at least two and at most ten zeros.* The music, however, consists of free bits. [Each eight of them are written as fourteen signs that obey the rule, and three more signs join them to the next ones.](https://en.wikipedia.org/wiki/Eight-to-fourteen_modulation) So $17$ signs carry $8$ bits. That is $0.471$ for each sign.

:::try discs
How much would be possible? Which bricks does this rule have, and what is the equation?
+++ A hint
A brick is a $1$ with the zeros after it.
+++ Ours
The bricks are $100$, $1000$ and so on up to a $1$ with ten zeros. They have the lengths $3, 4, \ldots, 11$. The equation $\lambda^{-3} + \cdots + \lambda^{-11} = 1$ has the solution $\lambda \approx 1.456$, and $\log_2\lambda \approx 0.542$. So nearly seven eighths of what is possible is used.
:::

But *is* it possible? That there are enough rows does not yet mean that one can write any message into them and read it again. Let us try it with our first rule. Its freedom is $0.694$, and this is more than $\frac23$. So two free bits should fit into three signs. *Translate any row of bits into a row without neighbouring ones, three signs for each two bits, such that it can be read back.*

The first idea is a dictionary. There are four pairs of bits, so we need four words with three signs which may follow each other in any order.

:::try dictionary
Show that there are no four such words. How many are there at most? What about dictionaries with longer words: $2k$ bits are written as $3k$ signs, and again the words may follow each other in any order. Show that this works for some $k$.
+++ A hint
If a word that begins with $1$ is in the dictionary, no word may end with $1$.
+++ Another hint
Words that end with $0$ may always follow each other. There are $a(3k - 1)$ of them. Compare with $4^k$.
+++ Ours
If a word begins with $1$ and a word ends with $1$, they must not be neighbours. So all words of the dictionary end with $0$ or all begin with $0$. With three signs there are $a(2) = 3$ of each kind. So three is the most.

With $3k$ signs there are $a(3k - 1)$ words of each kind. This number grows like $\varphi^{3k}$ up to a factor, and $\varphi^3 \approx 4.236$ is larger than $4$. So at last it is larger than $4^k$. One has to wait: $3 < 4$, $13 < 16$, $55 < 64$, $233 < 256$, $987 < 1024$. For $k = 6$ we have $4181 > 4096$. *A dictionary with $4096$ words of $18$ signs does it.*
:::

This works for every rule and every speed below its freedom, if one can join the words by a few signs. But who wants to look up $4096$ words? There is a better way, and it begins with a table of whole numbers.

A step now consists of three signs. The places are again "last sign $0$" and "last sign $1$". From the first place five words are possible: $000$, $010$, $100$ lead back to it, $001$ and $101$ lead to the second place. From the second place only three words are possible: $000$ and $010$ lead to the first place, $001$ to itself. *So at the first place there is one way too many, and at the second one is missing.* We need four at each place. Can the rich place help the poor one? In the long run one can go on from the first place in about $\varphi \approx 1.6$ times as many ways as from the second. In small whole numbers this is about $2$ to $1$.

:::try split
Give the first place the weight $2$ and the second one the weight $1$. For each place add the weights of the places to which its ways lead. Compare the sums with four times its own weight. How could one cut the first place into two halves, so that each half and the second place have at least four ways?
+++ A hint
The first place has the sum $2 + 2 + 2 + 1 + 1 = 8$, and this is $4 \cdot 2$. If the place is cut into two halves $P$ and $Q$, a word that leads to it can lead to $P$ or to $Q$. So it counts twice.
+++ Another hint
Now you have eight ways for $P$ and $Q$ together. Give four to each. Which words has the second place?
+++ Ours
The second place has the sum $2 + 2 + 1 = 5 \ge 4$. After the cut its words $000$ and $010$ lead to $P$ or to $Q$. These are four ways. We do not need $001$ there.

The first place has $000$, $010$ and $100$, each to $P$ or to $Q$, and $001$ and $101$. We give to $P$ the four ways with $000$ and $010$, and to $Q$ the four others: $100$ to $P$, $100$ to $Q$, $001$ and $101$.

Now compare: the second place has exactly the same ways as $P$. So we may put them together. *Two places are enough.*
:::

Here is the whole machine. It stands at $P$ or at $Q$, reads two bits, writes three signs and goes on. At the very end it writes one more word, $000$ at $P$ and $100$ at $Q$, to show where it has stopped.
$$\begin{array}{c|cc}
\text{bits} & \text{at } P & \text{at } Q\\ \hline
00 & 000 \to P & 100 \to P\\
01 & 000 \to Q & 100 \to Q\\
10 & 010 \to P & 001 \to P\\
11 & 010 \to Q & 101 \to P
\end{array}$$

:::piece disc
:::

:::try read_back
You see only the signs. How do you find the bits? And show that a single wrong sign, a scratch on the disc, spoils at most four bits.
+++ A hint
Which words are written at $P$, and which at $Q$?
+++ Another hint
$000$ can mean $00$ or $01$. What makes the difference, and where does one see it?
+++ Ours
At $P$ only $000$ and $010$ are written, at $Q$ only $100$, $001$ and $101$. So each word betrays where the machine stood. And the word after it betrays where the machine went. So a word together with the next one gives the two bits: $000$ means $00$ if the next word is one of $P$, and $01$ if it is one of $Q$. (For the last pair this is what the additional word is for.)

A pair of bits depends only on its own word and on the next one. If a word is wrong, only its own pair and the pair before it can become wrong. *The machine looks ahead by one word, so an error reaches back by one word and no further.*
:::

And this is not only luck. Roy Adler, Don Coppersmith and Martin Hassner showed in 1983 that it always works. If a rule comes from a finite list of blocks and has at least the freedom $\frac pq$, there is such a machine that writes $p$ bits as $q$ signs, and one needs to see only a bounded piece of the row to read back a bit ([Theorem 4.8 here](https://ronny.cswp.cs.technion.ac.il/wp-content/uploads/sites/54/2016/05/chapters1-9.pdf)). They, too, begin with a column $x$ of whole numbers, none negative and not all $0$, for which $A^qx \ge 2^px$, and then they cut places until none has a weight larger than $1$. Our small machine is an example in the same book. Hard discs were written with such rules, for example [with at least two and at most seven zeros between ones, and one bit on two signs](https://en.wikipedia.org/wiki/Run-length_limited).

:::try no_better
Show that nobody can do better: if a machine with finitely many places writes $p$ bits as $q$ signs, and one can read the bits from the signs and from the places where the machine began and ended, then $\frac pq \le \log_2\lambda$.
+++ A hint
How many rows of $pm$ bits are there, and how many allowed rows of $qm$ signs?
+++ Ours
Let the machine have $s$ places. The $2^{pm}$ rows of bits must give different results, and there are at most $s^2\,a(qm)$ results. So $2^p \le \sqrt[m]{s^2}\,\sqrt[m]{a(qm)}$. For large $m$ the right side tends to $\lambda^q$. So $p \le q\log_2\lambda$.
:::

:::answer 1
You have counted rows, found an eigenvalue and written bits on a disc. **How much freedom does a rule leave?**
:::

:::found
The freedom is not only a number for the count of rows. It says exactly how much one can write. A machine with two places comes near, with $0.667$ of $0.694$ bits. Where does the small rest go?
:::

# An unfair coin
@ Who writes most freely?

Now nobody dictates anything. A writer goes along the row and decides by chance. After a $1$ they must write $0$. After a $0$ they toss a fair coin: heads means $1$, tails means $0$. This looks like the freest writer in the world. Whenever there is a choice, both possibilities are equally likely.

:::try unequal
The writer begins after a $0$ and writes three signs. How likely is each of the five allowed rows?
+++ Ours
$000$ and $001$ need three tosses, so they have the chance $\frac18$ each. For $010$ the last sign is forced, so its chance is $\frac14$. For $100$ and $101$ the second sign is forced, and they have $\frac14$ each. *The fair coin prefers rows with many ones.* There it is asked less often.
:::

So this writer does not treat all rows alike. To compare writers we need a measure for the freedom of chance. If something has the chance $p$, let its *surprise* be $\log_2\frac1p$ bits. A fair coin gives one bit, and something certain gives none. If two things happen one after the other, the chances are multiplied and the surprises are added. The mean surprise of a choice is
$$H = \sum_xp(x)\log_2\frac1{p(x)} .$$

:::try ceiling
A choice has $N$ possibilities, with any chances. Show that its mean surprise is at most $\log_2N$, and that only equal chances reach this.
+++ A hint
Look at $H - \log_2N = \sum_xp(x)\log_2\frac1{N\,p(x)}$.
+++ Another hint
$\ln y \le y - 1$, with equality only for $y = 1$.
+++ Ours
We may leave out the $x$ with $p(x) = 0$. By the hint $\ln\frac1{Np(x)} \le \frac1{Np(x)} - 1$. Multiply by $p(x)$ and add: $\sum_xp(x)\ln\frac1{Np(x)} \le \sum_x\bigl(\frac1N - p(x)\bigr)$, where only the $x$ with $p(x) > 0$ are counted. These are at most $N$, so this is at most $1 - 1 = 0$. Equality needs $Np(x) = 1$ for all these $x$, and that there are $N$ of them.
:::

*So the freedom of the rule is a ceiling for every writer.* A row of $n$ signs is one choice among $a(n)$ possibilities. So the mean surprise of a whole row is at most $\log_2a(n)$, however the writer decides, and with however much memory. In long rows the mean surprise for each sign cannot stay above $\log_2\lambda$.

Does the writer with the fair coin reach it? In a long row let $s$ be the share of the ones. A $1$ is written if the sign before is a $0$ and the coin falls on heads. So $s = \frac12(1 - s)$, and $s = \frac13$. In two thirds of all places the coin is tossed, and each time it gives one bit. That is $0.667$ for each sign, and the ceiling is $0.694$.

:::piece coin
:::

:::try best_coin
Let the coin give $1$ with the chance $p$. Show that the mean surprise for each sign is
$$h(p) = \frac{p\log_2\frac1p + (1 - p)\log_2\frac1{1 - p}}{1 + p} .$$
For which $p$ is it largest?
+++ A hint
The share of the places where the coin is tossed is $1 - s$, and now $s = p(1 - s)$.
+++ Another hint
Instead of a derivative you can guess: which coin gives the same chance to all rows with the same number of signs and the same end? Compare the chance of $00$ with the chance of $10$.
+++ Ours
From $s = p(1 - s)$ we get $1 - s = \frac1{1 + p}$, and this times the surprise of one toss is $h(p)$.

We begin after a $0$ and compare two ways to a $0$ with two signs. $00$ has the chance $(1 - p)^2$, and $10$ has the chance $p \cdot 1$. They are equal if $(1 - p)^2 = p$. With $r = 1 - p$ this is $r^2 + r = 1$, so $r = \frac1\varphi$ and $p = \frac1{\varphi^2} \approx 0.382$. For this coin each $0$ after a $0$ has the chance $\varphi^{-1}$, and each pair $10$ the chance $\varphi^{-2}$. So every row with $n$ signs from $0$ to $0$ has the chance $\varphi^{-n}$, a factor $\varphi^{-1}$ for each sign. Its surprise is $n\log_2\varphi$. So $h(p) = \log_2\varphi$. This is the ceiling.

No other coin reaches it. For any $p$ we have, again by $\ln y \le y - 1$, that $p\log_2\frac1p + (1 - p)\log_2\frac1{1 - p}$ is at most $p\log_2\varphi^2 + (1 - p)\log_2\varphi = (1 + p)\log_2\varphi$, with equality only for $p = \varphi^{-2}$. Divide by $1 + p$.
:::

*The freest writer uses an unfair coin.* They write a $1$ less often than they might, because a $1$ takes away the next choice.

:::found
A rule can be measured by counting rows, and also by surprise. Both give the same number, if the writer thinks of what comes afterwards.
:::

# From both ends
@ How does the freest writer decide?

For two places we found the coin by trying. For any table we need a principle. How much is it worth to stand at the place $i$? One can count: from $i$ there are $s_i(n)$ ways to go on for $n$ steps. For large $n$ these numbers are, up to a common factor, nearly like the coordinates of the positive column $v$, at least if [the lengths of all round trips have no common divisor](A:lin.positive.growth). *So $v_i$ is the future of the place $i$.* Then the freest writer should go from $i$ to $j$ in proportion to $v_j$.

Let $a_{ij}$ be $1$ if $j$ may follow $i$, and $0$ otherwise, with $Av = \rho v$ and $uA = \rho u$, both positive. One can come from every place to every other one.

:::try fair_walk
Let $p_{ij} = \dfrac{a_{ij}v_j}{\rho\,v_i}$. Show that these are chances, that is, that $\sum_jp_{ij} = 1$ for each $i$. The walk stands at $i$. How likely is it that it now takes one given way with $n$ steps, which ends at $j$? In the long run, which share $q_i$ of its time does the walk spend at the place $i$?
+++ A hint
In the product along a walk nearly everything cancels.
+++ Another hint
The shares must satisfy $\sum_iq_ip_{ij} = q_j$. Try a product of two numbers that belong to $i$.
+++ Ours
$\sum_ja_{ij}v_j = \rho v_i$, so the sum is $1$. Along a walk each $v$ in the middle occurs once above and once below. What remains is $\frac{v_j}{v_i\rho^n}$. *All walks with the same length and the same ends are equally likely.*

Take $q_i = u_iv_i$, and choose the factor of $u$ such that the sum is $1$. Then $\sum_iq_ip_{ij} = \sum_iu_i\frac{a_{ij}v_j}\rho = u_jv_j$. As one can come from every place to every other one, the table of the $p_{ij}$ has [only one such row up to a factor](A:lin.positive.frobenius), and it gives the shares.
:::

*The share of a place is its past times its future.* Under the same condition as before, the number $u_i$ counts, up to a factor, how many long ways lead to $i$, and $v_i$ how many lead on from there.

:::law The freest writer
Let a rule have finitely many places, with a way from every place to every other one, and the growth $\rho$. A writer goes from $i$ to $j$ with the chance $q_{ij}$, where $q_{ij} = 0$ if $j$ may not follow $i$, and is at the place $i$ with the share $q_i$, so $\sum_iq_iq_{ij} = q_j$. Then the mean surprise for each step satisfies
$$\sum_iq_i\sum_jq_{ij}\log_2\frac1{q_{ij}} \le \log_2\rho ,$$
with equality only for the chances $q_{ij} = \dfrac{a_{ij}v_j}{\rho v_i}$.
:::

:::try freest
Prove the law. First calculate the mean of $\log_2\frac1{p_{ij}}$ for *any* such writer $q$, where $p_{ij}$ are the chances from the task before.
+++ A hint
$\log_2\frac1{p_{ij}} = \log_2\rho + \log_2v_i - \log_2v_j$ along each arrow. What is the mean of the last two terms?
+++ Another hint
For one place: $\sum_jq_{ij}\log_2\frac{p_{ij}}{q_{ij}} \le 0$ by $\ln y \le y - 1$.
+++ Ours
At the beginning of a step the writer is at $i$ with the share $q_i$, and at the end with the same share. So the means of $\log_2v_i$ and of $\log_2v_j$ are equal, and they cancel:
$$\sum_iq_i\sum_jq_{ij}\log_2\frac1{p_{ij}} = \log_2\rho .$$
*Against the chances $p$ every writer has the same mean surprise.* Now subtract the surprise of $q$ about itself. For each $i$ we have, with $\ln y \le y - 1$ and only the $j$ with $q_{ij} > 0$,
$$\sum_jq_{ij}\ln\frac{p_{ij}}{q_{ij}} \le \sum_j(p_{ij} - q_{ij}) \le 0 .$$
So the mean surprise of $q$ is at most $\log_2\rho$. If it is equal, then $q_{ij} = p_{ij}$ for all $i$ with $q_i > 0$ and all $j$. As $p_{ij} > 0$ along every arrow, from such an $i$ one gets with positive shares to every place that can be reached. These are all places.
:::

A writer may also remember more than the place, say the last $k$ signs. Then take as places the allowed blocks of $k$ signs, with $k$ large enough for the rule. The table is larger, but the rows are the same, so the growth is the same, and the best chances are the same, too. *So among all writers who look back at a fixed number of signs there is only one freest.*

Already Shannon's paper of 1948 has these chances (its Theorem 8). Now take the $17\,711$ rows with twenty signs once more, and draw one of them, *each with the same chance*. Nobody writes it from the left to the right. It is there at once.

:::try middle
How likely is it that the last sign of this row is a $1$? And the tenth sign? Guess first which is more likely.
+++ A hint
How many allowed rows have a $1$ at the end? What may stand beside it?
+++ Another hint
If the tenth sign is a $1$, then $0$ stands on both sides. What is left on the right and on the left?
+++ Ours
If the last sign is $1$, the one before it is $0$, and the $18$ signs before that are free. So the chance is $\frac{a(18)}{a(20)} = \frac{6765}{17711} \approx 0.382$. This is the unfair coin $\frac1{\varphi^2}$.

If the tenth sign is $1$, the signs $9$ and $11$ are $0$. There remain $8$ signs on the left and $9$ on the right. The chance is $\frac{a(8)\,a(9)}{a(20)} = \frac{55 \cdot 89}{17711} \approx 0.276$. *In the middle a one is much rarer than at the end.* At the end it disturbs one neighbour, in the middle two. And $0.276$ is, up to a tiny error, the share $u_iv_i$, for the place "last sign $1$": $\frac1{1 + \varphi^2}$.
:::

:::piece middle
:::

:::answer 2
Counting, writing, being surprised: three ways to the same number, and one writer who reaches it. **How much freedom does a rule leave?**
:::

:::found
The freest writer decides by one kept vector, the future of each place. How often they are at a place is told by both, the past times the future. If a rule has finitely many places and all are connected, there is only one such writer.
:::

# Prices
@ What if nothing is forbidden, but everything costs?

Few things in the world are strictly forbidden. Most are only expensive. Let two ones side by side be allowed again, but each such pair makes a row count less: it gets the weight $t$ with $0 \le t \le 1$. A row with $k$ pairs has the weight $t^k$. For $t = 0$ this is the prohibition, and for $t = 1$ there is no rule at all. In between the table is
$$M = \begin{pmatrix}1 & 1\\ 1 & t\end{pmatrix}, \qquad \rho(t) = \frac{1 + t + \sqrt{(1 - t)^2 + 4}}2 .$$
The sum of the weights of all rows with $n$ signs grows like $\rho(t)^n$. So the growth goes from $\varphi$ to $2$ as the price falls.

:::try same_proof
Let $M$ be any table with weights $m_{ij} \ge 0$, and a way of positive weights from every place to every other one. A writer goes from $i$ to $j$ with the chance $q_{ij}$, only where $m_{ij} > 0$. Show that
$$(\text{mean surprise}) + (\text{mean of }\log_2m_{ij}) \le \log_2\rho(M) .$$
For which writer does equality hold?
+++ A hint
Take $p_{ij} = \frac{m_{ij}v_j}{\rho v_i}$ and go through the old proof.
+++ Ours
Now $\log_2\frac1{p_{ij}} = \log_2\rho + \log_2v_i - \log_2v_j - \log_2m_{ij}$. The mean for the writer $q$ is $\log_2\rho$ minus the mean of $\log_2m_{ij}$, because the terms with $v$ cancel as before. The surprise of $q$ about itself is at most this, with equality only for $q = p$. *Nothing in the proof used that the weights are $0$ or $1$.*
:::

Since $\log_2m_{ij}$ is negative for a weight less than $1$, we can call $-\log_2m_{ij}$ the *price* of a step, in bits. Then the law says: **surprise minus price is at most $\log_2\rho$.** Whoever wants to be free and pays for it finds the best way between both by the kept vectors. The higher the price of a pair, the rarer it is in the best writer's rows, but it is never quite absent.

:::piece price
:::

What is it good for? With prices one can count rows that no list of blocks describes.

:::try tenth
In a row without a rule on average a quarter of the places have two ones side by side. How many rows are there in which *at most a tenth* of all places have a pair of ones? Show for every $t$ with $0 < t \le 1$ that their number grows at most like $\bigl(\rho(t)\,t^{-1/10}\bigr)^n$. Which $t$ is best?
+++ A hint
Each of these rows has at least the weight $t^{n/10}$.
+++ Another hint
Use the piece to find the $t$ for which the writer has the pair at a tenth of the places.
+++ Ours
Let there be $N$ such rows. Their weights together are at least $N\,t^{n/10}$, and all weights together are at most $C\rho(t)^n$ with a fixed $C$. So $N \le C\bigl(\rho(t)\,t^{-1/10}\bigr)^n$.

The best bound is the least one. The derivative of $\log_2\rho(t) - \frac1{10}\log_2t$ is $0$ exactly if $t\,\frac{\rho'(t)}{\rho(t)} = \frac1{10}$. The left side is the share of the pairs in the rows of the best writer for $t$. For if one takes the derivative of $uMv = \rho\,uv$ with $uv = 1$, only the change of $M$ remains, so $\rho' = u_1v_1$, where the index $1$ means "last sign $1$". And the writer has the share $u_1v_1$ of ones, after each of which comes a second one with the chance $\frac t\rho$. The piece shows a tenth at $t \approx 0.475$. This gives the growth $1.908$, so $0.932$ bits for each sign remain. *And no smaller growth is possible.* Take a $t$ that is a little smaller. The best writer for it has pairs at less than a tenth of the places, so nearly all of their long rows are among our $N$ rows. The few others have together a small chance $\delta$, and to the surprise of the whole row they add at most $\delta n + 1$ bits. So by the task on the ceiling $\log_2N$ is at least the surprise of the row, up to a small part of $n$. By the law this surprise is $n\bigl(\log_2\rho(t) - \alpha\log_2t\bigr)$ with the share $\alpha$ of the pairs. Now let $t$ go back to $0.475$.
:::

So a price is a handle: one turns it until the mean is what one wants. In physics $t$ is $e^{-E/T}$, with the energy $E$ of a pair and the temperature $T$, and the best writer is what nature does. A row of small magnets, of which each one feels only its neighbours, is such a writer.

:::try no_jump
Show that such a row never changes suddenly. If the weights $m_{ij}$ of the arrows are changed smoothly and stay positive, then $\rho$, $u$ and $v$ change smoothly, and so do all chances and shares.
+++ A hint
$\rho$ is a root of the characteristic polynomial. What could spoil the smooth change of a root?
+++ Ours
A root moves smoothly with the coefficients as long as it is a simple one (this is the theorem on implicit functions, since the derivative of the polynomial at a simple root is not $0$). It is still the largest one after a small change: its kept vector has changed only a little, so it is still positive, and [only $\rho$ has a positive vector](A:lin.positive.frobenius). And $\rho$ is simple for every table of this kind. The kept vectors with the sum $1$ are the solution of linear equations with exactly one solution, so by Cramer's rule they change smoothly, too.
:::

*A row of finite memory never freezes.* If it gets colder, it becomes more and more orderly, but there is no temperature at which something happens. ([The calculation for magnets](A:prob.ising.one-dimension) shows the same with a formula.) And if one makes all prices $h$ times as high, with $h$ very large, only the round trip counts that is cheapest for each step. [This is the pace of a timetable](R:dev.lin.positive.pace.four-minutes).

:::found
A prohibition is an infinite price. The same table, the same number and the same proof serve for both, and as long as the places stay connected, nothing ever jumps.
:::

# Brackets
@ What if the memory has no end?

As long as the places were connected, no price made a jump and no rule had two freest writers. But there were always finitely many places. Now take four signs: two kinds of brackets, ( and ), [ and ]. The rule is the one that every calculation obeys. *A closing bracket must fit the last bracket that is still open.* So ([]) is allowed, and (] and ([]] are not. Our rows are pieces from the middle of a long text. So at the beginning there may be closing brackets whose partner is not seen, and at the end some brackets may still be open: )](( is allowed.

:::try no_machine
Why is a machine with finitely many places not enough for this rule?
+++ A hint
Take all rows of $n$ opening brackets. After which of them is the same continuation allowed?
+++ Ours
There are $2^n$ rows of $n$ opening brackets. For each of them there is exactly one row of $n$ closing brackets that may follow, and it is a different one each time. So a machine that stood at the same place after two of these rows would allow something wrong or forbid something right. It needs at least $2^n$ places, for every $n$. *What must be remembered is the whole list of the open brackets.*
:::

So there is no table and no $\rho$. But a growth there is, because the rule is a list of forbidden blocks, although an infinite one.

:::try three_choices
Show that there are at least $3^n$ allowed rows with $n$ signs.
+++ A hint
Write from the left to the right. How many signs may come next?
+++ Ours
At each step there are three decisions: open a round bracket, open a square one, or close. If something is open, there is only one way to close. If nothing is open, we agree to write ). Different decisions give different rows. For at the first place where two rows of decisions differ, the brackets before are the same, and so the same list is open. Then the three decisions give three different signs. So there are at least $3^n$ rows.
:::

:::try three_again
Show that there are at most $(n + 1)\,3^n$ allowed rows. So the growth is exactly $3$.
+++ A hint
Some rows are missing in the count above: where nothing is open, both closing brackets are allowed. Where in a row does this happen?
+++ Another hint
Cut the row behind the last closing bracket that has no partner in the row. Read the left part from the right to the left.
+++ Ours
Cut the row behind the last closing bracket without a partner. In the right part every closing bracket has its partner. So, read from the left, it is given by a row of three decisions at each step.

In the left part no bracket stays open: an open one before the last closing bracket without a partner would have to be closed first. So every opening bracket there has its partner. Read from the right to the left, the closing brackets take the part of the opening ones, and again there are three decisions at each step: a round one, a square one, or the partner of the last one.

If the left part has $k$ signs, there are at most $3^k \cdot 3^{n - k} = 3^n$ rows, and for $k$ there are $n + 1$ possibilities.
:::

The freedom is $\log_2 3 \approx 1.585$ bits for each sign. Who is the freest writer?

:::try two_writers
One writer goes from the left to the right and takes each of the three decisions with the chance $\frac13$. (If nothing is open, they choose between the two closing brackets by a fair coin.) Show that their mean surprise for each sign tends to the ceiling $\log_2 3$. Then find a second writer who does the same and whose texts look quite different.
+++ A hint
What share of the signs are opening brackets? So how does the number of open brackets change in the long run?
+++ Another hint
What happens to an allowed row if one reads it in a mirror?
+++ Ours
Each decision has the surprise $\log_2 3$, and the coin only adds something. So the mean surprise of a row of $n$ signs is at least $n\log_2 3$, and it is at most $\log_2a(n) \le n\log_2 3 + \log_2(n + 1)$. Divide by $n$.

Two thirds of the signs are opening brackets in the long run. So more and more brackets stay open: in the long run every second opening bracket is never closed. The second writer does the same from the right to the left, with the closing brackets. A mirror makes an allowed row into an allowed one. This writer has the same surprise, but two thirds of their signs are *closing* brackets. *Both are as free as the rule permits, and one glance at a long text shows who wrote it.*
:::

:::piece brackets
:::

Wolfgang Krieger showed in 1974 that there are exactly these two, if one counts only those that are not a mixture of others. (That he did is [reported here](https://arxiv.org/abs/2310.18855).) For a rule with finitely many connected places there is only one. We have proved this for writers who look back at a fixed number of signs, and [it is true for all](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/nonuniqueness-of-measures-of-maximal-entropy-for-subshifts-of-finite-type/DC241B7D4FC7CCFCF6DEEAB3EB798359), as William Parry showed in 1964. So the proof must break down here. It needs a number $v_i$ for the future of each place, and one kept vector for infinitely many places is not certain at all. Here there are two ways to be free: to begin much and to finish little, or the other way round.

:::found
With an endless memory the number is still there, but it no longer has a single face.
:::

# A whole sheet
@ What if there are neighbours above and below?

Take a sheet of squared paper. In each square write $0$ or $1$, and no two ones may be neighbours, neither side by side nor one above the other. How much does a square carry?

Now one cannot go along a row and forget. But one can take *whole rows as signs*. If the sheet is $m$ squares wide, a place is an allowed row with $m$ signs, and one row may follow another if there is nowhere a $1$ below a $1$. Let $T_m$ be this table. It has $a(m)$ rows. Let $\rho_m$ be its growth and $a(m, n)$ the number of allowed sheets with $m$ columns and $n$ rows.

As with rows, a sheet can be cut, and $\sqrt[mn]{a(m, n)}$ tends to a number $\kappa$ when both sides grow. For each $m$ we have $\kappa \le \sqrt[m]{\rho_m}$. But this bound is lazy. For $m = 12$ the table has $377$ rows, and it only gives $\kappa \le 1.512$. At the edge a one has fewer neighbours, and the edge is long.

:::try below
A sheet can be turned: $a(m, n) = a(n, m)$. And the table $T_m$ is symmetric. For such a table and every column $y \ne 0$ we have $\rho_m \ge \dfrac{y^{\mathsf T}T_my}{y^{\mathsf T}y}$. Choose $y = T_m^q\,\mathbf 1$ and show that
$$\kappa \ge \frac{\rho_{2q + 2}}{\rho_{2q + 1}} .$$
+++ A hint
$\mathbf 1^{\mathsf T}T_m^k\,\mathbf 1$ is the number of sheets with $k + 1$ rows.
+++ Another hint
Take the $m$-th root and let $m$ grow. To what does $\sqrt[m]{a(m, n)}$ tend for a fixed $n$, if you turn the sheet?
+++ Ours
We have $y^{\mathsf T}y = \mathbf 1^{\mathsf T}T_m^{2q}\,\mathbf 1 = a(m, 2q + 1)$ and $y^{\mathsf T}T_my = a(m, 2q + 2)$. So $\rho_m \ge \frac{a(m, 2q + 2)}{a(m, 2q + 1)}$.

Take the $m$-th root on both sides. The left one tends to $\kappa$. On the right turn the sheets: $a(m, n) = a(n, m)$ is the number of sheets that are $n$ wide and have $m$ rows, so its $m$-th root tends to $\rho_n$. This gives the claim.
:::

:::try above
Now from above. Wind the sheet up to a tube with the circumference $2q$, so that the first row stands below the last one. Let $\sigma_{2q}$ be the growth of such tubes in the direction of their length. Show that $\kappa \le \sqrt[2q]{\sigma_{2q}}$.
+++ A hint
How many sheets of the width $m$ with $2q$ rows can be wound up? This is the trace of $T_m^{2q}$.
+++ Another hint
The trace is the sum of the powers of all eigenvalues. What sign do they have here?
+++ Ours
A closed walk with $2q$ steps is a sheet of the width $m$ whose last row may be followed by the first one. Their number is the trace of $T_m^{2q}$, and this is $\sum\lambda^{2q}$ over all eigenvalues of $T_m$. These are real, as $T_m$ is symmetric, and *an even power is not negative*. So $\rho_m^{2q} \le \operatorname{tr}T_m^{2q}$.

The same tubes can be read along their length: $2q$ squares around, $m$ squares long. So their number has an $m$-th root that tends to $\sigma_{2q}$. The $m$-th root of the left side tends to $\kappa^{2q}$.
:::

:::piece sheet
:::

Look at how fast it goes. A tube of the circumference $6$ and strips with the widths $5$ and $6$ already enclose $\kappa$ between $1.50304$ and $1.50352$. *Bounds from both sides, as [every positive guess gives them](R:dev.lin.positive.bounds.ten-numbers), only that the guesses are now sheets.* The number itself is $\kappa = 1.503048\ldots$ So a square carries $0.588$ bits. A formula for it is not known. If one draws a diagonal in each square, all in the same direction, and forbids neighbours along it, too, one gets a board of hexagons, and for this Rodney Baxter found the exact value $1.395486\ldots$ [in 1980](https://en.wikipedia.org/wiki/Hard_hexagon_model).

And here the ground gives way in two places.

*The first one: a sheet can freeze.* Give each one the weight $z$ and look for the freest way to fill the plane. If $z$ is large, ones bring a high reward, and there want to be many of them. The best they can do is a chessboard, and there are two of them, with the ones on the black squares or on the white ones. In a row this would have no consequence, since a single gap leads from one pattern to the other. In a sheet a whole border has to be paid for. [For magnets this is a short calculation by Rudolf Peierls](A:prob.ising.peierls). It is proved that for $z < 2.538$ there is only one way to be as free as possible, and [for $z > 5.3506$ there are at least two](https://arxiv.org/abs/1611.01115). Then the squares at a far edge decide on which colour most of the ones stand here. By calculations the change happens near $3.796$.

*The second one: there is no method that decides.* For a row it is easy to see whether a rule leaves anything at all.

:::try row_decides
A rule for rows has $s$ places. Show that it allows rows of every length as soon as it allows a walk with $s$ steps.
+++ Ours
A walk with $s$ steps visits $s + 1$ places, so it visits one of them twice. Between the two visits it has gone round. This round trip can be repeated for ever.
:::

For sheets one can give a rule in the same way, by a finite list of small pieces that must not occur. But Robert Berger proved [in 1966](https://en.wikipedia.org/wiki/Wang_tile): there is no method that tells for every such list whether one can fill the whole plane. There are lists with which one can fill the plane, but never in a pattern that repeats itself, so there is nothing like the round trip to look for. And [Michael Hochman and Tom Meyerovitch](https://arxiv.org/abs/math/0703206) found which numbers occur as the freedom of a sheet: exactly those numbers from $0$ on that a machine can approach from above. For some of them no machine can ever say how close it is.

:::found
A row has one neighbour on each side, and so the past can be put into one vector. A sheet has a border that grows with it. The number stays, but formula, uniqueness and certainty can all be lost.
:::

## Four problems

:::try smooth_steps
Rows are written with the signs $0$, $1$ and $2$, and neighbours may differ by at most $1$. How much does a sign carry? Which share of the signs is $1$ in the rows of the freest writer?
+++ A hint
Look for a positive column that is the same for $0$ and $2$.
+++ Ours
The table is $\begin{pmatrix}1 & 1 & 0\\ 1 & 1 & 1\\ 0 & 1 & 1\end{pmatrix}$. For $v = (1, x, 1)$ we need $1 + x = \rho$ and $2 + x = \rho x$. So $x^2 = 2$ and $\rho = 1 + \sqrt2$. A sign carries $\log_2(1 + \sqrt2) \approx 1.272$ bits. The table is symmetric, so $u = v$, and the shares are in the ratio $1 : 2 : 1$. *Half of all signs are $1$.*
:::

:::try even_ones
Now ones may only stand in groups of even length: between two zeros there are $0$, $2$, $4$, ... of them. Show that no finite list of blocks describes this rule. Find its growth all the same. How does it differ from the brackets?
+++ A hint
If all blocks of the list have at most $m$ signs, look at a long odd group of ones between two zeros.
+++ Another hint
Which bricks are there?
+++ Ours
Suppose that there is such a list, with blocks of at most $m$ signs. Take an odd group of more than $m$ ones between two zeros. Every piece with at most $m$ signs of it also occurs in a row with a longer even group. So no block of the list stands in it, although the row is forbidden.

Still the rows between zeros are laid from the bricks $0$ and $11$, with the lengths $1$ and $2$. So the growth is again $\varphi$. *The list is infinite, but one has to remember only one thing: whether the number of ones is even or odd.* For the brackets no finite memory is enough. What counts is not the length of the list but the number of places. ([When finitely many places are enough](A:top.symbolic.sofic) can be read from the different ways to go on.)
:::

:::try dearest
You must forbid one single block of three signs. By which one do you lose the least freedom, and by which one the most? In rows of free signs all eight blocks are equally frequent. So why is there a difference at all?
+++ A hint
By exchanging $0$ and $1$ and by reading backwards only three cases remain: $000$, $010$ and $001$.
+++ Another hint
For $000$ take as bricks a $1$ with the zeros after it. For $001$: what can follow after two zeros?
+++ Ours
Without $000$ the bricks are $1$, $10$ and $100$, so $\frac1\lambda + \frac1{\lambda^2} + \frac1{\lambda^3} = 1$ and $\lambda \approx 1.839$. Without $001$ only zeros can follow after two zeros. Before that the row is laid from $1$ and $01$. These bricks alone give the growth $\varphi$. The zeros at the end may have any length, but that changes nothing: there are at most $b(n) + b(n - 1) + \cdots + b(0) \le \varphi^n + \varphi^{n - 1} + \cdots + 1$ rows, and this is less than a fixed multiple of $\varphi^n$. So $\lambda = \varphi \approx 1.618$. For $010$ take the table with the four places $00$, $01$, $10$ and $11$. Its eigenvalues satisfy $x(x^3 - 2x^2 + x - 1) = 0$, and the largest one is $\lambda \approx 1.755$.

*So $000$ costs the least and $001$ the most.* All blocks are equally frequent, but $000$ comes in clumps: in $00000$ it stands three times. If it is as frequent as the others and comes in clumps, one expects more rows without it. The block $001$ can never overlap with itself, so it is spread evenly and is hard to avoid.
:::

:::try for_nothing
Can one forbid a block that does occur in allowed rows, and lose no freedom?
+++ A hint
[If one can come from every place to every other one, a smaller entry in the table makes $\rho$ smaller.](A:lin.positive.monotone) What if one cannot?
+++ Ours
Yes, if the places are not all connected. Take the signs $0$, $1$ and $2$. After $2$ only $2$ may follow, and otherwise everything is allowed. So the rows are any row of $0$ and $1$ and then twos. The growth is $2$. (There are $2^n + 2^{n - 1} + \cdots + 1$ rows.) If we forbid $22$, a $2$ can only stand at the end. There are $2^n + 2^{n - 1}$ rows, and the growth is still $2$.

If all places are connected, it is impossible. For a list of blocks we may take as places all allowed blocks of a fixed length that is large enough. Then the new prohibition removes at least one arrow, and by the law in the hint the growth falls. *Where one can return, every prohibition costs something.*
:::

## Still open

**Is there a formula for $\kappa$?** Nobody has found one for the sheet without neighbouring ones. One can calculate the number to dozens of digits, and [a paper of 2025](https://arxiv.org/abs/2507.04007) improves on them once more. But whether it is, for example, a root of a polynomial with whole coefficients, as Baxter's number is, we do not know.

**At which reward does the sheet freeze?** Between $2.538$ and $5.3506$ nothing was proved in the paper of 2018 that we have quoted. That there is only one such value, below which there is one way and above which there are two, is what everybody expects.

:::answer 3
You have a row, a disc, an unfair coin, a price, two kinds of brackets and a sheet. **How much freedom does a rule leave?**
:::

:::ours
A rule leaves one number. The rows that it allows grow like the powers of $\lambda$, and $\log_2\lambda$ says how many free signs one of its signs is worth. This number is exact in every sense that we have tried. As many bits as it promises can be written, up to as little as one likes, and none beyond. No writer can surprise us more, and there is one who surprises us as much. If prohibitions are softened to prices, the same number becomes the best that one can get if one weighs surprise against cost.

If the memory is finite, all of this stands in one table without negative entries: the number is its largest eigenvalue. If one can also come from everywhere to everywhere, there is exactly one freest writer. They decide by the ways that lead on, and where they are how often is the ways that lead here times the ways that lead on. And all of this changes smoothly with the prices.

If the memory has no end, the number remains, since a row can still be cut. But the rest may go. Brackets have two freest writers. A sheet can have two as well, if its ones are rewarded enough, its number has no formula that anybody knows, and no method decides for every rule for sheets whether it leaves anything at all.
:::

:::found
Whoever is free thinks of the choices that come after this one. For this a fair coin is not enough. One needs a number for the future of each place, and a table without negative entries has it.
:::
