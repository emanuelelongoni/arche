title: Equal to its own square
question: When does a ring come apart as a product, and how can one tell from inside?
design: split-ring
needs: remainders (clock arithmetic), the greatest common divisor, continuous functions, two by two matrices; the reading dev.ring.splitting.idempotent.one-element helps
colour: #4c6a1d
form: chapters

# Ending in 76
@ Which endings never get lost?

Take any two numbers that end in $76$, such as $176$ and $3276$, and multiply them. You get $576576$. It ends in $76$ again. That is no accident: *however many numbers ending in $76$ you multiply, the last two digits stay.*

With most endings this goes wrong at once. Numbers that end in $77$ have a product ending in $29$. So what is special about $76$? The last two digits of a product depend only on the last two digits of the factors. So it is enough that one single square behaves: $76 \cdot 76 = 5776$.

Say that an ending **keeps itself** if the square of a number with this ending has the same ending. The digit $6$ does, since $6 \cdot 6 = 36$. The digit $5$ does, since $5 \cdot 5 = 25$. Are there longer ones than $76$?

:::piece ending
:::

*Begin with $6$ or with $5$, and put digits in front. Yellow digits of the square are as they should be.*

:::try front
Which digit has to stand in front of $76$? Find it without trying all ten. Then say why, for every ending that keeps itself and has the last digit $6$, there is exactly one digit that can stand in front.
+++ A hint
Write the longer number as $76 + 100d$ and square it. What matters for the last three digits?
+++ Another hint
$2 \cdot 76 \cdot 100d = 15200d$, and only the last three digits of it matter.
+++ Ours
We have $(76 + 100d)^2 = 5776 + 15200d + 10000d^2$. The hundreds digit comes from $7$ and from $2d$. It should be $d$ again. So $7 + 2d$ and $d$ must have the same last digit, and $7 + d$ must end in $0$. Hence $d = 3$. Indeed $376 \cdot 376 = 141376$.

In general let $e$ be an ending of $k$ digits that keeps itself, with the last digit $6$. Then $e^2 = e + 10^kc$ with a whole number $c$. And
$$(e + 10^kd)^2 = e + 10^k(c + 2ed) + 10^{2k}d^2.$$
This should be $e + 10^kd$, up to multiples of $10^{k + 1}$. So $c + 2ed - d = c + (2e - 1)d$ must be a multiple of $10$. The number $2e - 1$ ends in $1$, because $e$ ends in $6$. So the last digit of $c + d$ must be $0$, and there is exactly one such digit $d$.
:::

With $5$ in the last place it is the same: there $2e - 1$ ends in $9$, and $c - d$ must end in $0$. So the two beginnings $5$ and $6$ grow on and on, and there is never a choice.

:::try last
Which endings of one digit keep themselves? Which ones of two digits? (Zeros in front are allowed.)
+++ A hint
The numbers $0$ and $1$ are their own squares. So the endings $00$ and $01$ belong to the list.
+++ Ours
Of the squares $0, 1, 4, 9, 16, 25, 36, 49, 64, 81$ those of $0, 1, 5, 6$ end in the right digit. An ending of two digits that keeps itself has such a last digit, and in front of each there is exactly one digit that fits. For $0$ and $1$ this is the digit $0$: with $e = 0$ and $c = 0$ one needs $-d$ to end in $0$, with $e = 1$ and $c = 0$ one needs $d$ to end in $0$.

So there are four: $00$, $01$, $25$ and $76$. For three digits they are $000$, $001$, $625$ and $376$.
:::

:::law Four endings
For every $k \ge 1$ exactly four endings with $k$ digits keep themselves: $0\dots00$, $0\dots01$, one that ends in $5$ and one that ends in $6$. The last two add up to $10^k + 1$.
:::

Look at the sum: $5 + 6 = 11$, $25 + 76 = 101$, $625 + 376 = 1001$.

:::try partner
Why does the sum have to be $10^k + 1$?
+++ A hint
Let $e$ keep itself. What is the square of $1 - e$?
+++ Ours
$(1 - e)^2 = 1 - 2e + e^2$. If $e^2$ and $e$ have the same last $k$ digits, then up to multiples of $10^k$ this is $1 - 2e + e = 1 - e$. So with $e$ also $1 - e$ keeps itself, or rather $10^k + 1 - e$, if one prefers positive numbers.

If $e$ ends in $6$, then $10^k + 1 - e$ ends in $5$. And it has at most $k$ digits, since $e \ge 6$. There is only one ending of $k$ digits with the last digit $5$ that keeps itself. So this is it.
:::

Digit by digit is a slow way. There is a much faster one. It looks like a trick, and later we shall see where it comes from. Take $e$ and calculate
$$3e^2 - 2e^3.$$
With $e = 6$ this is $108 - 432 = -324$. Negative numbers have endings too, if one adds a large power of ten: $1000 - 324 = 676$. So we have reached $76$. Now with $e = 76$: $17328 - 877952 = -860624$, and $1000000 - 860624 = 139376$. Its last four digits are $9376$, and that is right.

:::try doubling
Show that each step doubles the number of correct digits: if $e$ keeps itself with $k$ digits, then $3e^2 - 2e^3$ keeps itself with $2k$ digits, and has the same last $k$ digits as $e$.
+++ A hint
Write $f = 3e^2 - 2e^3$ and $d = e^2 - e$. Everything you need can be written with $d$.
+++ Another hint
Check that $f - e = -(2e - 1)d$ and $f^2 - f = 4d^3 - 3d^2$.
+++ Ours
First $f - e = 3e^2 - 2e^3 - e = -e(2e - 1)(e - 1) = -(2e - 1)d$. Since $d$ is a multiple of $10^k$, so is $f - e$.

Secondly, $f = e^2(3 - 2e)$ and
$$f - 1 = 3e^2 - 2e^3 - 1 = -(e - 1)^2(2e + 1).$$
So $f^2 - f = f(f - 1) = -e^2(e - 1)^2(3 - 2e)(2e + 1) = -d^2(3 + 4e - 4e^2) = -d^2(3 - 4d) = 4d^3 - 3d^2$.

Since $d$ is a multiple of $10^k$, $d^2$ is a multiple of $10^{2k}$, and $f^2 - f$ is one too.
:::

Six steps from $6$ give $64$ digits. Nothing forces us to stop. Let the digits go on to the left without end:
$$a = \dots 7743740081787109376, \qquad b = \dots 2256259918212890625.$$
One can add and multiply such endless numbers, since each digit of the result depends on only finitely many digits. Then $a \cdot a = a$ and $b \cdot b = b$. And $a + b = 1$, because all digits except the last one become $0$.

:::try zero
What is $a \cdot b$? Which rule of ordinary numbers is broken here?
+++ Ours
$ab = a(1 - a) = a - a^2 = 0$. Two numbers that are not zero have the product zero.

With ordinary numbers $x \cdot x = x$ has only the solutions $0$ and $1$, since $x(x - 1) = 0$, and one of the factors must vanish. In the endless numbers this conclusion is not allowed.
:::

:::answer 0
An endless number that is its own square, and two numbers that are not zero with the product zero. What goes on here, in your opinion? Is it about the number ten, and what would happen if we had seven fingers, or twelve?
:::

# Two clocks in one case
@ Why are there four, and why with ten?

For the last two digits one calculates as on a clock with $100$ hours. So let us ask about clocks in general. *On a clock with $n$ hours, which numbers are equal to their own square?* For a small clock one can just try. For $n = 7$ only $0$ and $1$ are, for $n = 12$ there are $0, 1, 4, 9$.

What makes the difference can be seen in $76$. That $76$ and its square have the same last two digits means that
$$76 \cdot 76 - 76 = 76 \cdot 75$$
is a multiple of $100$. Here two *neighbours* are multiplied. Neighbours have no common divisor except $1$. The prime factors of $100$ are $2 \cdot 2 \cdot 5 \cdot 5$. If one of the twos divides $76$, no two divides $75$. So both twos must go to the same neighbour, and both fives too. But the twos and the fives may choose *differently*. Here the twos went to $76$, and the fives to $75$.

:::try count
How many numbers are equal to their own square on a clock with $n$ hours? Find the answer from the prime factors of $n$. What about people with seven fingers, and with twelve?
+++ A hint
For each prime that divides $n$ there is one decision. Can all decisions be made freely?
+++ Ours
Let $n = q_1q_2 \cdots q_r$, where the $q_i$ are powers of different primes. The number $e(e - 1)$ is a multiple of $n$ if and only if each $q_i$ divides $e$ or $e - 1$. So $e$ leaves the remainder $0$ or $1$ on division by each $q_i$. Each choice of $r$ remainders belongs to exactly one $e$ on the clock. So there are $2^r$ numbers that are their own square.

Seven is a prime. With seven fingers the only endings that keep themselves would be $0\dots00$ and $0\dots01$. Twelve has two primes, like ten, and one would again have four. For instance $4$ and $9$ are fine, and in base twelve $4 \cdot 4$ is written $14$, and $9 \cdot 9$ is written $69$.
:::

So a number like $76$ knows something. It is a multiple of $4$ and leaves $1$ on division by $25$. It is $0$ from one point of view and $1$ from the other. With such a number, and its partner $25$, one can do a lot.

:::try mixing
You know that a number leaves $a$ on division by $25$, and $b$ on division by $4$. Write down the number with $76$ and $25$. Which number from $0$ to $99$ leaves $13$ and $3$?
+++ A hint
What does $76a$ leave on division by $25$, and what on division by $4$?
+++ Ours
$x = 76a + 25b$. On division by $25$ the first part leaves $a$ and the second $0$. On division by $4$ the first part leaves $0$ and the second $b$, for $25$ leaves $1$.

For $a = 13$, $b = 3$ this is $988 + 75 = 1063$, so the number is $63$.
:::

One may think of $76$ as a switch. Multiplying by $76$ switches off everything that the clock with $4$ hours sees, and leaves what the clock with $25$ hours sees unchanged. Multiplying by $25$ does the opposite. And since $76 + 25 = 1$ on this clock, one has $x = 76x + 25x$ for every $x$: nothing is lost.

:::try inside
On the clock with $100$ hours look only at the multiples of $4$: $0, 4, 8, \dots, 96$. Which of them plays the part of $1$ among them? By what must one multiply $8$ to get that one?
+++ A hint
$76 \cdot 4 = 304$
+++ Ours
The number $76$ does. Every multiple of $4$ is unchanged by it: $76 \cdot 4m = 304m$, which is $4m$ on the clock. And $76$ is itself a multiple of $4$.

We look for a multiple of $4$, say $x$, such that $8x$ ends in $76$. On division by $25$ we need $8x$ to leave $1$. Since $8 \cdot 22 = 176$ leaves $1$, $x$ must leave $22$. The multiple of $4$ that leaves $22$ is $72$. Indeed $8 \cdot 72 = 576$.

So the $25$ multiples of $4$ are a world of their own, with its own $1$. It is the clock with $25$ hours, in disguise.
:::

That is the general pattern. In a ring, an element $e$ with $e \cdot e = e$ is called **idempotent**. [Benjamin Peirce](https://plato.stanford.edu/entries/boole/) coined the word in $1870$: *idem* is the same and *potent* is the power, for all powers of such an element are the same. If such an element commutes with everything in the ring, then multiplying by it keeps one part of the ring, and multiplying by $1 - e$ keeps the other.

:::law A switch splits a ring
Let $R$ be a ring, and let $e$ be an element with $e \cdot e = e$ and $er = re$ for all $r$ in $R$. Then the multiples of $e$ are a ring in which $e$ is the one, the multiples of $1 - e$ are a ring in which $1 - e$ is the one, and $r \mapsto (re, r(1 - e))$ turns $R$ into all pairs of elements of these two rings, with the operations done side by side.

Conversely, if a ring consists of all pairs of elements of two rings, then $(1, 0)$ is such an $e$.
:::

[The proof](A:ring.split.product) is a few lines long. What matters is what the law says. *To see that a ring comes apart, one need not find the parts. One element is enough, and it lies inside.*

:::read R:dev.ring.splitting.idempotent.one-element | What inside a ring shows that it is a product?
:::

:::try endless
The endless numbers with digits to the left are a ring. We know four idempotents in it: $0, 1, a, b$. Into what does it come apart? What do the two parts look like?
+++ A hint
An endless number gives a place on the clock with $10^k$ hours, for each $k$. What is this clock made of?
+++ Ours
The clock with $10^k$ hours comes apart into one with $2^k$ and one with $5^k$ hours. So an endless number consists of a sequence of places on the clocks with $2, 4, 8, \dots$ hours that fit together, and one on the clocks with $5, 25, 125, \dots$ hours. The first kind is the same as an endless number in base two, the second the same as one in base five. So the ring consists of all pairs of an endless number in base two and one in base five.

The number $a$ ends in $6, 76, 376, \dots$. It is $0$ on all clocks with $2^k$ hours, and $1$ on all clocks with $5^k$ hours. So it is the pair $(0, 1)$, and $b$ is the pair $(1, 0)$.
:::

Endless numbers in base ten are two worlds, written in one line. If mathematicians calculate with such numbers, they therefore choose a prime as the base.

# Clocks that know each other
@ What if the two clocks are not independent?

The Maya counted days in two ways at once. One calendar had $365$ days. The other one had $260$: each day had a number from $1$ to $13$ and one of twenty names, and both moved on by one every day. Since $13$ and $20$ have no common divisor, all $13 \cdot 20 = 260$ pairs of a number and a name occur.

Put the two calendars together, and one should have $260 \cdot 365 = 94\,900$ different days. But $260$ and $365$ are both multiples of $5$. Every fifth day on the one is every fifth day on the other. So the two clocks know something about each other. After $18\,980$ days, or $52$ years, everything comes back, and only one fifth of all pairs has occurred.

:::piece table
:::

*Count on, and watch which places are taken. The row is the remainder on division by the first number, the column by the second. Compare $3$ and $4$ with $4$ and $6$.*

:::try names
On the first day of the $365$ day year, which of the twenty names can it have? How many are there, and how long does it take until the same name and the same number come together again on a New Year's day?
+++ A hint
How far do the names move on in $365$ days, and how far the numbers?
+++ Ours
$365 = 18 \cdot 20 + 5$. So from one New Year to the next the name moves on by $5$ places among $20$. After four years it is back. So only four of the twenty names ever stand at the beginning of a year.

And $365 = 28 \cdot 13 + 1$. The number moves on by one each year, and is back after $13$ years. Name and number together are back after a common multiple of $4$ and $13$, so for the first time after $52$ years.
:::

[These four names](https://en.wikipedia.org/wiki/Maya_calendar#Year_Bearer) were important. In the classical time they were Ik', Manik', Eb' and Kab'an. They were called the bearers of the year, and each year had the character of its bearer. That there are four of them, and not twenty, is a fact about the number $5$.

What one sees in the table is the general law. Write $(m)$ for the multiples of $m$. A pair of remainders $r, s$ belongs to some number exactly if $r - s$ is a sum of a multiple of $m$ and a multiple of $n$. With $4$ and $6$ these sums are the even numbers. And numbers with the same pair differ by a common multiple. So the big clock with $24$ places is not what one gets, but only one with $12$. In every ring it is the same, with ideals instead of multiples.

:::read R:dev.ring.crt.pair.which-remainders-occur | Which pairs of remainders occur?
:::

Now take more than two clocks. Suppose somebody asks for a number $x$ with
$$x \text{ leaves } 2, 8, 8 \text{ on division by } 6, 10, 15.$$
Each two of these wishes can be granted together. For $2$ and $8$ are both even, $2$ and $8$ leave the same on division by $3$, and $8$ and $8$ on division by $5$. But all three at once?

:::try three
Is there such an $x$? Find it, or show that there is none.
+++ A hint
Split $6$, $10$ and $15$ into primes, and write down what is wished for each prime.
+++ Ours
$x = 8$ does it. And by primes: the first wish says that $x$ is even and leaves $2$ on division by $3$. The second says that $x$ is even and leaves $3$ on division by $5$. The third says $2$ for three and $3$ for five. Nobody contradicts anybody.
:::

:::law Two by two is enough
Let finitely many wishes be given, of the form "$x$ leaves the remainder $r_i$ on division by $m_i$", with whole numbers $m_i \ge 1$. If every two of them can be granted together, then all can.
:::

:::try helly
Prove it.
+++ A hint
For a prime $p$, which of the wishes says the most about powers of $p$?
+++ Another hint
Choose, for each prime that occurs, a wish with the highest power of $p$ in $m_i$. Take from it only what it says about this power.
+++ Ours
Only finitely many primes divide one of the $m_i$. For each such prime $p$ let $p^k$ be the highest power that divides one of the $m_i$, and choose an $i = i(p)$ for which it does. Powers of different primes have no common divisor. So there is an $x$ that leaves the same remainder as $r_{i(p)}$ on division by $p^k$, for each of these primes.

This $x$ grants every wish. Take the wish number $j$ and a prime $p$, and let $p^l$ be the power of $p$ in $m_j$. Then $l \le k$. So $x - r_{i(p)}$ is a multiple of $p^l$. The wishes $i(p)$ and $j$ can be granted together by some $y$, and $p^l$ divides both $m_{i(p)}$ and $m_j$. So $r_{i(p)}$ and $r_j$ leave the same as $y$ on division by $p^l$. Hence $x - r_j$ is a multiple of $p^l$, for each prime $p$. So it is a multiple of $m_j$.
:::

It sounds as if this were simply logic: whoever gets on two by two gets on altogether. But it is a special property of whole numbers. In another ring it fails, and the failure can be drawn.

Take the polynomials in $x$ and $y$ as the ring. To look at a polynomial "modulo $y$" means to forget all multiples of $y$. What remains is how the polynomial behaves on the line $y = 0$. So a wish is now: *on this line the polynomial shall look like that.*

:::try lines
Three lines through the point $(0, 0)$: $y = 0$, $x = 0$ and $x = y$. On the first two the polynomial shall be zero everywhere. On the third it shall have the value $t$ at the point $(t, t)$. Show that any two of the wishes can be granted together, and that all three cannot.
+++ A hint
The polynomial $x$ grants two of them.
+++ Another hint
A polynomial that vanishes on the line $y = 0$ is a multiple of $y$.
+++ Ours
The polynomial $0$ grants the first two. The polynomial $y$ is zero on $y = 0$ and has the value $t$ at $(t, t)$. The polynomial $x$ is zero on $x = 0$ and has the value $t$ at $(t, t)$.

A polynomial that vanishes on $y = 0$ has the form $yg$. If it vanishes also on $x = 0$, then $yg(0, y) = 0$ for all $y$. So $g(0, y)$ is zero, and $g = xh$. Then the value at $(t, t)$ is $t^2h(t, t)$. This can never be $t$ for all $t$, since $t^2$ divides the one and not the other.

With wishes about slopes one sees it directly. The slope of a function at $(0, 0)$ in the direction $(1, 1)$ is the sum of the slopes in the directions $(1, 0)$ and $(0, 1)$. So the third line knows something about the first two *taken together*, though it knows nothing but the value at $(0, 0)$ about each of them alone.
:::

Two clocks are independent if nothing is known to both. With three it is no longer enough to ask two at a time, unless one is lucky with the ring. [If every two of the ideals fill the whole ring together](A:ring.crt.pairwise), then all is well.

:::read R:dev.ring.crt.family.many-ideals | What do many coprime ideals give?
:::

:::answer 1
**When does a ring come apart as a product, and how can one tell from inside?** What would you say now? Describe in your own words what the element $76$ does.
:::

# The shadow that closes first
@ Can one use a hidden clock without knowing it?

A clock with $2021$ hours consists of two smaller clocks, for $2021$ is not a prime. Suppose we do not know which ones. All calculations on the big clock are secretly calculations on both small ones. Can this secret be drawn out?

Let somebody walk round the clock by a fixed rule: from $x$ go to $x^2 + 1$. Begin at $2$. The next places are
$$2, \ 5, \ 26, \ 677, \ 1584, \ 996, \ 1727, \ \dots$$
There are only $2021$ places. So some day the walker comes to a place for the second time, and from then on goes in a circle. But on the hidden clock with fewer hours the same walk leaves a *shadow*: the remainders on division by the unknown divisor $p$. The shadow follows the same rule. And since there are fewer places, one expects it to close much earlier.

We cannot see the shadow. But if it is at the same place twice, then the difference of two places of the walker is a multiple of $p$. And common divisors of two numbers can be found quickly, without knowing any divisor beforehand.

Which two places should one compare? Send out two walkers, one of them twice as fast. In each round the slow one makes one step and the fast one two. Once the shadow goes in a circle, the fast shadow catches up with the slow one.

:::piece walk
:::

*Let the two walk until their difference betrays something. Then begin again and show the shadow. The big ring is the slow walker, the small one the fast walker, both seen on the hidden clock.*

:::try hand
For $2021$ write down the places of the two walkers after $1, 2, 3, 4, 5$ rounds, and the common divisor of each difference with $2021$.
+++ A hint
After the seven places above come $1555$, $910$, $1512$, $394$.
+++ Ours
The slow walker is at $5, 26, 677, 1584, 996$, the fast one at $26, 1584, 1727, 910, 394$. The differences are $21, 1558, 1050, -674, -602$. The first four have no common divisor with $2021$ other than $1$. But $602 = 14 \cdot 43$, and $2021 = 43 \cdot 47$.

The shadow on the clock with $43$ hours is $2, 5, 26, 32, 36, 7, 7, 7, \dots$. After five steps it stands still, since $7 \cdot 7 + 1 = 50$ is $7$ again. The slow shadow arrives at $7$ in the fifth round, when the fast one is there already.
:::

:::law The fast walker catches up
Let $p$ divide $n$. The walkers start at the same place and follow the rule $x \mapsto x^2 + 1$ on the clock with $n$ hours. Then there is a round $i$ with $1 \le i \le p$ after which the difference of their places is a multiple of $p$.
:::

:::try catch
Prove it. What can go wrong in practice, although the law is true?
+++ A hint
Let the shadow enter its circle after $s$ steps, and let the circle have $c$ places. How large is $s + c$ at most?
+++ Ours
The shadow on the clock with $p$ hours goes through $s$ places before the circle and $c$ places in the circle, all different. So $s + c \le p$. After $i$ rounds the shadows are at the steps $i$ and $2i$. They are at the same place if $i \ge s$ and the difference $2i - i = i$ is a multiple of $c$. Among the $c$ consecutive numbers from $s$ to $s + c - 1$ there is a multiple of $c$. If $s \ge 1$, it is the $i$ we want, and $i \le s + c - 1 < p$. If $s = 0$, take $i = c \le p$.

What can go wrong: if all hidden clocks close in the same round, the difference is a multiple of $n$, and one learns nothing. Then one takes another rule, such as $x^2 + 2$, or another start.
:::

The law promises at most $p$ rounds. In truth it is usually far less. If the rule were a *random* one, the first repetition on a clock with $p$ hours would be expected after about $1.25\sqrt p$ steps, [as with birthdays in a group of people](A:nt.computation.collision). That $x^2 + 1$ behaves like a random rule is an observation, and nobody has proved it.

John Pollard found this method in $1975$. On [9 July 1980](https://maths-people.anu.edu.au/~brent/F8.html) Richard Brent and he used a variant with a better rule to split the number $2^{256} + 1$, which has $78$ digits. The divisor they found is
$$1\,238\,926\,361\,552\,897.$$
Somebody who tries one number in each second needs $39$ million years to get that far.

And where are the numbers that are equal to their own square? They are behind the scenes the whole time.

:::law One such number splits the clock
Let $n \ge 2$, and let $e$ be a number with $e^2 = e$ on the clock with $n$ hours, but not $0$ or $1$ there. Let $u$ be the greatest common divisor of $e$ and $n$, and $v$ that of $e - 1$ and $n$. Then $n = uv$, and $u$ and $v$ lie strictly between $1$ and $n$. Conversely, if $n = uv$ with $u, v > 1$ without a common divisor, there is such an $e$.
:::

:::try idempotent
Prove it. Then use it: $988 \cdot 988 = 976144$ leaves the remainder $1$ on division by $2021$. What are the divisors of $2021$?
+++ A hint
$e$ and $e - 1$ have no common divisor.
+++ Another hint
If $s^2 = 1$, then $(s - 1)(s + 1) = 0$.
+++ Ours
Since $n$ divides $e(e - 1)$, and $e$ and $e - 1$ have no common divisor, each prime power in $n$ divides $e$ or $e - 1$, and not both. So $n = uv$. If $u = n$, then $e = 0$ on the clock. If $u = 1$, then $v = n$ and $e = 1$. Both are excluded. Conversely choose $e$ with the remainder $0$ on division by $u$ and $1$ on division by $v$.

From $988^2 = 1$ one gets that $987 \cdot 989$ is a multiple of $2021$. And $987 = 21 \cdot 47$, $989 = 23 \cdot 43$. The common divisors with $2021$ are $47$ and $43$.

In fact $988$ comes from an idempotent. If $e^2 = e$, then $(2e - 1)^2 = 4e^2 - 4e + 1 = 1$. With $e = 1505$ one has $2e - 1 = 3009$, and that is $988$ on this clock.
:::

So for a big clock there is a strange situation. That it comes apart can be known, for there are quick tests that tell whether a number is a prime. That there is an element inside that shows how it comes apart is then certain too, unless the number is a power of a prime. But to *name* this element is exactly as hard as to find the two parts. To know from inside and to find out are two different things.

# Everything its own square
@ What if all elements are switches?

In $1847$ George Boole had the idea to calculate with thoughts. Let $x$ stand for choosing all the sheep from a collection of things, and $y$ for choosing everything that is white. Then $xy$ chooses the white sheep, and $yx$ does too. And what is $xx$? Whoever chooses the sheep, and among them the sheep again, has the sheep. [So $xx = x$](https://plato.stanford.edu/entries/boole/). Among ordinary numbers only $0$ and $1$ obey this law. For Boole it was the one that marks off his new calculation.

Written as $x(1 - x) = 0$ the law says: nothing is a sheep and not a sheep at the same time.

Let us take him at his word. What is a ring in which *every* element is equal to its own square? The clock with two hours is one. Call such a ring a **club**. The name will explain itself.

:::try club
Show that in a club $x + x = 0$ for every $x$, and $xy = yx$ for all $x, y$. Nobody has promised that.
+++ A hint
Square $x + x$.
+++ Another hint
Square $x + y$.
+++ Ours
$x + x = (x + x)^2 = 4x^2 = 4x$, so $2x = 0$. In particular $-x = x$.

$x + y = (x + y)^2 = x^2 + xy + yx + y^2 = x + xy + yx + y$. So $xy + yx = 0$, and $xy = -yx = yx$.
:::

So in a club plus cannot be the usual putting together, because then a sheep and a sheep would be two sheep. What is it then? Let the elements be subsets of a set $M$. As in Boole's sheepfold let $x \cdot y$ be what belongs to both. Let $x + y$ be *what belongs to exactly one of the two*. The empty set is the zero, the whole set $M$ is the one. This is a ring, and every element is its own square: a rule for each member of $M$ separately, with $0$ for "out" and $1$ for "in", on the clock with two hours.

:::law A finite club
Every finite ring in which all elements are equal to their own squares is, up to names, the collection of all subsets of a finite set. So it has $2^k$ elements for some $k \ge 0$.
:::

:::try members
Prove it. The ring is given, but there is no set $M$ to be seen. Where can one find its members inside the ring?
+++ A hint
In the collection of subsets the members are the subsets with one element. How does one recognise these without speaking of subsets?
+++ Another hint
Say that $x$ lies in $y$ if $xy = x$. Look for elements $m \ne 0$ in which nothing lies except $0$ and $m$.
+++ Ours
Let $x \le y$ mean $xy = x$. Then $xy \le y$ always. Call $m \ne 0$ a *member* if only $0$ and $m$ lie in $m$. If $m$ is a member and $x$ any element, then $mx$ lies in $m$. So $mx$ is $m$ or $0$. In the first case say that $m$ belongs to $x$. If $m, m'$ are different members, then $mm'$ lies in both, so $mm' = 0$.

Every $x \ne 0$ has a member. For if $x$ is no member itself, something smaller than $x$ and not $0$ lies in it, and so on. Since the ring is finite, this ends.

Let $m_1, \dots, m_r$ be all members that belong to $x$, and $z = x + m_1 + \dots + m_r$. We show that $z = 0$. If not, some member $m$ belongs to $z$, so $mz = m$. If $m$ is one of the $m_i$, then $mz = mx + m = m + m = 0$. If it is not, $mx = 0$, and $mz = 0$. Both are impossible. So $x = m_1 + \dots + m_r$.

So $x$ is known if one knows the set of its members. Every set of members occurs, as the sum of these members. And a member belongs to $xy$ if it belongs to both, since $m(xy) = (mx)(my)$, and to $x + y$ if it belongs to exactly one, since $m(x + y) = mx + my$ and $m + m = 0$.
:::

Now back to the clocks. On most of them only a few numbers are their own squares. And the sum of two of them usually is not: on the clock with $12$ hours, $4 + 9 = 1$ works, but $4 + 1 = 5$ does not. Still, these few numbers are a club, if one adds in the right way.

:::piece cube
:::

*Tap two of the numbers. Below is $0$, on top is $1$, and every edge adds one of the hidden clocks. What do the three formulas do with two corners?*

:::try mend
Let $e$ and $f$ be equal to their own squares, in a ring where the order of multiplication does not matter. Show that $ef$, $e + f - ef$ and $e + f - 2ef$ are equal to their own squares too. Which of them is "and", which is "at least one" and which is "exactly one"?
+++ A hint
For the second one look at $1 - (1 - e)(1 - f)$.
+++ Ours
$(ef)^2 = e^2f^2 = ef$: this is "and".

With $e$ also $1 - e$ is its own square. So $(1 - e)(1 - f)$ is, which means "neither nor". Then also $1 - (1 - e)(1 - f) = e + f - ef$. This is "at least one".

Put $g = e + f - 2ef$. Then $g = e(1 - f) + f(1 - e)$. Both parts are their own squares, and their product is $0$, since $e(1 - e) = 0$. So $g^2 = g$. This is "exactly one of them".
:::

So the sum of the club is $e + f - 2ef$. In the clock with two hours $2 = 0$, and one does not see the correction. Every ring with $xy = yx$ has such a club inside. *It is the list of all ways to cut the ring in two.* For a finite one the members of the club are the pieces that cannot be cut any more.

:::try clubs
How many numbers are their own squares on the clock with $360$ hours? Which ones are the members of this club? Find them without trying.
+++ A hint
$360 = 8 \cdot 9 \cdot 5$
+++ Ours
There are three hidden clocks, with $8$, $9$ and $5$ hours. So there are $2^3 = 8$ such numbers. The members are those that are $1$ on one of the three, and $0$ on the others.

A multiple of $45$ that leaves $1$ on division by $8$: $45$ leaves $5$, and $5 \cdot 5 = 25$ leaves $1$. So it is $5 \cdot 45 = 225$. A multiple of $40$ that leaves $1$ on division by $9$: $40$ leaves $4$, and $4 \cdot 7 = 28$ leaves $1$. So it is $280$. A multiple of $72$ that leaves $1$ on division by $5$: $72$ leaves $2$, so $3 \cdot 72 = 216$.

Together $225 + 280 + 216 = 721 = 2 \cdot 360 + 1$, as it should be.
:::

:::read R:dev.ring.splitting.finite.local-pieces | What does a finite commutative ring fall into?
:::

Is an infinite club also the collection of all subsets of a set? No, and one can see it by counting.

:::try cofinite
Take all sets of whole numbers $0, 1, 2, \dots$ that are finite, and all whose complement is finite. Show that they form a club, with "both" and "exactly one" as before. Why is this club not all subsets of any set?
+++ A hint
How many elements does it have? How many subsets can a set have?
+++ Ours
Say that a set is *tame* if it is finite or its complement is. Whether a large number $n$ belongs to it is then always the same, from some number on. This property passes on to "both" and to "exactly one" of two sets. The empty set and the set of all numbers are tame. So they form a ring, and each element is its own square.

The finite sets of whole numbers can be put in a list: $\{\}$, $\{0\}$, $\{1\}$, $\{0, 1\}$, $\{2\}$ and so on, as in writing numbers in base two. So can their complements. So the tame sets can be listed. But the collection of all subsets of a set $M$ is finite if $M$ is finite, and if $M$ is infinite, it cannot be listed, by Cantor's argument with the diagonal.
:::

# Nothing in between
@ What does it mean for functions?

Boole's law has only the solutions "yes" and "no" for numbers. For functions there is more room. Let $f$ be a function with $f(x)^2 = f(x)$ for all $x$. Then at each place the value is $0$ or $1$. It can jump back and forth as it likes.

Now ask for *continuous* functions. Continuous functions on a space $X$ form a ring: one adds and multiplies the values.

:::try jump
Let $X$ be the line, or a piece of it without gaps. Which continuous functions are their own squares? And what if $X$ consists of two pieces with a gap between them, say all numbers from $0$ to $1$ and all from $2$ to $3$?
+++ A hint
A continuous function on a piece without gaps does not leave out any value between two of its values.
+++ Ours
On one piece a function with the values $0$ and $1$ only, and with both, would also have to take the value $\frac12$. So only the constants $0$ and $1$ are left.

With two pieces there are four: $0$, $1$, and the two functions that are $1$ on one piece and $0$ on the other. The gap makes the jump harmless.
:::

:::law A ring that shows a gap
Let $X$ be a space that is not empty. The ring of continuous functions on $X$ with real values comes apart into two rings, both different from zero, if and only if $X$ comes apart into two parts, both not empty, such that a function is continuous on $X$ whenever it is continuous on each of the two parts.
:::

:::try gap
Explain why.
+++ A hint
Given the switch $e$, what are the two parts of the space?
+++ Ours
If the ring comes apart, there is a continuous $e$ with $e^2 = e$, other than $0$ and $1$. Let $A$ be where $e$ is $1$ and $B$ where it is $0$. Neither is empty. If $f$ is continuous on $A$ and on $B$, then it is continuous on $X$: near a point of $A$ the function $e$ is close to $1$, so there is a whole neighbourhood in which $e = 1$. In this neighbourhood only points of $A$ lie. So near this point nothing but the behaviour on $A$ matters. For $B$ it is the same.

Conversely take the function that is $1$ on $A$ and $0$ on $B$. It is continuous on each part, since it is constant there. So it is continuous on $X$. It is its own square, and not $0$ or $1$.
:::

With this the word "comes apart" gets a picture. *A ring comes apart exactly when the space comes apart on which it consists of functions.* On the clock with $12$ hours there is a space too. It has two points, and they belong to the primes $2$ and $3$. Numbers are functions on it, in a strange sense, and the switch $4$ is the function that is $0$ at the one and $1$ at the other.

Between yes and no there is nothing, then. But what if somebody brings a number that is *nearly* its own square, such as $0.97$ or $0.04$? One would like to say that they meant $1$ and $0$. Is there a formula that repairs such things, and that uses only plus and times?

:::try cubic
Look for a polynomial $r$ of degree $3$ that sends $0$ to $0$ and $1$ to $1$, and that makes small errors much smaller near both places. What does the last wish say about the curve? Find $r$.
+++ A hint
Near $0$ the error $x$ becomes about $r'(0)x$.
+++ Ours
The curve should be flat at both places: $r'(0) = r'(1) = 0$. With $r(x) = ax^3 + bx^2 + cx + d$ we get $d = 0$ from $r(0) = 0$ and $c = 0$ from $r'(0) = 0$. Then $a + b = 1$ and $3a + 2b = 0$. So $a = -2$ and $b = 3$:
$$r(x) = 3x^2 - 2x^3.$$
:::

That is the formula from the beginning. Now we know where it comes from. It is the simplest repair: flat at the two places where nothing should change.

:::piece repair
:::

*Choose $x$ and follow the walk: up or down to the curve, across to the line, and again. From where does it go to $0$, from where to $1$? Try also numbers below $0$ and above $1$.*

:::law The repair
Let $e$ be any element of any ring, $d = e^2 - e$ its error and $r = 3e^2 - 2e^3$. Then
$$r - e = -(2e - 1)d, \qquad r^2 - r = 4d^3 - 3d^2.$$
:::

We have done this calculation with the endings already. It used only the laws of a ring, and only one element, so it holds everywhere. But "small" means something else each time. For a number, an error of $0.01$ is small, and the next one is about $0.0003$. For an ending an error is small if it is a multiple of $100$, and the next one is a multiple of $10\,000$. Both times the error is squared.

:::try nil
Let $N$ be an element with $N \cdot N \cdot N \cdot N = 0$, and suppose $e^2 - e = N$. (So $e$ and $N$ commute.) How many repairs are needed until the element is exactly its own square?
+++ Ours
After one repair the error is $4N^3 - 3N^2 = N^2(4N - 3)$. After two it contains the factor $N^4 = 0$. So two repairs are enough.

That is useful. Suppose that in a ring with $xy = yx$ one forgets all differences that become $0$ after some multiplications with themselves. Then no way of coming apart is lost, and no new one appears.
:::

The formula is used in earnest. In the calculation of a molecule, a symmetric matrix $P$ says which states the electrons occupy. Each state is occupied or not, so the matrix must satisfy $P^2 = P$. Rounding and short cuts spoil this. So one replaces $P$ by $3P^2 - 2P^3$, a few times. [This is called purification](https://arxiv.org/abs/cond-mat/0209502), and it bears the name of Roy McWeeny, who wrote about it in $1960$. It needs nothing but the multiplication of matrices, and computers are good at that.

:::try purify
A symmetric matrix stretches the plane by factors $\lambda$ and $\mu$ in two directions that are perpendicular to each other. What does the repair do to it? For which factors does it lead to a matrix with $P^2 = P$, and to which one?
+++ A hint
What does $P^2$ do in these two directions?
+++ Ours
In the two directions $P^2$ stretches by $\lambda^2$ and $\mu^2$. So $3P^2 - 2P^3$ stretches by $3\lambda^2 - 2\lambda^3$ and $3\mu^2 - 2\mu^3$, in the same two directions. The repair works on each factor separately, like on a number.

If $\lambda$ lies strictly between $0$ and $\frac12$, it goes to $0$, for there $0 < 3\lambda^2 - 2\lambda^3 < \lambda$, and a limit must be a place that the formula leaves unchanged, so $0$. If it lies strictly between $\frac12$ and $1$, it goes to $1$. So if no factor is $\frac12$ and all lie between $0$ and $1$, one ends with a matrix whose factors are only $0$ and $1$. In the directions with the factor $1$ it changes nothing, and the others it wipes out. It throws a perpendicular shadow.
:::

:::answer 2
Endings of numbers, subsets, functions, matrices: the same equation everywhere. **When does a ring come apart as a product, and how can one tell from inside?** What has been the same each time, and what has been different?
:::

# Half a turn
@ What if the switch can be turned?

Until now every switch commuted with everything. Then there is no way from one switch to another. On a connected space, a continuous function with the values $0$ and $1$ cannot slip from $0$ to $1$. For matrices this is different, and the difference has a shape.

A matrix with $e \cdot e = e$ that throws the plane perpendicularly onto a line is a switch for the vectors of the plane: it keeps the part along the line, and $1 - e$ keeps the part across. But a line can be turned. For each angle $t$ there is such a matrix, and in it one sees
$$e(t) = \frac12\begin{pmatrix} 1 + \cos t & \sin t \\ \sin t & 1 - \cos t \end{pmatrix}.$$

:::try half
Show that $e(t) \cdot e(t) = e(t)$. Onto which line does it throw? How far has the line turned when $t$ has gone once round?
+++ A hint
Write $e(t) = \frac12(1 + s)$ with $s = \begin{pmatrix} \cos t & \sin t \\ \sin t & -\cos t \end{pmatrix}$. What is $s^2$?
+++ Another hint
$1 + \cos t = 2\cos^2\frac t2$ and $\sin t = 2\sin\frac t2\cos\frac t2$.
+++ Ours
$s^2 = 1$, since $\cos^2 t + \sin^2 t = 1$ and the other entries cancel. So $e^2 = \frac14(1 + 2s + s^2) = \frac14(2 + 2s) = e$.

With $u = (\cos\frac t2, \sin\frac t2)$ the formulas for the half angle give
$$e(t) = \begin{pmatrix} \cos^2\frac t2 & \cos\frac t2\sin\frac t2 \\ \cos\frac t2\sin\frac t2 & \sin^2\frac t2 \end{pmatrix}.$$
So a vector $v$ is sent to $u$ times the scalar product of $u$ and $v$. This is the perpendicular shadow on the line in the direction $u$, at the angle $\frac t2$.

When $t$ has gone round by $360^\circ$, the line has turned by $180^\circ$. It is the same line again, and $e(t)$ is the same matrix. But the vector $u$ has become $-u$.
:::

So let $t$ run round a circle, and put over each point the line on which $e(t)$ throws. All these lines together form a band.

:::piece band
:::

*Carry the arrow once round the circle. Where does it arrive after half a turn, a whole turn, no turn?* With half a turn this is the band of Möbius.

Now read this as a story about a ring. Let $C$ be the ring of all continuous functions on the circle with real values. Pairs $(f, g)$ of such functions are vectors that depend on the point of the circle. And $e$ is a two by two matrix whose entries lie in $C$. It is its own square. So it splits the pairs: each pair $v$ is $ev + (1 - e)v$. Let $M$ be the collection of all $v$ with $ev = v$. These are the continuous ways of choosing a vector in each line of the band.

:::law Once round, and through zero
Every $v$ in $M$ is the zero vector at some point of the circle. So $M$ is not a copy of $C$: there is no one-to-one and onto map $C \to M$ that respects adding and multiplying by functions. But pairs of elements of $M$ are, in this sense, a copy of pairs of elements of $C$.
:::

:::try band
Prove the first half. Write $v$ at the point $t$ as $g(t)u(t)$, where $u(t) = (\cos\frac t2, \sin\frac t2)$.
+++ A hint
What do you know about $g(0)$ and $g(360^\circ)$?
+++ Another hint
If there were a copy of $C$, what would the element of $M$ be that belongs to the function $1$?
+++ Ours
For $t$ from $0^\circ$ to $360^\circ$ let $g(t)$ be the scalar product of $v$ and $u(t)$. It is continuous, and $v = g(t)u(t)$. At both ends $v$ is the same, as they are the same point of the circle. But $u(360^\circ) = -u(0^\circ)$. So $g(360^\circ) = -g(0^\circ)$. If $g(0^\circ)$ is not zero already, $g$ changes its sign. So it is zero somewhere, and there $v = 0$.

If $M$ were a copy of $C$, let $v$ belong to the function $1$. Then every element of $M$ is $fv$ with a function $f$, and there is a point where $v$ is zero. At this point all elements of $M$ would be zero. But $e$ applied to the constant vectors gives elements of $M$, and at no point are all of these zero.
:::

:::try double
Prove the second half: two such bands, fastened to each other at right angles, can be untwisted.
+++ A hint
Let $J$ turn every vector by $90^\circ$. Where does it send the vectors of a line?
+++ Ours
$J(f, g) = (-g, f)$ sends the line at the angle $\frac t2$ to the line perpendicular to it, and these are the vectors $w$ with $(1 - e)w = w$. So to a pair $(v, w)$ of elements of $M$ belongs $v + Jw$, a pair of functions in $C$. Every pair of functions $z$ comes from exactly one $(v, w)$, namely $v = ez$ and $w = -J(1 - e)z$, for $J(J(x)) = -x$. And all this respects adding and multiplying by functions.

So twice the twisted one is the same as twice the straight one. One cannot always divide by two.
:::

What has become of the coming apart? The two by two matrices with entries in $C$ form a ring, and $e$ lies in it. But $e$ does not commute with all of them. So the ring itself has not come apart. What comes apart is the thing on which it acts.

:::try centre
Show that the ring of two by two matrices with entries in $C$ does not come apart as a product.
+++ A hint
Which matrices commute with $\begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and with $\begin{pmatrix} 0 & 0 \\ 1 & 0 \end{pmatrix}$?
+++ Ours
A switch would have to commute with everything. Let $m = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$. Commuting with the first matrix gives $c = 0$ and $a = d$, commuting with the second gives $b = 0$. So $m$ is $a$ times the unit matrix, with a function $a$ in $C$. If $m^2 = m$, then $a^2 = a$. Going once round the circle from a fixed point is walking along a piece of the line without gaps. So $a$ is constant, $0$ or $1$, and $m$ is $0$ or $1$.
:::

So there are two kinds of switches. Those that commute with everything stand still, and each of them is a real cut. The others can be moved. On the way from $e(0^\circ)$ to $e(180^\circ)$ the shadow on the first axis turns into the shadow on the second. Being able to move is not a defect. It is what holds the twist.

# Your turn
@ Four problems and two open questions

:::try cubes
**Its own cube.** Which endings of numbers are kept by *cubing*, like $24$ with $24^3 = 13824$? Find all with two digits. How many are there with $k$ digits, for $k \ge 3$?
+++ A hint
$x^3 - x = (x - 1)x(x + 1)$. What does it mean on the clock with $5^k$ hours? What on the one with $2^k$ hours?
+++ Another hint
On the clock with $8$ hours the squares of $1, 3, 5, 7$ are all $1$.
+++ Ours
*Modulo $5^k$*: of three neighbouring numbers at most one is a multiple of $5$. So one of them must be a multiple of $5^k$. That makes three solutions: $0, 1, -1$.

*Modulo $2^k$*: if $x$ is even, $x - 1$ and $x + 1$ are odd, so $x = 0$. If $x$ is odd, $x$ plays no part, and $(x - 1)(x + 1)$ must be a multiple of $2^k$. Of the two even neighbours one is not a multiple of $4$. So the other one is a multiple of $2^{k - 1}$. Conversely this is enough, since the first gives one more two. For $k \ge 3$ these are the four numbers $1$, $-1$, $2^{k - 1} + 1$ and $2^{k - 1} - 1$. For $k = 2$ they are only $1$ and $3$, and for $k = 1$ there is only $1$.

So for $k \ge 3$ there are $3 \cdot 5 = 15$ endings. For $k = 2$ there are $3 \cdot 3 = 9$: $00, 01, 24, 25, 49, 51, 75, 76, 99$.
:::

:::try periodic
**No pattern.** The endless number $a = \dots 787109376$ with $a \cdot a = a$ has infinitely many digits. Show that they are not periodic: there is no block of digits that, from some place on, is repeated to the left for ever.
+++ A hint
What is $\dots 999$? And $\dots 333$?
+++ Another hint
If the digits are periodic with a block of $p$ digits, multiply by $10^p - 1$.
+++ Ours
Suppose that from some place on the block $B$ of $p$ digits is repeated. Then $a = A + 10^mB(1 + 10^p + 10^{2p} + \dots)$ with whole numbers $A$ and $B$. The bracket, multiplied by $1 - 10^p$, gives $1$. So with $q = 10^p - 1$ the product $qa = N$ is an ordinary whole number.

Now $a^2 = a$ gives $q^2a^2 = q \cdot qa$, so $N^2 = qN$. These are ordinary whole numbers, so $N = 0$ or $N = q$. So $qa = 0$ or $q(a - 1) = 0$. But $q$ ends in $9$. So on every clock with $10^k$ hours one may cancel $q$. Hence $a = 0$ or $a = 1$. But $a$ ends in $6$.
:::

:::try golden
**The golden swap.** The repair $r(x) = 3x^2 - 2x^3$ leaves $0$, $\frac12$ and $1$ unchanged. Find two numbers that it exchanges for ever. Then show that from every number between them that does not run into $\frac12$, the repairs lead to $0$ or to $1$.
+++ A hint
Measure from the middle: put $x = \frac{1 + u}2$.
+++ Another hint
The repair becomes $u \mapsto \frac{3u - u^3}2$. When is the result $-u$?
+++ Ours
With $x = \frac{1 + u}2$ we have $3x^2 - 2x^3 = \frac{3(1 + u)^2 - (1 + u)^3}4 = \frac{(1 + u)^2(2 - u)}4 = \frac{2 + 3u - u^3}4$. So the new $u$ is $\frac{3u - u^3}2$.

It is $-u$ for $u = 0$ and for $3 - u^2 = -2$, so $u = \pm\sqrt5$. These are $x = \frac{1 + \sqrt5}2 = 1.618\dots$ and $x = \frac{1 - \sqrt5}2 = -0.618\dots$: the golden ratio, and $1$ minus the golden ratio.

Now let $u^2 < 5$. The new $u$ is $u \cdot \frac{3 - u^2}2$, and the factor lies strictly between $-1$ and $\frac32$. So $u^2$ grows at most while $u^2 < 1$. If $0 < u < 1$, then the new $u$ is larger than $u$ and at most $1$, because $1 - \frac{3u - u^3}2 = \frac{(1 - u)^2(2 + u)}2$. So the numbers increase to a limit that the formula leaves unchanged, and this is $1$. For $-1 < u < 0$ the limit is $-1$.

If $u^2 > 1$, the size $|u|$ gets smaller in each step, as long as it is larger than $1$. It cannot stay above $1$ for ever unless it tends to $1$. For otherwise it would tend to a size $w$ with $1 < w < \sqrt5$ and $w = w \cdot \left|\frac{3 - w^2}2\right|$, and there is no such $w$. If it tends to $1$, the sign no longer changes from some time on, as the factor is then close to $1$. So $u$ tends to $1$ or to $-1$. Otherwise it gets to the size $1$ or below, and we are in the first case, or exactly at $0$. And $u = 0$ means $x = \frac12$.
:::

:::try committees
**Committees.** In a village there are some committees, at least one. For any two committees, those who belong to both form a committee, and those who belong to exactly one of them too. (A committee without members counts.) Show that the number of committees is a power of two. Must everybody in the village belong to one?
+++ A hint
It is almost a club. What is missing is the one.
+++ Ours
With "both" and "exactly one" we can multiply and add. What could be missing is the one, a committee that contains all the others. But "at least one of them" is also allowed, since it is "exactly one", taken together with "both": for the sets $x$ and $y$ it is $(x + y) + xy$. So the union of all committees is a committee. (There are only finitely many people, so finitely many committees.) Call it $E$. In the collection of the committees $E$ is the one. So we have a finite ring in which every element is its own square, and it has $2^k$ elements.

Not everybody must belong to one. Whoever is not in $E$ is in no committee. The single committee without members is an example with $2^0 = 1$.
:::

## Still open

**How hard is it to find the switch?** On a clock whose number of hours has two different prime divisors there are numbers equal to their own square, besides $0$ and $1$. Is there a method that finds one in a time that grows only moderately with the number of digits? It would be the same as a quick method to split numbers. Nobody knows one for ordinary computers, and nobody can prove that there is none.

**Switches from turns.** Take a group in which no element except the one has a power equal to one. Make a ring of it: finite sums of group elements with numbers in front. Can such a ring contain an element equal to its own square, besides $0$ and $1$? Irving Kaplansky thought that it cannot. But for every prime $p$ [there is a group for which it can](https://arxiv.org/abs/2611.04599), if the numbers in front are those of the clock with $p$ hours. This was shown in $2026$. With complex numbers in front it has been proved for many groups that there is none. For all groups of this kind it is not known, as far as we have found.

:::answer 3
**When does a ring come apart as a product, and how can one tell from inside?** Answer for the last time. Use an ending, a space and a band.
:::

:::ours
**Our answer.** A ring comes apart as a product of two rings exactly when there is an element in it that is equal to its own square, commutes with everything, and is neither $0$ nor $1$. It is a switch. Multiplying by it keeps one part and wipes out the other, and $1 - e$ does the opposite.

On a clock these elements are made by the primes. Each power of a prime that belongs to the number of hours is a small clock of its own, and the switch decides for each of them between $0$ and $1$. That is why there are four endings that keep themselves in base ten, and only two in base seven. If two clocks are not independent, one still gets a clock, but a smaller one, and the pairs that do not fit together are missing.

Where the elements commute, all the switches together are an algebra of yes and no. For a ring of continuous functions they are the ways in which the space falls into parts. Whoever is close to a switch can be led to one by $3e^2 - 2e^3$, whether "close" means a small number or many zeros at the end.

That such an element exists does not mean that one can name it. And if the element does not commute with everything, the ring stays in one piece. Then it splits only what the ring acts on, and it may turn on the way, until something is there that cannot be untwisted alone, but in pairs.
:::

:::found
- Endings that survive every multiplication, and a formula that doubles their length
- Endless numbers, not zero, whose product is zero
- Why only four day names began a year
- Wishes that agree two by two and cannot all be granted
- A hidden clock that betrays itself by walking in a circle
- The algebra of yes and no inside every commutative ring
- A band that is twisted alone and untwisted in pairs
:::
