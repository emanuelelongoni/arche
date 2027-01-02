title: Nets on square paper
question: What becomes of the prime numbers among the Gaussian integers?
design: gaussian
needs: prime factors, complex numbers as points of the plane and their product, remainders; the reading dev.nt.whole.gaussian-table.when-i-is-admitted helps
colour: #a33b00
form: chapters

# Patterns that may turn
@ Which patterns look the same everywhere?

Take a large sheet of square paper, and think of the corners of the little squares as dots. Somebody colours some of the dots. You are allowed to choose any coloured dot, stand on it and look round. Then you walk to another coloured dot and look round again. And there you may also turn by a quarter of a full turn. *Suppose that you see exactly the same each time. What can the pattern look like?*

The chessboard is an example: colour every other dot, as the fields are coloured there. All dots together are an example too, and also a single coloured dot, if one allows so lonely a pattern. We want to know *all* of them.

One thing is clear. If such a pattern contains more than one dot, then it contains a lot. From one coloured dot you see another one, say two steps to the right and one up. So you must see one there from that one as well, and so on. And since you may turn, there is also one at one step to the left and two up.

:::piece net
:::

*The dot in the middle is coloured. Tap a second one. You see what has to be coloured then.*

Whatever one taps, a net of equal squares appears. But that was only what *must* be there. Somebody could colour more dots. Do other patterns come about if one begins with two dots, or with seven?

It is convenient to calculate. Let the dot $a$ steps to the right and $b$ steps up be the number $a + bi$ with $i^2 = -1$. These numbers are called **Gaussian integers**. Walking is adding. A quarter turn round the middle is multiplying by $i$. So a pattern with the middle coloured is allowed if with any two dots it contains their sum and difference, and with every dot $w$ it also contains $iw$.

:::try multiples
Let $z$ be a coloured dot of such a pattern. Show that all multiples $(a + bi)z$ are coloured, and that they form the net of squares that has the line from $0$ to $z$ as a side.
+++ Ours
With $z$ also $z + z$, $z + z + z$ and so on are coloured, and $-z$, so all $az$ with whole $a$. With $z$ also $iz$ is coloured, and all $b \cdot iz$. The sum is $az + biz = (a + bi)z$.

The dot $iz$ is $z$ after a quarter turn. So $z$ and $iz$ are two sides of a square, and the dots $az + b \cdot iz$ are the corners one reaches by going $a$ sides in the one direction and $b$ in the other.
:::

:::law Only nets
Let a pattern on square paper contain the middle and at least one more dot, and look the same from each of its dots, also after a quarter turn. Let $z$ be one of its dots that lie nearest to the middle. Then the pattern consists of the corners of the net of squares with the side from $0$ to $z$, and of nothing else.
:::

:::try nearest
Prove it. Suppose that there is another coloured dot which is not a corner of the net.
+++ A hint
It lies in one of the squares of the net, or on its border. How far is it from the nearest corner at most?
+++ Ours
Let $l$ be the side of the squares, so $l$ is the distance of $z$ from the middle. The dot $w$ lies in a square with the side $l$. The point of a square that is farthest from all corners is its centre, at the distance $\frac l{\sqrt2}$. So there is a corner $c$ of the net at a distance less than $l$ from $w$, and $w \ne c$.

Both $w$ and $c$ are coloured. So $w - c$ is coloured. It is not the middle, and is nearer to it than $z$. But $z$ was nearest. So there is no such $w$.
:::

This is all there is: a single dot, or a net of squares. So each pattern has a **size**. If its squares have the area $n$, we say *one dot in $n$*. For there are as many squares as corners in the net, each with the area $n$, and as many little squares as dots on the paper, each with the area $1$. The area is $a^2 + b^2$ if $z = a + bi$.

:::try meet
Colour $3 + i$ and $2 + 2i$, and the middle. Which pattern arises? Which area have its squares?
+++ A hint
The difference of the two is coloured. Go on with small dots.
+++ Ours
$(3 + i) - (2 + 2i) = 1 - i$ is coloured. The dots $3 + i$ and $2 + 2i$ are multiples of it: $2 + 2i = 2i(1 - i)$ and $3 + i = (1 + 2i)(1 - i)$. So everything one gets is in the net of $1 - i$. It has the area $2$. It is the chessboard.

So one finds the common net of two dots by always going over to a smaller difference. It is the old method for the greatest common divisor, drawn on paper.
:::

:::try knight
A knight in chess jumps two steps in one direction and one to the side. Which dots can it reach? Another knight has hurt itself: at every jump it can go to the side only *to the left*, as seen in the direction of the jump. Which dots are left to it?
+++ A hint
The jumps of the second one are $2 + i$ and what comes from it by quarter turns.
+++ Ours
The second knight has the four jumps $2 + i$, $i(2 + i) = -1 + 2i$, $-2 - i$ and $1 - 2i$. It reaches exactly the net of $2 + i$, one dot in five.

The healthy knight has also $2 - i$ and its turns. Then $(2 + i) - (2 - i) = 2i$ can be reached, so also $2$, so also $(2 + i) - 2 = i$, and everything. A single jump to the other side opens the whole board.
:::

# Nets inside nets
@ What is a prime number, seen on the paper?

Put a net on the paper, and on it a coarser one whose dots are all dots of the first. The multiples of $zw$ lie in the net of $z$. Conversely, if the dot $u$ lies in the net of $z$, then $u = wz$ for some $w$. So *one net lies inside another if and only if the one number divides the other.*

What is a prime, then? A net with nothing between it and the paper. Take the net of $3$. Its squares stand straight, and one dot in nine is coloured. Is there a net between it and all dots?

:::try between
Show that there is no net between the net of $3$ and the whole paper, but that there is one for $2$ and for $5$.
+++ A hint
If one dot in $n$ belongs to the net of $z$, and the net of $zw$ lies inside it, which dots does the net of $zw$ have?
+++ Ours
The net of $zw$ contains one dot in $mn$, if $n$ and $m$ are the areas for $z$ and $w$. For lengths are multiplied when complex numbers are. If a net lies properly between the net of $3$ and the paper, its area $n$ divides $9$, and is not $1$ or $9$. So it would be $3 = a^2 + b^2$. But the sums of two squares begin with $0, 1, 2, 4, 5$.

For $2$ there is the chessboard, the net of $1 + i$, for $(1 + i)(1 - i) = 2$. For $5$ there are even two nets, that of $2 + i$ and that of $2 - i$. Their product is $5$.
:::

So some prime numbers remain prime on the paper and some do not. What decides is whether a net of the area $p$ exists.

:::piece all
:::

*Go through the numbers $n$. When is there no net with one dot in $n$, when one, when two?*

:::law What becomes of a prime
Let $p$ be a prime number. For $p = 2$ there is exactly one net with one dot in $p$. If $p$ leaves $1$ on division by $4$, there are exactly two, and they are mirror images of each other. If $p$ leaves $3$, there is none, and nothing lies between the net of $p$ and the paper.
:::

For this law one needs to know [which primes are sums of two squares](A:ring.gauss.fermat), and [that Gaussian integers have only one factorisation](A:ring.quadratic.gaussian-unique), apart from quarter turns. The reason for the first can be seen in the arithmetic on a clock:

:::read R:dev.nt.whole.gaussian-table.when-i-is-admitted | What becomes of a prime number when i is admitted?
:::

:::try mirror
Take these two facts for granted. Show why there are two nets in the second case, and not one or four.
+++ A hint
$p = (a + bi)(a - bi)$. When is the net of $a + bi$ its own mirror image?
+++ Ours
Let $p = a^2 + b^2 = (a + bi)(a - bi)$. A net of the area $p$ belongs to a number $z$ with $z\bar z = p$, and no such $z$ can be split further, since its area is a prime. As there is only one factorisation, $z$ is $a + bi$ or $a - bi$, up to quarter turns. So there are at most two nets.

They are equal if $a - bi$ comes from $a + bi$ by quarter turns. So $b = 0$ or $a = 0$ or $a = \pm b$. Then $p$ would be a square or twice a square. For an odd prime this is impossible.
:::

Now for all numbers, and not only for primes. In the piece one sees no net for $3$, $6$, $7$, $11$, and for $21$ none either. There are three for $25$ and four for $65$. Is there a rule?

:::try powers
How many nets are there with one dot in $p^k$, for a prime $p$ of each of the three kinds?
+++ A hint
Put together the factors of $p^k$.
+++ Ours
*For $2$:* the only prime number on the paper with an area that is a power of $2$ is $1 + i$, up to turns. So there is only the net of $(1 + i)^k$: one.

*For $p$ that leaves $3$:* there is only $p$ itself, and its net has the area $p^2$. So there is one net if $k$ is even, and none if $k$ is odd.

*For $p$ that leaves $1$:* there are two, $z$ and $\bar z$. One takes $j$ times $z$ and $k - j$ times $\bar z$, with $j = 0, 1, \dots, k$. So there are $k + 1$ nets.
:::

And for different primes one may choose independently. So the number of nets is a product. There is a wonderfully simple way to write it down.

:::law Every divisor has a vote
Let $n \ge 1$. The number of nets with one dot in $n$ is the number of divisors of $n$ that leave $1$ on division by $4$, minus the number of divisors that leave $3$.
:::

For $n = 21$ the divisors $1$ and $21$ vote for, and $3$ and $7$ against: no net. For $n = 65$ all four divisors $1, 5, 13, 65$ vote for.

:::try votes
Prove it, with the last task.
+++ A hint
Let $v(d)$ be $1$, $-1$ or $0$, if $d$ leaves $1$, leaves $3$ or is even. What is $v(de)$?
+++ Another hint
Every divisor of $n = p^k q^l \cdots$ is a product of a divisor of $p^k$, one of $q^l$ and so on.
+++ Ours
One checks that $v(de) = v(d)v(e)$. So the sum of $v(d)$ over all divisors of $n = p^kq^l\cdots$ is the product of the sums over the divisors of $p^k$, of $q^l$ and so on. The number of nets is also a product of this kind. So it is enough to look at $n = p^k$, with the divisors $1, p, \dots, p^k$.

For $p = 2$ the sum is $1 + 0 + \dots + 0 = 1$. If $p$ leaves $3$, it is $1 - 1 + 1 - \dots$ with $k + 1$ terms, so $1$ for even $k$ and $0$ for odd $k$. If $p$ leaves $1$, it is $k + 1$. These are the numbers of the last task.
:::

Each net has four dots at the distance $\sqrt n$ nearest to its middle. So four times this number counts [the ways to write $n$ as a sum of two squares](A:nt.q-series.two-squares). Carl Gustav Jacobi found the formula, by quite another way.

:::answer 0
**What becomes of the prime numbers among the Gaussian integers?** Say it with nets. And guess: if one takes a large random $n$, how many nets with one dot in $n$ will there be on average?
:::

# The average
@ How many nets are there for a number, on average?

For most numbers there is no net at all. For some there are many. To find the average one could go through the numbers and add up votes. But one can also simply look at the paper.

:::piece circle
:::

*Each dot in the circle carries a little square with the area $1$. The golden ones are a quarter of all, apart from the middle. Make the circle larger and watch the average.*

:::try quarter
Every net has exactly one nearest dot among the golden ones, that is, with $a > 0$ and $b \ge 0$. Why? What does the average of the number of nets tend to, if one takes all $n$ up to $N$ and lets $N$ grow?
+++ A hint
How large is the area that all the little squares cover together? How much can it differ from the circle?
+++ Another hint
No point of a little square is farther than $\frac1{\sqrt2}$ from its dot.
+++ Ours
The four nearest dots of a net come from each other by quarter turns. Each of the four quarters of the plane, with one of its two borders, contains exactly one of them.

So let $G$ be the number of nets whose area is at most $N$. Then there are $4G + 1$ dots in the circle with the radius $r = \sqrt N$. Their little squares cover the area $4G + 1$. They lie in the circle with the radius $r + \frac1{\sqrt2}$, and they cover the circle with the radius $r - \frac1{\sqrt2}$ completely, if $r \ge 1$. So
$$\pi\Bigl(r - \tfrac1{\sqrt2}\Bigr)^2 \le 4G + 1 \le \pi\Bigl(r + \tfrac1{\sqrt2}\Bigr)^2.$$
Divide by $4N = 4r^2$ and let $r$ grow. Then $\frac GN$ tends to $\frac\pi4 = 0.7853\dots$
:::

So there is the number $\pi$. It is not surprising, since we have drawn a circle. But now count the same nets in the other way. Every divisor has a vote. How often does a number $d$ vote, if one goes through all $n$ up to $N$? It votes for each multiple of $d$, so about $\frac Nd$ times. The number $1$ always votes for. The number $3$ votes against in every third case, $5$ votes for in every fifth. On average that makes
$$1 - \frac13 + \frac15 - \frac17 + \frac19 - \dots$$

:::law Circle and divisors
$$\frac\pi4 = 1 - \frac13 + \frac15 - \frac17 + \frac19 - \frac1{11} + \dots$$
:::

This is the series of Leibniz. It was known in India long before, in the school of [Madhava](https://en.wikipedia.org/wiki/Madhava_series). It is usually proved with the arc tangent. Here it says something about paper: *how many dots lie in a circle is decided by how the odd numbers vote.*

But take care. "About $\frac Nd$ times" is wrong by a little each time, by up to one, and there are up to $N$ different $d$. So the errors could add up to $N$, and then nothing would be proved.

:::try careful
Save the argument. Write $G$ as the sum of $v(d)$ over all pairs $d, e$ with $de \le N$. Treat the pairs with $d \le \sqrt N$ and those with $d > \sqrt N$ separately.
+++ A hint
In the second group $e < \sqrt N$. For a fixed $e$ one adds up $v(d)$ over consecutive numbers $d$. How large can such a sum be?
+++ Ours
*First group.* For each $d \le \sqrt N$ the number of $e$ with $de \le N$ is $\frac Nd$, with an error less than $1$. So this group gives $N \sum_{d \le \sqrt N} \frac{v(d)}d$ with an error of at most $\sqrt N$.

*Second group.* Here $e < \sqrt N$. For a fixed $e$ we add $v(d)$ over all $d$ with $\sqrt N < d \le \frac Ne$. The values of $v$ in order are $1, 0, -1, 0, 1, 0, -1, 0, \dots$ The sum over a piece of this is $1$, $0$ or $-1$. So this group gives at most $\sqrt N$ in size.

Together
$$\left| \frac GN - \sum_{d \le \sqrt N} \frac{v(d)}d \right| \le \frac{2\sqrt N}N = \frac2{\sqrt N}.$$
The right side tends to $0$, and $\frac GN$ to $\frac\pi4$. So the sums $\sum_{d \le \sqrt N}\frac{v(d)}d$ tend to $\frac\pi4$ too.
:::

One can read this in two directions. Who knows the circle learns something about the odd numbers. And who knows the votes learns something about the circle. The dots do not know that they stand in a circle, and the primes do not know that there is a $\pi$.

:::try primes
If a number $n$ is chosen with no primes that leave $3$, then all its odd divisors vote for. Use this to find a number that has exactly three nets, one that has exactly seven, and one that has at least a thousand.
+++ Ours
$5^2 = 25$ has three, and $5^6 = 15625$ has seven. For a thousand one can take $5^{999}$, or much smaller $5 \cdot 13 \cdot 17 \cdots$ with ten different primes that leave $1$: then there are $2^{10} = 1024$ nets.
:::

# Numbers without a minus
@ Can one write down every dot with zeros and ones?

To write down a dot, one usually needs two numbers, and for each a sign. Ordinary numbers in base two need neither comma nor sign, just zeros and ones. Is there something like that for dots?

Base two rests on the fact that $2$ splits the whole numbers into two kinds. On the paper the number with two kinds is not $2$. That one makes four. It is $1 + i$, whose net is the chessboard. So let us try powers of $1 + i$, or of one of its turns. We take $b = -1 + i$.

:::piece lamps
:::

*Each digit $1$ adds the power written under it. Can you reach $2$? And $-1$?*

:::law Every dot is a word
Let $b = -1 + i$. Every Gaussian integer can be written in exactly one way as a sum of different powers $1, b, b^2, b^3, \dots$ (The middle is the sum without any term.)
:::

So every dot of the paper, on the left and on the right, above and below, is a word of zeros and ones, and no minus is needed. Minus one is $11101$, for $b^4 + b^3 + b^2 + 1 = -4 + (2 + 2i) - 2i + 1 = -1$.

:::try last
How does one find the last digit of $a + bi$? And then the others? Find the words of $2$ and of $i$.
+++ A hint
All powers of $b$ except $1$ lie on the chessboard of $1 + i$.
+++ Ours
If the last digit is $0$, the number is a multiple of $b$, so a dot of the chessboard: $a + b$ is even, where now $b$ means the second coordinate. If it is $1$, the sum of the coordinates is odd. So the last digit can be read off. Subtract it, divide by $-1 + i$, and go on.

For $2$: the digit is $0$, and $\frac2{-1 + i} = -1 - i$. Again $0$, and $\frac{-1 - i}{-1 + i} = i$. Now the sum of the coordinates is odd, the digit is $1$, and $\frac{i - 1}{-1 + i} = 1$. The last digit is $1$. So $2$ is $1100$. On the way we passed $i$, which is $11$.
:::

So there is at most one word for each dot, since every digit is forced. But does it come to an end? This is no idle question.

:::try loop
Try the base $1 + i$ instead of $-1 + i$. What happens with the number $i$?
+++ Ours
The last digit is $1$, and $\frac{i - 1}{1 + i} = i$. One is back at $i$. So it goes on for ever, and $i$ has no finite word. With the base $1 + i$ one does not reach all dots, though its net is the same.
:::

:::try ends
Show that with the base $-1 + i$ every dot comes to an end.
+++ A hint
How far from the middle is $\frac{z - d}b$, if $z$ has the distance $r$?
+++ Another hint
There is a distance beyond which every step brings one nearer. What remains is to look at finitely many dots.
+++ Ours
Let $r$ be the distance of $z$ from the middle. The next dot is $\frac{z - d}b$ with $d = 0$ or $1$, and its distance is at most $\frac{r + 1}{\sqrt2}$. This is less than $r$ if $r > \frac1{\sqrt2 - 1} = 2.41\dots$ So as long as one is farther out than that, each step makes $a^2 + b^2$, a whole number, smaller. So one day $a^2 + b^2 \le 5$, and it stays so, since $\frac{2.42 + 1}{\sqrt2} < 2.42$.

There are $21$ such dots. One follows them by hand. From $-1$ one goes to $1 + i$, $-i$, $i$, $1$, $0$. The longest way begins at $-2 - i$ and at $-1 - 2i$: it takes $8$ steps. Here are the words:

$1 = 1$, $i = 11$, $-1 = 11101$, $-i = 111$,

$1 + i = 1110$, $-1 + i = 10$, $-1 - i = 110$, $1 - i = 111010$,

$2 = 1100$, $2i = 1110100$, $-2 = 11100$, $-2i = 100$,

$2 + i = 1111$, $1 + 2i = 1110101$, $-1 + 2i = 11001$, $-2 + i = 11111$,

$-2 - i = 11101011$, $-1 - 2i = 11101001$, $1 - 2i = 101$, $2 - i = 111011$.

Whoever does not trust the list adds up the powers. All end, so everything ends.
:::

[Walter Penney](https://doi.org/10.1145/321264.321274) proposed this base in 1965 for calculating machines. In it complex numbers need no special treatment. One adds and multiplies words. Only the carry looks strange: $1 + 1$ is $1100$.

:::try add
Calculate $111 + 11$ with words, column by column, and check it with dots.
+++ A hint
$1 + 1 = 1100$ means: write $0$, and carry $1$ to the second and to the third place further left.
+++ Ours
As dots it is $-i + i = 0$. With words: in the last place $1 + 1$ gives $0$, and a carry to the third and fourth place from the right. In the second place $1 + 1$ gives $0$, and a carry to the fourth and fifth place. In the third place there is $1$ and the carry $1$: $0$, and a carry to the fifth and sixth. In the fourth place there are two carries: $0$, and a carry to the sixth and seventh. In the fifth there are two again, and so on. Every place becomes $0$, and the carry runs away to the left for ever.

That is right, since the sum is $0$. But a machine needs a rule for it. In the ordinary base two something similar happens if one adds $1$ to a number with endlessly many ones on the left.
:::

# A shape that fills the paper
@ Which dots have short words?

With ordinary numbers in base two it is clear which ones have at most three digits: $0$ to $7$, a stretch without gaps. With dots one must look. The words with at most three digits are
$$0, \quad 1, \quad -1 + i, \quad i, \quad -2i, \quad 1 - 2i, \quad -1 - i, \quad -i.$$
Draw a little square round each of them. For more digits it becomes a strange island.

:::piece dragon
:::

*Increase the number of digits. The golden point is the middle. Then let the copies appear.*

The coast gets more and more ragged. But look at the copies. *They fit into each other without any gap.* Square tiles also do that, and hexagons. That such a ragged thing does it seems a miracle. But with words it is simple.

:::law The island fills the paper
Let $k \ge 0$, and let $D$ be the set of all dots with at most $k$ digits in the base $b = -1 + i$. Shift $D$ by all dots of the net of $b^k$. Then every dot of the paper is covered exactly once.
:::

:::try cut
Prove it.
+++ A hint
Cut a word into two parts.
+++ Ours
Every dot has exactly one word. Let its last $k$ digits be the word of $u$, and let the digits before them be the word of $w$. Then the dot is $u + b^kw$, with $u$ in $D$, so it lies in the copy of $D$ that is shifted by $b^kw$. Conversely, if $z = u + b^kw$ with $u$ in $D$, then one gets a word for $z$ by writing the word of $w$ in front of that of $u$, filled up with zeros to $k$ digits. Since $z$ has only one word, $u$ and $w$ are determined.
:::

So it is the same fact that words are unique and that the island fills the paper. On a clock with numbers one would say: $D$ contains, for the net of $b^k$, exactly one dot of each kind. A square with the side from $0$ to $b^k$ does this too, if one is careful with its border. There are very many such tiles for the same net.

:::try turnover
Show that the island looks the same after half a turn round a suitable point.
+++ A hint
Exchange all zeros and ones.
+++ Ours
Let $s$ be the dot with the word $11\dots1$ with $k$ digits. If $z$ has at most $k$ digits, then $s - z$ is the sum of exactly those powers that are missing in $z$. So $s - z$ also lies in $D$. And $z \mapsto s - z$ is half a turn round the point $\frac s2$.
:::

:::try twice
How does the island with $k + 1$ digits arise from the one with $k$? Explain why the islands for $2, 4, 6, \dots$ digits always become about the same size when one shrinks each of them to half the length of the one before.
+++ Ours
The first digit can be $0$ or $1$. So $D_{k + 1}$ consists of $D_k$ and of $D_k$ shifted by $b^k$. By the law these two do not overlap.

Two more digits at the *end* of a word mean: multiply by $b^2 = -2i$ and add one of the four dots with two digits. So $D_{k + 2}$ is $D_k$, turned by a quarter turn and stretched to the double length, with each dot replaced by four. If one shrinks it to half the length, one sees $D_k$ again, turned, but with a finer coast.
:::

If one shrinks the islands in this way for ever, one gets a figure with the area $1$, the [twindragon](https://en.wikipedia.org/wiki/Complex-base_system). It consists of all sums $\frac{d_1}b + \frac{d_2}{b^2} + \dots$ with digits $0$ and $1$. This is the part behind the comma. With ordinary numbers in base ten this part is the stretch from $0$ to $1$. Here it is a dragon.

:::answer 1
Two ideas have met: the number with two kinds of dots, and a way of writing. Why is it just $1 + i$ that one needs for base two on the paper, and what would one need for a base with five digits? What does this have to do with the question **what becomes of the prime numbers among the Gaussian integers**?
:::

# A message with a flaw
@ What good is a prime that falls apart?

When a telephone sends data, it does not send zeros and ones one by one. It sends waves, and each wave has a strength and a phase: two numbers, so a point of the plane. One agrees on some dots of a square net [as the signs](https://en.wikipedia.org/wiki/Quadrature_amplitude_modulation). On the way there is noise, and the point arrives a little shifted. The receiver takes the nearest dot. Mostly this is right. And if not, then most often a *neighbour* of the right dot is taken, one step to the right or left, up or down.

*Can one send a message so that the receiver notices such a step, and can even undo it, without asking again?*

We agree on $13$ signs: the dots at most two steps away from the middle. Since $13 = 3^2 + 2^2$, the prime $13$ falls apart on the paper. So there is a net of the area $13$, and the net of $3 + 2i$ is one. Copies of our diamond, shifted by this net, fill the paper. So every dot of the paper is one of $13$ kinds, and these can be numbered: give the dot $x + yi$ the number $x + 5y$ on the clock with $13$ hours. So $i$ becomes the number $5$, and that fits, since $5 \cdot 5 = 25 = -1$.

:::try steps
What happens to the number of a dot if one goes one step to the right, up, to the left, down? Check that the dots of the diamond have all $13$ numbers.
+++ Ours
To the right means $+1$, up $+5$, to the left $-1$, so $+12$, and down $-5$, so $+8$.

The middle has $0$. Its neighbours have $1, 5, 12, 8$. The four dots at the distance two on the axes have $2, 10, 11, 3$. And $1 + i$, $-1 + i$, $-1 - i$, $1 - i$ have $6, 4, 7, 9$. These are all numbers from $0$ to $12$, each once.
:::

A message now consists of three signs, with the numbers $x, y, z$. The sender may choose the first two freely. (If a step leads out of the diamond, the receiver takes the dot of the diamond with the same number.) The third is chosen so that
$$x + 2y + 4z = 0$$
on the clock with $13$ hours.

:::piece mail
:::

*The message has arrived, but one of the three signs has been pushed by one step. Which one, and in which direction? Try, and then find out how one can know it at once.*

:::try check
Let $s$ be the number that comes out for $x + 2y + 4z$ with the message received. Make a table that says for each $s$ what has happened.
+++ A hint
What does a step to the right in the first sign do to the sum, and what in the second?
+++ Ours
A step changes the number of a sign by $1, 5, 12$ or $8$. In the first sign this changes the sum by the same. In the second it changes it by the double: $2, 10, 11, 3$. In the third by four times as much: $4, 7, 9, 6$. Here the order is always right, up, left, down.

These are twelve different numbers, and $0$ is not among them. So $s = 0$ means that all is well, and every other $s$ names the sign and the direction. For instance $s = 7$: the third sign was pushed up.
:::

Nothing is wasted. Each number on the clock has its meaning. That is why one calls such a code *perfect*.

:::law A perfect code
Let $p$ be a prime number that leaves $1$ on division by $4$, and let $k = \frac{p - 1}4$. There are $k$ numbers $w_1, \dots, w_k$ on the clock with $p$ hours and a number $j$ with $j^2 = -1$ such that the following holds. Take all messages $(x_1, \dots, x_k)$ with $w_1x_1 + \dots + w_kx_k = 0$. Then every sequence of $k$ numbers on the clock is either such a message, or arises from exactly one such message by adding $1$, $j$, $-1$ or $-j$ in exactly one place, and this in exactly one way.
:::

:::try perfect
Prove it. Where does the proof break down for $p = 7$ or $p = 11$?
+++ A hint
Divide the $p - 1$ numbers other than $0$ into groups of four: $w, jw, -w, -jw$.
+++ Ours
Since $p$ leaves $1$ on division by $4$, there is a $j$ with $j^2 = -1$. For $w \ne 0$ the four numbers $w, jw, -w, -jw$ are different, because $1, j, -1, -j$ are, and one may cancel $w$. Two such groups are equal or have nothing in common. So the $p - 1$ numbers other than $0$ fall into $k$ groups. Choose one $w_i$ from each.

Given any sequence, let $s$ be its sum $w_1x_1 + \dots + w_kx_k$. If $s = 0$, it is a message. Then it does not also come from another one by a single step, since a step changes the sum by a number $uw_i \ne 0$. If $s \ne 0$, then $s = uw_i$ for exactly one $i$ and one $u$ among $1, j, -1, -j$. So it is exactly the step $u$ in the place $i$ that one has to undo.

For $p = 7$ and $p = 11$ there is no $j$ on the clock. These primes stay prime on the paper. There is no net with one dot in $7$, and no way to number the dots with $7$ hours so that quarter turns make sense.
:::

[Klaus Huber](https://doi.org/10.1109/18.272484) studied codes of this kind in 1994. So it is an advantage here if a prime falls apart. The number $i$ then becomes an ordinary number, and one can calculate with the steps in the plane on a clock.

:::try seven
Can one save something for the prime $7$? Take as signs the $49$ dots of a straight square with seven dots on each side.
+++ A hint
Modulo $7$ the numbers $a + bi$ form a world with $49$ numbers, in which one can divide.
+++ Ours
Yes. Modulo $7$ one can divide by every $a + bi$ except $0$, because $7$ stays prime. So the $48$ numbers other than $0$ fall again into groups $w, iw, -w, -iw$, and there are $12$ of them. Choose $w_1, \dots, w_{12}$, and take messages with $12$ signs. The proof is the same word for word. Only the alphabet is larger.
:::

:::answer 2
**What becomes of the prime numbers among the Gaussian integers?** You have seen them as nets, as voters, and as alphabets. What is the difference between $7$ and $13$, in one or two sentences?
:::

# Shells
@ What changes on triangle paper?

Square paper is not the only paper. There is also paper with triangles, where each dot has six neighbours. There one can turn by a sixth of a full turn. Let $\omega$ be the dot that comes from $1$ by such a turn. Then $\omega^2 = \omega - 1$, and the dots are the numbers $h + k\omega$ with whole $h$ and $k$.

Nature uses this paper. The shell of many viruses consists of a great number of equal proteins. In 1962 [Donald Caspar and Aaron Klug](https://en.wikipedia.org/wiki/Capsid) explained how: one draws a large equilateral triangle on triangle paper, with its corners on dots, takes twenty copies, and folds them into an icosahedron. At the twelve corners of the solid, five triangles meet, and everywhere else the pattern goes on undisturbed.

:::piece shell
:::

*The two numbers are steps: first $h$ in one direction, then $k$ after a turn by $60^\circ$ to the left. Compare $2, 1$ with $1, 2$.*

:::try count
Show that the large triangle has the area of $T = h^2 + hk + k^2$ small ones. Which values up to $30$ does $T$ have?
+++ A hint
The length of $h + k\omega$ can be found with the law of cosines. Or multiply it by its mirror image.
+++ Ours
The mirror image of $\omega$ is $\bar\omega = 1 - \omega$, and $\omega\bar\omega = 1$. So the square of the length of $h + k\omega$ is
$$(h + k\omega)(h + k\bar\omega) = h^2 + hk(\omega + \bar\omega) + k^2 = h^2 + hk + k^2.$$
The areas of triangles of the same shape are as the squares of their sides. A small triangle has the side $1$.

The values are $1, 3, 4, 7, 9, 12, 13, 16, 19, 21, 25, 27, 28$.
:::

So there are shells with $T = 3$ and $T = 7$, but none with $T = 2$, $5$ or $6$. The number $T$ is used by everybody who studies viruses, and it is nothing else than the area of a net on triangle paper. For the patterns that may turn by a sixth are nets here too, with the same proof: no point of the plane is farther than $\frac1{\sqrt3}$ from the nearest dot, and this is less than $1$.

:::law What becomes of a prime on triangle paper
Let $p$ be a prime number. For $p = 3$ there is exactly one net with one dot in $p$. If $p$ leaves $1$ on division by $3$, there are exactly two, and they are mirror images. If $p$ leaves $2$, there is none.
:::

:::try triangle
Prove that there is a net with one dot in $p$ if $p$ leaves $1$ on division by $3$, and that there is none if it leaves $2$.
+++ A hint
For the second half calculate $4T = (2h + k)^2 + 3k^2$, or try all remainders.
+++ Another hint
For the first half look for $m$ such that $p$ divides $m^2 + m + 1$. Colour all $h + k\omega$ for which $p$ divides $h - mk$.
+++ Ours
*None.* $T = h^2 + hk + k^2 = (h - k)^2 + 3hk$. So $T$ leaves the same as a square on division by $3$, that is $0$ or $1$.

*There is an $m$.* Let $p = 3n + 1$. The equation $x^n = 1$ has at most $n$ solutions on the clock with $p$ hours. So there is an $a \ne 0$ with $m = a^n \ne 1$. By Fermat $m^3 = a^{p - 1} = 1$. So $(m - 1)(m^2 + m + 1) = 0$, and since $m \ne 1$, we have $m^2 + m + 1 = 0$ on the clock.

*The pattern.* Colour $h + k\omega$ if $p$ divides $h - mk$. In every row, for fixed $k$, this is one dot in $p$. Sums and differences of coloured dots are coloured. A sixth of a turn sends $h + k\omega$ to $h\omega + k(\omega - 1) = -k + (h + k)\omega$. This is coloured if $p$ divides $-k - m(h + k)$. With $h = mk$ on the clock this is $-k(1 + m^2 + m) = 0$. So the pattern may turn. Hence it is a net, and it contains one dot in $p$.
:::

That for such $p$ there are exactly two nets, and one for $3$, follows as on the square paper, because here too every number has only one factorisation. So for $T = 7$ there are two shells, a left one and a right one. Both occur [in viruses](https://viralzone.expasy.org/804), and virologists write $d$ or $l$ behind the $7$ to tell them apart.

:::try hands
Which is the smallest $T$ for which there are two shells that are neither equal nor mirror images?
+++ A hint
The number of nets with one dot in $T$ is again a product over the primes. For which $T$ is it at least $3$?
+++ Ours
For a prime $p$ that leaves $1$ on division by $3$ there are $k + 1$ nets with one dot in $p^k$. For $3^k$ there is one, and for the other primes one if $k$ is even and none otherwise. Two nets are a pair of mirror images, or there is only one that is its own image. We need at least three.

With one prime $7^2 = 49$ has three: $7 + 0\omega$, which is its own mirror image, and the pair $5 + 3\omega$, $3 + 5\omega$. With two different primes the smallest is $7 \cdot 13 = 91$, with four nets. So the answer is $T = 49$.
:::

There is also a vote of the divisors here, now by the remainder on division by $3$, and a circle that can be counted in two ways.

:::try leibniz
Which endless sum does one get on triangle paper instead of $1 - \frac13 + \frac15 - \dots = \frac\pi4$?
+++ A hint
A little hexagon round each dot has the area $\frac{\sqrt3}2$. And each net has six nearest dots.
+++ Ours
A divisor votes $1$ if it leaves $1$ on division by $3$, $-1$ if it leaves $2$, and $0$ if it is a multiple of $3$. The same calculation with prime powers as before shows that the sum of the votes is the number of nets. The values of the vote in order are $1, -1, 0, 1, -1, 0, \dots$, and sums over consecutive numbers are again $1$, $0$ or $-1$. So the average number of nets is $1 - \frac12 + \frac14 - \frac15 + \frac17 - \frac18 + \dots$

On the other side a circle with the radius $\sqrt N$ contains about $\frac{\pi N}{\sqrt3/2}$ dots, with an error that grows only like $\sqrt N$. A sixth of them belongs to different nets. So
$$1 - \frac12 + \frac14 - \frac15 + \frac17 - \frac18 + \dots = \frac{2\pi}{6\sqrt3} = \frac\pi{3\sqrt3} = 0.6045\dots$$
:::

So to every paper belongs a way in which the primes fall apart, and an endless sum for $\pi$.

# Your turn
@ Four problems and two open questions

:::try twelve
**Twelve nets.** Which is the smallest number $n$ with exactly twelve nets with one dot in $n$?
+++ A hint
$12 = 3 \cdot 2 \cdot 2 = 4 \cdot 3 = 6 \cdot 2 = 12$
+++ Ours
Only primes that leave $1$ on division by $4$ help. Their exponents $k$ must satisfy: the product of the $k + 1$ is $12$. So the exponents are $2, 1, 1$ or $3, 2$ or $5, 1$ or $11$. One gives the largest exponent to the smallest prime. This makes
$$5^2 \cdot 13 \cdot 17 = 5525, \quad 5^3 \cdot 13^2 = 21125, \quad 5^5 \cdot 13 = 40625, \quad 5^{11}.$$
The smallest is $5525$.
:::

:::try desert
**A stretch without nets.** Show that there are a thousand consecutive numbers $n$ such that there is no net with one dot in $n$ for any of them.
+++ A hint
If a prime $q$ that leaves $3$ on division by $4$ divides $n$ exactly once, then there is no net.
+++ Another hint
There are infinitely many primes that leave $3$. Use a thousand different ones, and ask for one remainder for each.
+++ Ours
There are infinitely many such primes. For let $q_1, \dots, q_r$ be some of them. The number $4q_1 \cdots q_r - 1$ leaves $3$ on division by $4$. So not all its prime factors leave $1$, and one of them leaves $3$. It is none of the $q_i$, since these leave the remainder $-1$.

Choose a thousand different ones $q_1, \dots, q_{1000}$. Look for $n$ with $n + j = q_j$ on the clock with $q_j^2$ hours, for $j = 1, \dots, 1000$. The $q_j^2$ have no common divisors, so there is such an $n \ge 0$. Then $q_j$ divides $n + j$, and $q_j^2$ does not. So among the nets for the prime powers of $n + j$ there is a factor $0$, and there is no net with one dot in $n + j$.
:::

:::try fours
**Blocks of four.** Write the whole numbers $0$ to $3$ in the base $-1 + i$ with four digits: $0000, 0001, 1100, 1101$. Show that the word of *every* ordinary whole number, positive or negative, consists of these four blocks only.
+++ A hint
$(-1 + i)^4 = -4$
+++ Another hint
One can write whole numbers in base $-4$, with the digits $0, 1, 2, 3$.
+++ Ours
Let $n$ be a whole number. Let $c_0$ be its remainder on division by $4$, so $0 \le c_0 \le 3$, and $n_1 = \frac{n - c_0}{-4}$. Go on with $n_1$. One has $|n_1| \le \frac{|n| + 3}4$, which is less than $|n|$ for $|n| > 1$. And $1$ goes to $0$, while $-1$ has the digit $3$ and goes to $1$. So it ends at $0$, and
$$n = c_0 + c_1(-4) + c_2(-4)^2 + \dots$$
Since $(-1 + i)^4 = -4$, one may replace each digit $c_j$ by its block of four: $c_j$ is the sum of the powers that its block names, and the factor $(-4)^j$ shifts it by $4j$ places. This gives a word of zeros and ones for $n$, and there is only one.

For example $-1$ has the digits $1, 3$, for $-4 + 3 = -1$, and indeed the word is $0001\,1101$.
:::

:::try hypotenuse
**Infinitely many that fall apart.** Show that there are infinitely many primes that leave $1$ on division by $4$, by looking at dots that lie one step above the horizontal axis.
+++ A hint
The dot $m + i$ has the area $m^2 + 1$. Which primes can divide it?
+++ Ours
Let $q$ be an odd prime that divides $m^2 + 1$. Then $m^2 = -1$ on the clock with $q$ hours. So $q$ does not stay prime: it divides $(m + i)(m - i)$ and neither factor. Hence $q$ leaves $1$ on division by $4$.

Now let $p_1, \dots, p_r$ be some primes that leave $1$, and $m = 2p_1 \cdots p_r$. Then $m^2 + 1$ is odd and larger than $1$. Each of its prime factors leaves $1$, and is none of the $p_j$, since these divide $m$. So there is always one more.
:::

## Still open

**One step above the axis.** Are there infinitely many numbers $m$ for which $m + i$ is prime, so for which $m^2 + 1$ is a prime number? It begins with $2, 5, 17, 37, 101$. Edmund Landau named the question [in 1912](https://en.wikipedia.org/wiki/Landau%27s_problems) among four about primes that seemed out of reach. It is still open. What is known is that $m^2 + 1$ infinitely often has at most two prime factors. This was proved by Henryk Iwaniec.

**The coast of the circle.** How well does the area $\pi r^2$ tell the number of dots in the circle? Our argument with the little squares shows that the error is at most a multiple of $r$. In truth it seems to be not much larger than $\sqrt r$. Nobody has proved that. Since Gauss the exponent has been pushed down in small steps, [lately in October 2026](https://arxiv.org/abs/2610.21730) to a little under $0.624$. It should be possible to come as close to $0.5$ as one likes, and no further.

:::answer 3
**What becomes of the prime numbers among the Gaussian integers?** Answer for the last time, with the three kinds of primes. Then say where you have met each kind.
:::

:::ours
**Our answer.** Each prime number $p$ makes a net on square paper: every $p$-th dot in every $p$-th row. The question is whether there is something between this net and the whole paper. What lies between can only be a net of squares with the area $p$, askew.

If $p$ leaves $3$ on division by $4$, there is none. The number stays prime. If it leaves $1$, there are exactly two, a left one and a right one, and $p$ is the product of two numbers that are mirror images. And for $2$ there is only one, the chessboard, and it is its own mirror image.

This has consequences wherever square paper is used. The number of all nets with one dot in $n$ is a vote of the divisors, and on average it is $\frac\pi4$. The number $1 + i$, which comes from $2$, is the base in which every dot is a word of zeros and ones. And a prime that falls apart gives a clock on which a step upwards is an ordinary number, so that one can find the error in a message.

On triangle paper the remainder on division by $3$ decides in the same way. The shells of viruses show which areas are possible.
:::

:::found
- All patterns on square paper that look the same from each of their dots, also after a quarter turn
- A vote of the divisors that counts nets
- A proof of the series for $\frac\pi4$ that only counts dots
- A way of writing every dot with zeros and ones, without a minus
- A ragged island whose copies fill the paper
- A code that finds and undoes one wrong step, with nothing wasted
- Why shells of viruses come in the sizes $1, 3, 4, 7, 9, 12, \dots$
:::
