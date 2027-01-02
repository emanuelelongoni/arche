title: One is enough
question: When is one element enough?
design: cyclic
needs: remainders, primes; sums of complex numbers on a circle once, in the sixth chapter
colour: #005f73
form: chapters

# Two wheels
@ Can one button reach everything?

A lock has two wheels. One shows the numbers from $0$ to $m - 1$, the other from $0$ to $n - 1$. There is a single button. Each press moves *both* wheels one place on. Can you reach every setting?

:::piece wheels
:::

*Choose the sizes and go round.* Each field of the table stands for a setting of the two wheels. Try $4$ and $6$, then $5$ and $6$. Collect pairs that work and pairs that do not.

:::answer 0
A first answer, however rough. **When is one element enough?** Here the element is the press of the button. What decides whether it reaches everything?
:::

The first wheel is back at $0$ after $m, 2m, 3m, \dots$ presses, the second after $n, 2n, 3n, \dots$ So both are back for the first time after the least common multiple of $m$ and $n$. There are $mn$ settings. The least common multiple is $mn$ exactly if $m$ and $n$ have no common divisor but $1$.

Builders of machines have known this for a long time. Two toothed wheels that turn against each other wear evenly if each tooth of the one meets each tooth of the other. For this one gives them numbers of teeth without a common divisor. Often it is enough to add a single tooth, the *hunting tooth*.

A group in which one element reaches everything is called *cyclic*. If it is finite, it looks like the hours of a clock with $n$ hours, and the element is a step. All its parts are known: for each divisor of $n$ there is [exactly one](A:grp.foundations.subgroups-of-cyclic).

:::try families
Let $d$ be the greatest common divisor of $m$ and $n$. The settings of the lock fall apart into families, such that the button leads round within each family. How many are there, and how large are they? How can one see, without pressing, whether two settings belong to the same family?
+++ A hint
What does a press do to the difference of the two numbers shown?
+++ Ours
Every family is a ring of the length $\frac{mn}d$, the least common multiple. For after this number of presses, and not before, any setting is back. As there are $mn$ settings, there are $d$ families.

A press does not change the difference of the two numbers, if one looks only at its remainder on division by $d$. (When a wheel jumps from the last number to $0$, it loses $m$ or $n$, and $d$ divides both.) There are $d$ possible remainders, each of them occurs, and there are $d$ families. So two settings belong to the same family if and only if the differences leave the same remainder.
:::

## How many buttons would do?

On a clock with $12$ hours the step $1$ reaches everything. So does the step $5$. The step $4$ does not. It is easy to say which do: a step of $k$ hours on a clock with $n$ hours reaches everything exactly if $k$ and $n$ have no common divisor but $1$.

If you choose the step blindly, how likely is it to be good enough?

:::try chance
For a clock with a prime number of hours, all steps but one are good. Show that there are clocks for which less than one step in a thousand is good.
+++ A hint
Take a number of hours with many different prime factors, each once. A step is good if none of these primes divides it.
+++ Another hint
Compare the product of the numbers $1 + \frac1p + \frac1{p^2} + \dots$ with the sum $1 + \frac12 + \frac13 + \dots$
+++ Ours
Let $n = p_1p_2 \cdots p_r$ be the product of the first $r$ primes. A step has a remainder for each of the $p_i$, all combinations occur, each once, and the step is good if no remainder is $0$. So the good steps have the share
$$\left(1 - \tfrac1{p_1}\right)\left(1 - \tfrac1{p_2}\right) \cdots \left(1 - \tfrac1{p_r}\right) .$$
One divided by it is the product of the sums $1 + \frac1{p_i} + \frac1{p_i^2} + \dots$ If one multiplies out, one gets the sum of all $\frac1k$ for those $k$ that have only the prime factors $p_1, \dots, p_r$. To these belong all $k$ up to $p_r$. The sum $1 + \frac12 + \dots + \frac1N$ exceeds every number. So for large $r$ it is more than $1000$, and the share is less than one in a thousand.
:::

So "one is enough" says little about *which* one. This will be of use. A clock with twelve hours has only four good steps: one hour forward or back, and five hours forward or back. The world of tones lives between these two.

:::read R:dev.grp.foundations.cyclic-by-counting.counts | Which counts betray a cyclic group?
How one can know that one element is enough without finding it.
:::

# Seven fifths
@ Why do the white keys lie where they lie?

The keys of a piano repeat after twelve steps. If tones an octave apart count as the same, there are twelve tones, and they lie on a ring. Seven of them are white. Between neighbouring white keys the steps are $2, 2, 1, 2, 2, 2, 1$. Why like this?

:::piece tones
:::

*Press the tones.* Both rings show the same choice. On the left the tones stand in the order of the keys. On the right one goes on by $7$ steps each time, a *fifth*. This is the other good step of the ring of twelve. Look for seven tones whose steps are only $1$ and $2$, with the two ones as far apart as they can be. Then look to the right.

What looked scattered stands together in one piece. The seven white keys are seven neighbours in the ring of fifths: F, C, G, D, A, E, B. And the five black ones are the rest, so they stand together too.

This is no accident of the number $12$. Suppose one wants to spread $k$ things as evenly as possible on a ring of $n$ places. One takes the exact places $0, \frac nk, \frac{2n}k, \dots$, which are mostly not whole, and goes from each up to the next whole number. Call the $k$ places that one gets the *even choice*.

:::law Even means one step
Let $k < n$ have no common divisor but $1$, and let $t$ be the step for which $kt$ leaves $1$ on division by $n$. Then the even choice of $k$ places on a ring of $n$ consists of $0, t, 2t, \dots, (k - 1)t$.
:::

:::try spread
Prove this. For $n = 12$ and $k = 7$ one has $t = 7$, since $49 = 4 \cdot 12 + 1$.
+++ A hint
When is a whole number $x$ the first one from $\frac{in}k$ on?
+++ Another hint
Multiply by $k$. Which remainders can $kx$ leave on division by $n$?
+++ Ours
A whole number $x$ is the first one from $\frac{in}k$ on exactly if $\frac{in}k \le x < \frac{in}k + 1$. Multiplied by $k$, this says $in \le kx < in + k$. So $x$ is chosen for some $i$ exactly if $kx$ leaves one of the remainders $0, 1, \dots, k - 1$ on division by $n$.

Now $x = jt$ gives $kx = j \cdot kt$, which leaves $j$. As $k$ and $n$ have no common divisor, each remainder comes from only one place $x$. So the chosen places are $0, t, \dots, (k - 1)t$.
:::

So if $k$ and $n$ have no common divisor but $1$, a choice that is spread as evenly as possible is at the same time a row of steps of *one* length. It is even because it is bunched, if one looks at it with the right step.

In music theory such choices are called maximally even. John Clough and Jack Douthett [described them in 1991](https://en.wikipedia.org/wiki/Maximal_evenness). They appear in time as well. Three beats spread on eight places give the rhythm $x..x..x.$, which one knows from Cuba under the name *tresillo*. In 2005 Godfried Toussaint [showed](https://en.wikipedia.org/wiki/Euclidean_rhythm) that many traditional rhythms have this form.

:::try sharp
Move the even choice by $t$, that is, by one step of the kind from which it is made. How many places change? What does this say about the white keys?
+++ A hint
Write down both rows, $0, t, \dots, (k - 1)t$ and $t, 2t, \dots, kt$.
+++ Ours
The two rows have all but one place in common. The place $0$ goes out, and $kt$ comes in. But $kt$ is $1$. So a single thing moves, and only by one place.

The white keys are an even choice, turned round. For $k = 7$ the even choice is $0, 2, 4, 6, 7, 9, 11$, and if one adds $5$ to each, one gets $5, 7, 9, 11, 0, 2, 4$. With C as $0$ these are the white keys, and F stands in the place of $0$.

If one plays the white keys a fifth higher, all remain but one tone, and this one is raised by the smallest step: F becomes F sharp. A fifth higher again a second tone is raised. This is why the signs at the beginning of a line of music come one after the other, and always in the same order. There are up to seven, because there are seven letters, and each is raised once.
:::

:::try twosizes
Let $k < n$ have no common divisor but $1$. In an even choice go from a chosen place to the $j$th chosen place after it, for a fixed $j$ from $1$ to $k - 1$. Show that exactly two distances occur, and that they differ by $1$. (For the white keys: there are major and minor thirds.)
+++ A hint
The chosen places are the numbers $\frac{in}k$, moved up by less than $1$.
+++ Ours
Let $x_i$ be the first whole number from $\frac{in}k$ on. Then $x_{i+j} - x_i$ differs from $\frac{jn}k$ by less than $1$. As $\frac{jn}k$ is not a whole number, there are only two whole numbers at such a distance, the one just below and the one just above. Both occur. If one goes $k$ times by $j$ places, one is round exactly $j$ times, so the distances have the average $\frac{jn}k$, which is not a whole number.
:::

## Six tones and the other six

What does one hear of a set of tones, if one listens only to its distances? Take six of the twelve tones, any six, and the six others. They may look quite different. The six neighbours C to F and the other six are alike, but C, D, E, F, G, A leaves B and the five black keys.

Now count. For each distance $r$ from $1$ to $11$, count how often one can go $r$ places forward from a tone of the set to a tone of the set.

:::law The other half has the same distances
Let a ring have $2k$ places, choose $k$ of them, and let $r$ be a number of places. There are as many chosen places from which $r$ steps forward lead to a chosen place as there are places not chosen from which $r$ steps lead to a place not chosen.
:::

:::try hexachord
Prove it.
+++ A hint
Count also the steps from a chosen place to one that is not chosen.
+++ Ours
Let $x$ be the number of steps by $r$ from a chosen place to one that is not chosen. From each of the $k$ chosen places exactly one step by $r$ starts. So $k - x$ of these steps lead to chosen places.

At each of the $k$ places that are not chosen exactly one step by $r$ arrives. Of these, $x$ come from chosen places. So $k - x$ come from places that are not chosen. Both numbers are $k - x$.
:::

This theorem [goes back](https://en.wikipedia.org/wiki/Interval_vector) to the composer Milton Babbitt. The same question appears where one would not look for it. If one sends X-rays through a crystal, one learns the distances between its atoms, with their directions, but not directly where the atoms are. So one has to ask: do the distances determine the places? Lindo Patterson studied this question in 1939.

:::try fourtones
Compare the four tones $0, 1, 4, 6$ with the four tones $0, 1, 3, 7$ on the ring of twelve. Which distances occur in each? Can one turn the ring, or turn it over, so that the one goes over into the other?
+++ A hint
Going round one way or the other, take the shorter distance. There are six pairs of tones and six distances from $1$ to $6$.
+++ Another hint
Compare the steps from neighbour to neighbour.
+++ Ours
In $0, 1, 4, 6$ the pairs have the distances $1, 4, 6, 3, 5, 2$. In $0, 1, 3, 7$ they have $1, 3, 5, 2, 6, 4$. (From $0$ to $7$ the shorter way is $5$.) So in both every distance from $1$ to $6$ occurs exactly once. By distances they cannot be told apart.

The steps from neighbour to neighbour are $1, 3, 2, 6$ in the first set and $1, 2, 4, 5$ in the second. A turn moves such a list round, and turning over reverses it, but the numbers in it remain. So no turn and no turning over carries the one set to the other.
:::

But change the step. If one multiplies all places by $5$, the first set becomes $0, 5, 8, 6$, in order $0, 5, 6, 8$, with the steps $5, 1, 2, 4$. This is the second list, $1, 2, 4, 5$, only begun at another place. So a turn now carries it to the second set. So the two are the same choice after all, if one reads the ring with its other good step.

There are other good steps in other rings. With a ring of $n$ tones in place of $12$ one has a different music, and a different step $t$.

# A ruler for multiplication
@ Can one multiply by turning a ring?

On a ring of $12$ places one adds by turning. Is there a ring that multiplies?

Take the remainders $1, 2, \dots, 12$ on division by $13$. Write them on a ring, but not in their usual order. Begin with $1$ and double again and again:
$$1, 2, 4, 8, 3, 6, 12, 11, 9, 5, 10, 7 .$$
Then $1$ comes again. All twelve numbers were met. One element is enough.

:::piece ruler
:::

*Turn the inner ring* until its $1$ stands under some number $a$. Now look at any number $b$ of the inner ring. What stands above it? Try to find a rule before you read on.

:::try turning
Say what one reads there, and why.
+++ A hint
Every number is a power of $2$. What does a turn by one place do?
+++ Ours
Above $b$ stands the remainder of $a \cdot b$. Let $a$ be the remainder of $2^s$ and $b$ that of $2^t$. The number $b$ stands $t$ places after the $1$ of its ring. This $1$ has been turned to the place $s$ of the outer ring. So above $b$ is the outer place $s + t$, and there stands the remainder of $2^{s+t} = 2^s \cdot 2^t$.
:::

It is a round slide rule. The old slide rules did the same with a line: they carried the numbers in places so that lengths add when numbers multiply. Here the line has closed to a ring, and nothing is rounded.

For which numbers does such a ring exist?

:::law Every prime has its ring
For every prime $p$ there is a number $g$ whose powers leave all remainders $1, 2, \dots, p - 1$ on division by $p$.
:::

This is [proved elsewhere](R:dev.grp.foundations.primitive-root-mod-p.units-of-a-prime), by counting. The proof says that a $g$ exists, and not which. For $13$ the numbers $2, 6, 7, 11$ do it. For $17$ the number $2$ does not.

With the ring, equations become easy that look hard. To take a power is to multiply the place on the ring.

:::try cuberoots
On division by $13$: which numbers have a cube that leaves $5$? Which have a cube that leaves $2$? And which have a fifth power that leaves $2$?
+++ A hint
In the ring that begins with $1$ and doubles, $1$ has the place $0$, $2$ the place $1$, and $5$ the place $9$.
+++ Ours
If $x$ has the place $y$, its cube has the place $3y$, on a ring of twelve places. For $5$ we need that $3y$ leaves $9$ on division by $12$. So $y$ is $3$, $7$ or $11$, and $x$ is $8$, $11$ or $7$. For $2$ we need that $3y$ leaves $1$. This is impossible, for $3$ divides $12$. So no cube leaves $2$.

For the fifth power we need that $5y$ leaves $1$. This has the one solution $y = 5$, so $x = 6$. Indeed $6^5 = 7776 = 598 \cdot 13 + 2$.
:::

:::try roots
Let $d \ge 1$. In a ring of $n$ places, how many places $y$ are there for which $dy$ is the place $0$?
+++ Ours
Let $e$ be the greatest common divisor of $d$ and $n$. The number $n$ divides $dy$ exactly if $\frac ne$ divides $\frac de y$. As $\frac ne$ and $\frac de$ have no common divisor, this says that $\frac ne$ divides $y$. There are $e$ such places: $0, \frac ne, \frac{2n}e, \dots$ So there are $e$ of them, and never more than $d$.
:::

This is a sign by which one recognises that one element is *not* enough.

:::try noring
Consider only the remainders that have no common divisor with $n$. Let $n = ab$, where $a$ and $b$ are larger than $2$ and have no common divisor. Show that these remainders cannot be written on such a ring.
+++ A hint
How many solutions has $x^2 = 1$?
+++ Ours
There is a number $x$ that leaves $1$ on division by $a$ and $-1$ on division by $b$, because $a$ and $b$ have no common divisor. Its square leaves $1$ for both, so for $n$. But $x$ is neither $1$ nor $-1$, since $a, b > 2$. So $1$, $-1$, $x$ and $-x$ are four different solutions of $x^2 = 1$. In a ring there are at most two.
:::

:::read R:dev.grp.homs.cyclic-unit-groups.which-moduli | For which $n$ are the units modulo $n$ cyclic?
The whole list of the numbers that have such a ring.
:::

Which primes can use the ring of $2$, or the ring of $10$? Emil Artin conjectured in 1927 that every whole number does it for infinitely many primes, except $-1$ and the squares. For a long time not a single number was known for which this is true. In October 2026 a [manuscript](https://github.com/openai/math/blob/main/CONTENTS.md) (number 029 of a list published by OpenAI) announced a proof for all of them.

# No two arrows alike
@ How should a radar change its tone?

A radar sends out a row of short tones and listens for the echo. The echo is delayed, by the distance. And all its tones are raised or lowered together, if the target moves. So the echo is a copy of the row, shifted in two directions. One wants to recognise the shift. For this a wrongly shifted copy must not look nearly right.

:::piece pings
:::

*Shift the copy.* Time goes to the right and pitch upwards. The piece counts how many tones of the copy fall on tones of the row. Try the choice "one step up each time" first. A copy shifted by one in both directions agrees in nine tones of ten. Then try "powers of $2$".

With the powers of $2$, however one shifts, at most *one* tone agrees. Only the true position gives all ten.

This says that all arrows from one tone to another are different. If two arrows had the same length and direction, a shift by this arrow would bring two tones onto tones.

:::law All arrows are different
Let $p$ be a prime, and let the powers of $g$ leave all remainders $1, \dots, p - 1$ on division by $p$. Place a point in column $i$ at the height of the remainder of $g^i$, for $i = 1, \dots, p - 1$. Then no two arrows between points of this picture are equal.
:::

:::try arrows
Prove it.
+++ A hint
Let an arrow go $h$ columns to the right, from column $i$ to column $i + h$. How much does it rise?
+++ Ours
Take two arrows that are equal. If they go to the left, turn both round. No arrow goes straight up, since each column has one point. So both go $h$ columns to the right, with $0 < h < p - 1$, one from column $i$, the other from column $j$. Both rise by the same amount. So $p$ divides the difference of
$$g^{i+h} - g^i = g^i(g^h - 1) \qquad \text{and} \qquad g^j(g^h - 1) .$$
As $h$ is smaller than $p - 1$ and positive, $g^h$ does not leave $1$. So $p$ divides $g^i - g^j$. As $i$ and $j$ lie between $1$ and $p - 1$, they are equal. So the two arrows are the same arrow.
:::

John P. Costas asked for such arrangements [in 1965](https://en.wikipedia.org/wiki/Costas_array), for sonar. In the same year Edgar Gilbert published the construction with the powers of $g$, with rows and columns exchanged. Lloyd Welch found it again later, and it is often called by his name.

:::try corner
A square of $10$ by $10$ is filled in this way, with $p = 11$ and $g = 2$. Find from it such arrangements of $9$ and of $8$ points, again with one point in each row and each column.
+++ A hint
If one takes a point away, with its row and its column, the rest must still fit together. Where should the point lie?
+++ Another hint
One may begin with any column: take $i = 0, \dots, 9$.
+++ Ours
If the point lies in a corner, one takes away the first column and the lowest row, say, and a full square remains. Arrows of the rest are still different.

Begin with $i = 0$. The first point has the height $1$, so it lies in the corner. If one takes it away, $9$ points remain. The next is $i = 1$ with the height $2$. It now lies in the corner of what is left. Take it away too, and $8$ points remain. This works for every prime for which $g = 2$ can be used.
:::

Our arrangements come from a ring that one element fills. Not all arrangements with different arrows are of this kind. Is there one for every size? With tricks of this sort, with others that use other rings, and by trying, one finds one for each size up to $31$. For $32$ and for $33$ nobody knows. We found no report of one in December 2026. In all that time no size has been proved to be impossible either.

# One ring for all words
@ Can five colours tell which card you hold?

A pack of $31$ cards is cut a few times. Five people take the next five cards, one each. The magician asks: "Will all who have a red card please stand up?" Three rise. And the magician names all five cards.

:::piece trick
:::

*Cut the pack and look at the colours.* To cut is to turn the ring, so a cut does not disturb it. From the five colours the first card can be found. How?

Write $1$ for red and $0$ for black. The pack is a ring of $31$ digits:
$$1000010010110011111000110111010$$
Look at any five neighbours. There are $31$ places to begin. And there are $31$ words of five digits, if one leaves out $00000$. Each occurs exactly once. So five colours tell the place.

How does one find such a ring? Here one element does all the work.

:::piece register
:::

*Choose a rule.* Five cells hold digits. In each step the digits move one place to the left. The first one falls out, and on the right a new digit comes in: the sum of the chosen cells, where $1 + 1 = 0$. The first cell always takes part. The piece runs through the words until the first word comes again. Which rules meet all $31$?

:::try pushback
Why does the first word always come back, and why must the first cell take part?
+++ Ours
If the first cell takes part, each step can be undone. The new digit is the old first one plus other digits that are still visible. So one can calculate the old first digit. A step that can be undone, on finitely many words, leads each word round a ring back to itself.

If the first cell did not take part, two words that differ only in the first digit would have the same successor. Then one could get into a ring without having begun in it.
:::

:::try odd
Suppose the rule uses an odd number of cells. Show that it never gives a ring of $31$ words.
+++ A hint
Begin with $11111$.
+++ Ours
The sum of an odd number of ones is $1$. So $11111$ is followed by $11111$. This word stands alone, and no other word leads to it. The same is true of $00000$, with every rule. So of the $32$ words at most $30$ can lie in any other ring.
:::

Of the sixteen rules, six give the full ring. The ring above comes from the simplest one: *the new digit is the first plus the third.* This is a computation that one can do in one's head while the audience sits down.

:::law A full ring for every length
For every $k \ge 1$ one can choose cells among $k$ cells such that the rule "the new digit is the sum of the chosen ones" leads from each word that is not $0 \dots 0$ through all $2^k - 1$ of these words.
:::

:::try field
Prove this. You may use: there is a finite field with $2^k$ elements, and in it one element $x$ has all elements but $0$ among its powers. (The second is again a [counting argument](A:grp.abelian.finite-subgroup-of-field-cyclic).)
+++ A hint
In this field $1 + 1 = 0$. Look for a relation between $x^k$ and the lower powers of $x$. What do the coefficients say?
+++ Another hint
To get digits from elements of the field, take a map $\lambda$ to $\{0, 1\}$ with $\lambda(u + v) = \lambda(u) + \lambda(v)$ that is not always $0$. Let the $i$th digit be $\lambda(x^i)$.
+++ Ours
*The rule.* Let $m$ be the smallest number for which $x^m$ is a sum of some of the powers $1, x, \dots, x^{m-1}$. If one multiplies this relation by $x$ again and again, all powers of $x$ become sums of these $m$ powers. So all $2^k$ elements do, and $2^m \ge 2^k$. On the other hand, different sums of $1, \dots, x^{m-1}$ are different elements, for otherwise there would be a relation for a smaller number. So $2^m \le 2^k$, and $m = k$. The power $1$ occurs in the relation, or else one could divide by $x$ and get a smaller one. So
$$x^k = 1 + (\text{some of } x, \dots, x^{k-1}) .$$
This chooses the cells, and the first is among them.

*The ring.* Every element of the field is in exactly one way a sum of some of $1, x, \dots, x^{k-1}$. Let $\lambda$ say whether $1$ is used. Put $s_i = \lambda(x^i)$. Multiply the relation by $x^i$ and apply $\lambda$: then $s_{i+k}$ is the sum of the chosen ones among $s_i, \dots, s_{i+k-1}$. So the digits follow the rule.

*All words are different.* Suppose the words that begin at $i$ and at $j$ are equal, with $0 \le i < j < 2^k - 1$. Then the digits agree from there on for ever, by the rule. So $\lambda(x^l \cdot u) = 0$ for all $l \ge 0$, where $u = x^i + x^j$. This $u$ is not $0$. As every element but $0$ is a power $x^l$, the products $x^l u$ are all elements but $0$. But $\lambda(1) = 1$, a contradiction. So the $2^k - 1$ words are different. None of them is $0 \dots 0$, because after it only zeros would come. So they are all words.
:::

## The ring and its copies

Lay the ring on a copy of itself that has been turned by a few places. How well do they agree?

:::try shiftadd
Take a full ring from such a rule, with $2^k - 1$ digits, and turn a copy by some places, but not all the way round. Add the two, digit by digit. Show that the sum is again the same ring, turned by some other number of places. Conclude: the copy differs from the ring in exactly $2^{k-1}$ places.
+++ A hint
Does the sum follow the rule?
+++ Another hint
How many ones has the full ring?
+++ Ours
The rule only adds. So if two rows of digits follow it, their sum follows it too. The sum is not a row of zeros, for the ring is not equal to its copy, since all its words are different. So in the sum stands a word that is not $0 \dots 0$. This word occurs in the ring, and from there on the rule makes both go on in the same way. So the sum is the turned ring.

The two differ where the sum has a $1$. The number of ones in the ring is the number of its words that begin with $1$, and there are $2^{k-1}$ of these.
:::

So a turned copy agrees in $2^{k-1} - 1$ places and differs in $2^{k-1}$, however one turns it. This is as undecided as it can be with an odd number of places. Only the true position agrees everywhere. This makes it easy to find, and so one can measure time with such rings.

The satellites by which a telephone finds its place send codes of [$1023$ digits](https://en.wikipedia.org/wiki/GPS_signals), which repeat every thousandth of a second. Each code is the sum of two different full rings, from two registers with ten cells each, and for each satellite the second ring is turned by another number of places. Such a sum is not a full ring itself, and its turned copies do not all differ from it in the same number of places. For the first satellite they differ in $480$, $512$ or $544$ places. But this is always about one half. So here too the true position stands out clearly, and the receiver turns its own copy until it fits.

:::try sevenring
Three cells and the rule "first plus second" give the ring $1001011$ of seven digits. Number the places from $0$ to $6$. On which places stand the zeros? What differences do these places have?
+++ Ours
The zeros stand on the places $1$, $2$ and $4$. The differences, on a ring of seven, are
$$2 - 1 = 1, \ \ 4 - 2 = 2, \ \ 4 - 1 = 3, \ \ 1 - 4 = 4, \ \ 2 - 4 = 5, \ \ 1 - 2 = 6 .$$
Each occurs once. This is what the count of agreements says: ring and copy have the same number of ones and differ in four places, so in two places the ring has a $1$ and the copy a $0$, and in two it is the other way round. As the ring has three zeros, exactly one zero falls on a zero, for each turn.

Turned seven times, the three places give seven sets with three elements, and any two of these sets have exactly one element in common. One step makes all of them from one.
:::

Rings in which *all* words, $0 \dots 0$ included, occur exactly once are called de Bruijn rings. One gets one from a full ring, if one puts one more $0$ into the longest row of zeros. Nicolaas de Bruijn counted them in 1946. For words of five digits there are $2048$. It turned out later that Camille Flye Sainte-Marie had [found the same number](https://en.wikipedia.org/wiki/De_Bruijn_sequence) in 1894.

# Shares of the clock
@ Can a clock be divided among steps that are all different?

A step that does not reach everything reaches a part. (On a clock with $12$ hours the step $10$ reaches the same as the step $2$. For each part we take the smallest step that reaches it. This one divides the number of hours.) Divide the hours of a clock among several such parts. One takes the even hours. Another one takes every fourth hour from $1$ on. A third takes every fourth hour from $3$ on. Now each hour belongs to exactly one.

Two of the steps are equal here, $4$ and $4$. Can one do it with steps that are all different?

:::piece shares
:::

*Choose a step and press the place where it shall begin.* Each share must consist of free places. Try to fill the clock with different steps.

:::answer 1
Now with more behind it. **When is one element enough?** And what do you see in the parts, when it is not enough?
:::

It never works. One does not have to try all clocks for this.

:::law The largest step comes at least twice
Let all whole numbers be divided into finitely many shares, at least two. Let each share consist of all numbers that one reaches from one of them by going forward and back in steps of a fixed length. Then the largest step occurs at least twice.
:::

For a clock with $N$ hours, if all steps divide $N$, the same follows, if one unrolls it into the row of all whole numbers.

The proof needs a small wonder. Place $n$ equal weights at the corners of a regular polygon with $n \ge 2$ corners. Their centre is the middle. Now walk round the polygon, always with the same step, and put a weight on each corner that you reach, until you are back at the beginning, or several times so. If the step does not bring you back at once, the corners that you have loaded are again those of a regular polygon (perhaps with only two corners), and all have the same load. So the centre is again the middle.

:::try centre
Prove the law. Use complex numbers of the size $1$: put $\omega = e^{2\pi i/m}$, where $m$ is the largest step, and give the place $x$ the weight $\omega^x$.
+++ A hint
Choose a number $N$ that all steps divide, and look only at the numbers $0, 1, \dots, N - 1$. What is the sum of their weights?
+++ Another hint
What is the sum over a share with the step $d$ if $d < m$? And if $d = m$?
+++ Ours
Let $N$ be a common multiple of all steps. Look at the numbers $0, 1, \dots, N - 1$. As $m$ divides $N$, one has $\omega^N = 1$. As there are at least two shares, $m$ is larger than $1$.

A share with the step $d$ has $\frac Nd$ of these numbers, $a, a + d, a + 2d, \dots$, where $a < d$. Their weights add up to
$$\omega^a\left(1 + \omega^d + \omega^{2d} + \dots + \omega^{N - d}\right) .$$
If $\omega^d \neq 1$, this is $\omega^a\frac{\omega^N - 1}{\omega^d - 1} = 0$, because $\omega^N = 1$. That is so for each $d < m$. It is also so for all numbers from $0$ to $N - 1$ together, with $d = 1$. But for $d = m$ one gets $\omega^a\frac Nm$, which is not $0$.

The weights of the shares add up to the weight of all. So the shares with the largest step $m$ have the sum $0$ together. If there were only one, its weight would be $0$, and it is not $0$.
:::

Leonid Mirsky and Donald Newman found this around 1950. They had been asked by Paul Erdős, and [did not publish it](https://en.wikipedia.org/wiki/Covering_system).

:::try merge
Suppose that the largest step $m$ occurs *exactly* twice. Show that the two shares can be joined to one share with the step $\frac m2$.
+++ Ours
Let the two shares begin at $a$ and $b$. By the last proof $\omega^a + \omega^b = 0$. So $\omega^{b-a} = -1$. This is a power of $\omega$ that is $-1$, and so $m$ is even and $b - a$ is $\frac m2$ up to multiples of $m$. So together the two shares contain exactly the places that one reaches from $a$ with the step $\frac m2$.
:::

If shares may *overlap*, different steps are possible.

:::try overlap
Show that every whole number has at least one of these properties: it is even; it is divisible by $3$; it leaves $1$ on division by $4$; it leaves $5$ on division by $6$; it leaves $7$ on division by $12$.
+++ Ours
Everything repeats after $12$. Left over by the first two are $1, 5, 7$ and $11$. The third takes $1$ and $5$, the fourth $5$ and $11$, the last $7$.
:::

The steps are $2, 3, 4, 6, 12$. Erdős asked whether one can also do it with different steps that are all as large as one likes. In 2015 Bob Hough showed that one cannot: the smallest step is always less than $10^{16}$. Whether it can be done with different *odd* steps larger than $1$ is not known.

# Never back
@ What if the step fits no clock?

Up to here every step led back. Now take a ring without places, a circle, and turn by a part $\alpha$ of the whole circle that is not a fraction. Then no turn is ever repeated. If $i\alpha$ and $j\alpha$ were the same place, then $(i - j)\alpha$ would be a whole number.

Does the step reach everything? It cannot. The circle has far more points than there are steps. But it comes [as near as one likes](A:nt.approx.kronecker) to every point.

And on its way it keeps a strange order.

:::piece leaves
:::

*Turn the angle.* A plant puts out one leaf after the other, each turned by the same angle against the last one, and the older ones move outward. For many angles arms appear, and between them empty space. Near $137.5$ degrees the disc is filled evenly. This is about the angle that one finds on many plants.

Look at the number below. It tells how many different gaps there are, if one sees the leaves only by their direction from the centre. Try to get four.

:::law Three gaps
Walk round a circle with steps of one length, and mark the first $N \ge 2$ places, all of them different. They divide the circle into $N$ gaps. These have at most three different lengths.
:::

:::try gaps
Prove it. Number the places $0, 1, \dots, N - 1$ in the order in which they were reached.
+++ A hint
Take a gap, from place $i$ to place $j$, and turn it by one step. When is the result a gap again?
+++ Another hint
What can go wrong? There are just three possibilities, and each happens for at most one gap.
+++ Ours
Turn the gap from $i$ to $j$ by one step. Its ends come to the places $i + 1$ and $j + 1$. The result is again a gap, of the same length, except perhaps in three cases.

- $i = N - 1$, for then there is no place $i + 1$. This happens for one gap only, the one that follows the place $N - 1$.
- $j = N - 1$. This too happens for one gap only.
- A place $k$ lies inside the turned gap. If $k \ge 1$, then the place $k - 1$ would have lain inside the first gap, which is empty. So $k = 0$. The turned gap contains the place $0$ inside, so the first gap contained inside it the point that lies one step *before* $0$. At most one gap does this. (None does it if this point is itself one of the marked places.)

Now begin with any gap and turn it step by step. As long as none of the three cases happens, one gets gaps of the same length, with larger and larger numbers. This must end. So every gap has the same length as one of the three exceptional ones.
:::

If there are three lengths, the largest is [the sum of the two others](A:nt.equidistribution.three-gaps). This is also true if the step is a fraction of the circle.

:::try sumgap
Prove this too.
+++ A hint
If there are three lengths, there is a gap of the third sort. Turned by one step, it is divided by the place $0$ into two parts.
+++ Another hint
Take the gap that begins at $0$ and turn it step by step. Where does it end?
+++ Ours
If there are three lengths, all three cases happen, for different gaps. Turn the gap of the third sort by one step. Only the place $0$ lies inside, so $0$ divides it into two gaps, one that ends at $0$ and one that begins at $0$. Its length is the sum of these two, and it is longer than each of them.

Turn the gap from $0$ to a place $j$ step by step. After $s$ steps it goes from $s$ to $j + s$. It can never become the gap of the third sort, which is longer. As $j > 0$, the end reaches the place $N - 1$ before the beginning does. So this gap is as long as the one that ends at $N - 1$. In the same way the gap that ends at $0$ is as long as the one that begins at $N - 1$. So the third length is the sum of the two others.
:::

Now the seven white keys come back. A pure fifth, the interval of the first tones of a trumpet, multiplies the frequency by $\frac32$, and an octave by $2$. In the circle of the octave it is a turn by $\alpha = \log_2\frac32 = 0.58496\dots$

:::try nofraction
Why does one never get back to the first tone by pure fifths, up to octaves?
+++ Ours
After $n$ fifths and $m$ octaves back the frequency is multiplied by $\frac{3^n}{2^{n+m}}$. This is $1$ only if $3^n = 2^{n+m}$. But a power of $3$ is odd. So $n = 0$.
:::

So the row of fifths never closes, and a scale has to stop somewhere. If one stops after $N$ tones, there are in general steps of three different sizes in the scale. For which $N$ are there only two? By calculation, up to $60$, this happens for
$$N = 2, 3, 5, 7, 12, 17, 29, 41, 53 .$$
Among them are the five tones of the songs of many peoples, the seven white keys, and all twelve.

## Enough for any few

There is another way in which one element can be nearly enough.

:::try fractions
Take all fractions with addition. Show: for any finite number of fractions there is one fraction of which all of them are multiples. But there is no fraction of which *all* fractions are multiples.
+++ Ours
Write the finitely many fractions with a common denominator $q$. Then all are multiples of $\frac1q$.

Suppose that all fractions were multiples of $r$. Then $r \neq 0$, and $\frac r2$ would be a whole multiple of $r$, which it is not.
:::

In such a group one element is enough for each finite question, and none is enough for all questions together. In a finite group there is no room for this difference.

:::try pairs
Suppose that in a finite group for any two elements there is one element of which both are powers. Show that one element is enough for the whole group.
+++ Ours
Let $g$ be an element with as many different powers as possible, and let $h$ be any element. By assumption $g$ and $h$ are powers of some $k$. Then all powers of $g$ are powers of $k$. As $k$ does not have more powers than $g$, the powers are the same. So $h$, a power of $k$, is a power of $g$.
:::

:::answer 2
**When is one element enough?** Two kinds of answers have come together: enough to reach everything, and enough to come near to everything. Say in your own words what they have in common, and what separates them.
:::

# Your turn
@ What can you do with one step?

## Four problems

:::try threewheels
A lock has three wheels with $6$, $10$ and $15$ places. A button may turn each wheel by any fixed number of places. How many settings can one reach with one button at most? How many buttons does one need to reach all?
+++ A hint
Any two of the numbers have a common divisor, but not all three.
+++ Another hint
Look at the remainders for $2$, $3$ and $5$ separately. How many wheels know something about the remainder for $2$?
+++ Ours
After $30$ presses every wheel has gone round a whole number of times, whatever the button does. So one button reaches at most $30$ of the $900$ settings, and the button that moves each wheel by one place reaches $30$.

Two buttons are enough. A wheel with $6$ places is the same as two small wheels with $2$ and $3$ places, by the first lock. So the three wheels are the same as six small ones, with $2, 3, 2, 5, 3, 5$ places. Put them into two groups, each with one wheel of $2$, one of $3$ and one of $5$ places. Let the first button turn each wheel of the first group by one place, and nothing else. It reaches all $30$ settings of this group, since $2$, $3$ and $5$ have no common divisors. The second button does the same for the other group. Together they reach $30 \cdot 30 = 900$.
:::

:::try hands
The hour hand and the minute hand of a clock have been made of equal length, by mistake, and move smoothly. At how many moments between noon and midnight can one not tell the time from the hands?
+++ A hint
Let $t$ be the part of the twelve hours that has passed. Where do the hands stand?
+++ Another hint
When would the picture with the two hands exchanged also be a true time?
+++ Ours
The hour hand has gone the part $t$ of a round, the minute hand $12t$ rounds. Only their places on the circle count. With the hands exchanged, $12t$ would be the place of the hour hand. The minute hand would then have to stand at $12 \cdot 12t = 144t$, and it stands at $t$. So the exchanged picture is a true time exactly if $143t$ is a whole number. From noon on and before midnight there are $143$ such moments.

At some of them the exchange changes nothing, because the hands lie on each other: $12t$ and $t$ are the same place if $11t$ is a whole number, and this happens $11$ times. As $143 = 11 \cdot 13$, these are among the others. So there remain $143 - 11 = 132$ moments at which one cannot tell the time.
:::

:::try stars
Join $n$ points on a circle, evenly spread, by always going on by the same number of places, until all points are met and the line closes. For $n = 5$ one gets the pentagon and one star. For which $n \ge 5$ is there exactly *one* star beside the ordinary polygon?
+++ A hint
Which steps reach all points? Which two steps give the same picture?
+++ Another hint
If $n$ is divisible by a prime $p \ge 7$, how many steps are there at least?
+++ Ours
The steps $k$ from $1$ to $n - 1$ that have no common divisor with $n$ reach all points, and $k$ and $n - k$ give the same picture. So we look for the $n$ with exactly four good steps.

If $n = p_1^{a_1} \cdots p_r^{a_r}$, there are $p_1^{a_1 - 1}(p_1 - 1) \cdots p_r^{a_r - 1}(p_r - 1)$ good steps. For this to be $4$, each $p_i - 1$ must divide $4$. So only the primes $2$, $3$ and $5$ are possible. With $5$: this factor alone is $4$ (and $20$ for $25$), so the rest must give $1$, and $n$ is $5$ or $10$. Without $5$: for $2, 4, 8, 16$ one has $1, 2, 4, 8$, and for $3, 9$ one has $2, 6$. So $4$ comes from $8$ and from $4 \cdot 3 = 12$. Hence $n$ is $5$, $8$, $10$ or $12$.
:::

:::try nineteen
Some have built instruments that divide the octave into $19$ or into $31$ equal steps. The best fifth has then $11$ steps of $19$, or $18$ steps of $31$. Take seven tones that follow each other by fifths. In which of the two cases are they an even choice, up to a turn? Which steps does the scale have in each case?
+++ A hint
What is $7 \cdot 11$ on division by $19$?
+++ Another hint
If a choice of seven places is even, which sizes of steps between neighbours are possible?
+++ Ours
$7 \cdot 11 = 77 = 4 \cdot 19 + 1$. So $11$ is the step $t$ for $n = 19$ and $k = 7$, and by the law the seven tones are an even choice. The places are $0, 11, 3, 14, 6, 17, 9$, in order $0, 3, 6, 9, 11, 14, 17$. The steps are $3, 3, 3, 2, 3, 3, 2$.

For $31$ the places are $0, 18, 5, 23, 10, 28, 15$, in order $0, 5, 10, 15, 18, 23, 28$. The steps are $5, 5, 5, 3, 5, 5, 3$. In an even choice the steps differ from $\frac{31}7$ by less than $1$, so they would have to be $4$ and $5$. So this is not an even choice.
:::

## Still open

*Arrows.* Is there a square of $32$ by $32$ with $32$ points, one in each row and column, in which all arrows are different? Is there a size for which there is none?

*Odd steps.* Can one cover all whole numbers by finitely many shares with different odd steps larger than $1$? By a [manuscript](https://arxiv.org/abs/2607.25628) of July 2026 the least common multiple of the steps would have to be larger than $10000$.

*Shares of a group.* Let a group be divided into finitely many shares, at least two, each of the form $aH$ with a subgroup $H$. Must two of the subgroups have the same index? For the whole numbers this follows from the law on the largest step, for there the index is the step. M. Herzog and J. Schönheim conjectured it for all groups in 1974. In November 2026 a [manuscript](https://arxiv.org/abs/2611.11002) by Murali Menon announced a proof for all solvable groups. For all groups together it is open.

:::answer 3
**When is one element enough?** Give your answer for the last time. A good one says how one recognises it, what one gains from it, and in which ways one element can be nearly enough.
:::

:::ours
**Our answer.** In a finite group one element is enough if its steps meet everything before they come back. For wheels that all turn by one place at each press this means that no two of their sizes have a common divisor except $1$. For a finite group it means that for each $d \ge 1$ never more than $d$ elements satisfy $x^d = 1$. In an infinite group one element is enough if its steps forward and back meet everything, as the step $1$ does among the whole numbers. Such an element never comes back to where it began. If it did so after $r \ge 1$ steps, it would meet at most $r$ elements. If one element does it, there are often others, and it can be worth while to change from one to another. The white keys are scattered for one step and stand together for the other.

What does one gain? A finite whole that is filled by one element can be written on a ring. Then the hard operation becomes a turn. Multiplication becomes a slide rule. And something that is known about the element tells something about all places at once. The powers of $g$ are all different up to $g^{p-1}$, and so no two arrows are alike. Take a full ring that comes from a rule of sums, and a copy that is not turned all the way round. Their sum is the same ring again, turned by some other number of places. So every such copy differs from the ring in the same number of places.

If one element is not enough, it still divides the whole into equal parts. And if one divides a clock completely among parts of different elements, at least two, one cannot mix them as one likes: the largest step comes at least twice.

One element can also fail and be nearly enough. On a circle it can come near to every point without ever being back, and it leaves gaps of at most three lengths. Among the fractions one element is enough for any finite number of them, but none is enough for all.
:::

:::found
- Two wheels with $m$ and $n$ places and one button that moves both by one place reach all settings exactly if $m$ and $n$ have no common divisor but $1$
- If $k < n$ have no common divisor but $1$, an even choice of $k$ places among $n$ is a row of steps of one length, and a move by this step changes one place only
- On a ring of $2k$ places, a choice of $k$ places and the other half have the same distances, equally often
- For a prime $p$ the numbers $1, \dots, p - 1$ can be written on a ring so that a turn multiplies, and if $g$ fills this ring, its first $p - 1$ powers give points among which all arrows are different
- For every $k$ there is a rule with $k$ cells that meets all words of $k$ digits but $0 \dots 0$, and its ring differs from each copy that is not turned all the way round in exactly $2^{k-1}$ places
- If a clock is divided into at least two shares whose steps divide the number of hours, the largest step occurs at least twice
- The first $N \ge 2$ places of a walk round a circle, if they are different, leave gaps of at most three lengths, and if there are three, the largest is the sum of the others
- If in a finite group any two elements are powers of one, one element is enough for the whole
:::
