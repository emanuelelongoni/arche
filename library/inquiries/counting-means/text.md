title: As many, and nobody counted
question: What does it mean to count?
design: counting-means
needs: whole numbers and sums; the idea of chance and of an average
colour: #265c3a
form: chapters

# Odd and different
@ Can one know that there are as many of these as of those, without a number?

Write $10$ as a sum of odd numbers, where the order does not matter:
$$9 + 1, \quad 7 + 3, \quad 5 + 5, \quad 7 + 1 + 1 + 1, \quad \dots$$
There are ten ways. Now write $10$ as a sum of numbers that are all different:
$$10, \quad 9 + 1, \quad 8 + 2, \quad 7 + 3, \quad 7 + 2 + 1, \quad \dots$$
Ten ways again. With $11$ there are twelve of each kind, and with $100$ there are $444\,793$ of each. Nobody has compared those one by one. So how can one know it?

One does not have to know how many there are. It is enough to turn every sum of the first kind into one of the second kind, in such a way that one can also turn it back.

:::piece merge
:::

*Each bar is one number in the sum.* Press a bar, and then another one of the same length, and the two become one. Press an even bar twice, and it breaks in the middle. Begin with odd bars, and go on until all are different.

:::try order
Begin with $3 + 3 + 3 + 3 + 3 + 1 + 1$ and join equal numbers until all are different. Does it matter which two you join first? What do you get from $3$ taken $m$ times?
+++ A hint
Nothing that comes from the threes can ever be equal to something that comes from the ones. Why?
+++ Ours
From the threes come $3, 6, 12, 24, \dots$, and from the ones $1, 2, 4, 8, \dots$ A number of the first kind is three times a power of two, and one of the second kind is a power of two. So they never meet, and one may look at the threes alone.

At the end they are $3 \cdot 2^i$ with different $i$, and together $3m$. So $m$ is written as a sum of different powers of two, and this is possible in only one way. So the end is settled from the beginning. Here $5 = 4 + 1$ and $2 = 2$, and one gets $12 + 3 + 2$, whatever one does first.
:::

:::law As many odd as different
For every $n \ge 1$ there are as many ways to write $n$ as a sum of odd numbers as there are to write it as a sum of different positive numbers. The order of a sum does not count.
:::

*Proof.* Begin with a sum of odd numbers, and join equal ones until all are different. This ends, since each time there is one number less. As we have seen, the end does not depend on the order in which one joins. Now go back: break every even number in the middle, and go on with the halves, until only odd numbers are left. Here the order does not matter either, since $u \cdot 2^i$ with $u$ odd always becomes $2^i$ times $u$. If one joins and then breaks, one gets back the odd sum from which one started. If one breaks and then joins, one gets sums of different numbers $u \cdot 2^i$ again, in which for each $u$ the total is the same as before. Since a number is a sum of different powers of two in only one way, it is the same sum. $\square$

Leonhard Euler knew this in 1748. He proved it by a calculation with infinite products. James Glaisher showed in 1883 how to match the sums.

What have we done? To *count* means to match things with the numbers $1, 2, 3, \dots$ But the numbers are only one possible partner. One can match things with one another. This needs no numbers at all, and it gives more. After a calculation one knows that there are as many. After a matching one knows *which belongs to which*.

:::try tens
Change the proof as little as possible and show: a sum for $n$ in which no number ends in the digit $0$ is as frequent as one in which no number occurs ten times or more.
+++ Ours
Now join *ten* equal numbers to one that is ten times as large, and break each number that ends in $0$ into ten equal parts. Each number is $u \cdot 10^i$ in exactly one way, with $u$ not ending in $0$. And each $m$ is in exactly one way a sum of powers of ten in which none occurs ten times or more. These are its digits. All other words of the proof remain.

So the proof gives a theorem that nobody had asked for. That is a sign that one has understood it.
:::

:::read R:dev.comb.tally.rules.same-number | When have two collections the same number of elements?
Why counting the same things twice always gives the same number, and what this has to do with matching.
:::

:::answer 0
**What does it mean to count?** Two kinds of things are equally many, and you have not seen a number. Give a first answer.
:::

# The same taken away
@ If one takes the same away from both sides, is it still a match?

In a hall there are five people in red and five in blue, and four ushers. Somebody has made two lists. On the first stand the people in red and the ushers. On the second stand the people in blue and the same ushers. And each person on the first list has been given a partner on the second one. Nobody is left over on either side.

So there must be as many in red as in blue: $14 - 4 = 14 - 4$... But that is counting. Can one make from *this* matching a matching of red and blue?

Ruby is red. If she has a blue partner, good. But perhaps her partner is an usher. Then we cannot use him. But he stands on the first list too, and there he has a partner himself. Let us ask that one.

:::piece subtract
:::

*Press somebody in red and follow the lines.* Whenever one comes to an usher on the right, one goes on from the same usher on the left.

:::try walk
Show that each walk ends with somebody in blue, and that two walks never end with the same person.
+++ A hint
Can a walk come to the same usher twice? From where would it have come the first time?
+++ Ours
Walk backwards. Whoever stands on the right has exactly one partner on the left. If this is an usher, go to the same usher on the right, and so on. So each step of a walk can be undone in exactly one way.

Suppose that a walk came to an usher twice, and take the first such usher. Before the second visit it was at the same place as before the first one. So either an earlier usher had been visited twice, or the walk had come back to its beginning in red. But no step leads to somebody in red. So it visits each usher at most once, and it ends. It can only end with somebody in blue.

If two walks ended with the same person in blue, one could walk back from there, and would find the same beginning for both.
:::

:::law Subtraction without numbers
Let $X$ and $Y$ be sets with a matching between them. Let some things in $X$ and some in $Y$ be *bad*, only finitely many, and let there be a matching between the bad ones in $X$ and the bad ones in $Y$. Then the two matchings together give a matching between the good ones in $X$ and the good ones in $Y$.
:::

*Proof.* Begin with a good $x$ and go to its partner in $Y$. If this is bad, go to *its* partner among the bad ones in $X$, and from there to the partner in $Y$, and so on. That is the walk from before, where "the same usher" is now the partner among the bad ones. Each step can be undone in only one way, so no bad thing comes twice. There are only finitely many, so the walk ends, and it ends with a good one in $Y$. In the same way one goes back. $\square$

The sets $X$ and $Y$ may be infinite. Only the bad things have to be finite in number.

:::try hotel
Show by an example that this is necessary: find a matching of all with all, and a matching of bad with bad, such that the good ones cannot be matched.
+++ A hint
One good thing on one side, none on the other.
+++ Ours
Let $X$ consist of Ruby and the ushers $1, 2, 3, \dots$, and $Y$ of the ushers $1, 2, 3, \dots$ alone. Match Ruby with usher $1$, usher $1$ with usher $2$, usher $2$ with $3$, and so on. Nobody is left over on either side. The ushers are the bad ones, each matched with themselves. Ruby's walk goes to $1$, to $2$, to $3$, and never ends. And there is nobody in blue for her.

So infinite sets can be matched, but one must not subtract them.
:::

This little walk has done something that is not little. In 1894 Leonard Rogers found, and Srinivasa Ramanujan found again, that among the sums for a number there are as many of these two kinds: those in which each number leaves the remainder $1$ or $4$ on division by five, and those in which any two numbers differ by two or more. For $9$ there are five of each. It was proved in several ways, but always by calculation. For a long time nobody could say which sum belongs to which. In 1981 Adriano Garsia and Stephen Milne could. They had matchings for larger sets, and matchings for what was too much in them, and they let things walk.

:::try nine
Find the five sums of each kind for $9$.
+++ Ours
With $1, 4, 6, 9$ only: $9$; $6 + 1 + 1 + 1$; $4 + 4 + 1$; $4 + 1 + 1 + 1 + 1 + 1$; and nine ones.

With differences of at least two: $9$; $8 + 1$; $7 + 2$; $6 + 3$; $5 + 3 + 1$.

And which belongs to which? To look at the two lists does not help much.
:::

# Two by two
@ How does one compare two halves of the same set?

Six people stand about. How many groups can be formed with an even number of people, and how many with an odd number? The empty group counts as even. One can add up how many groups there are of each size. Or one asks Ada.

:::try ada
Show that there are as many even groups as odd ones, if there is at least one person.
+++ Ours
Let Ada be one of the people. If Ada is in a group, Ada leaves it. If not, Ada joins. So each group gets a partner, and the partner of the partner is the group itself. An even group always gets an odd partner.
:::

Nothing was counted here either. Give each even group a plus and each odd one a minus. Ada puts all into pairs, a plus with a minus. In each pair they cancel.

Often a rule of this kind does not work for all. Some things are left over because the rule says nothing about them. That is no misfortune. They are the answer.

:::law Only those left over count
Let each thing in a finite set have a sign, plus or minus. Let some of the things be put into pairs, each pair a plus and a minus. Then the number of all things with plus, less the number of all with minus, is the same as for those that are left over.
:::

*Proof.* Each pair adds $1 - 1 = 0$. $\square$

The proof has one line. The art is to find the pairs.

:::try cuts
Write $n$ as a sum of positive numbers, and now let the order count, so that $1 + 2$ and $2 + 1$ are different. Let $n \ge 2$. Are there more such sums with an even number of terms, or with an odd number?
+++ A hint
Look only at the beginning of the sum.
+++ Ours
As many. If the sum begins with $1$, add this $1$ to the next number. There is a next one, as $n \ge 2$. If it begins with a larger number, cut a $1$ off in front. Each of these undoes the other, and the number of terms changes by one. Nobody is left over.

For $n = 1$ the sum "$1$" is left over, since it has no next number.
:::

:::try clubs
In a village there are some clubs. You want to know how many people belong to none of them. You are told how many people there are, how many are in each club, in each two at once, in each three at once, and so on. Show that
$$\text{in none} = \text{all} - \text{(sum for single clubs)} + \text{(sum for pairs)} - \text{(sum for threes)} + \cdots$$
by pairing.
+++ A hint
What are the things? Take a person together with a *list* of clubs, all of which they belong to. The list may be empty.
+++ Another hint
Let each person do with their lists what Ada did with the groups.
+++ Ours
The things are pairs of a person $x$ and a set $S$ of clubs such that $x$ is in every club of $S$. Its sign is plus if $S$ has an even number of clubs. Then the right side counts the things with their signs: the empty sets give "all", the sets with one club the second term, and so on.

Whoever is in at least one club chooses one of them, a favourite. If it is in $S$, it is taken out, if not, it is put in. So all things with such a person cancel in pairs. What is left over are the people in no club, each with the empty set, and plus. So the right side is their number.
:::

This formula is old and is used everywhere. Usually one proves it by an identity about binomial numbers. Here one sees why it must be so: *everybody who is in a club cancels themselves out*.

:::read R:dev.comb.tally.exactly.what-overlaps | How does one count what overlaps?
The same formula from the side of a single person, what happens if one stops early, and what it says about hats.
:::

# A staircase
@ What is left over when nearly everything cancels?

Back to sums of different numbers, without order. For $7$ there are five of them. An even number of terms have $6 + 1$, $5 + 2$, $4 + 3$. An odd number have $7$ and $4 + 2 + 1$. So there is one more of the even ones. For $8$ there are three of each kind. For $9$ there are four of each, for $10$ five, and for $11$ six. But for $12$ there are seven even and eight odd ones.

Euler saw this in 1740, and could prove it only ten years later. The difference is nearly always $0$. At $1, 2, 5, 7, 12, 15, 22, 26, \dots$ it is $1$ or $-1$. What are these numbers?

Fabian Franklin found in 1881 a way to see it. Draw a sum as rows of squares, the longest on top. Two places are important: the *shortest row*, at the bottom, and the *slope*. The slope begins at the end of the longest row and goes down to the left, one square in each row, as long as each row is shorter by exactly one than the one above.

:::piece stairs
:::

*Lay the shortest row on the slope, or take the slope off and lay it below as a new row.* The rows must stay different in length. In nearly all pictures exactly one of the two is possible.

:::try move
Let the shortest row have $r$ squares and the slope $s$ squares. When can the row be laid on the slope, one square at the end of each of the first $r$ rows? When can the slope be taken off and become a new shortest row? Show that the one undoes the other.
+++ A hint
If $r \le s$, there is room on the slope. If $r > s$, the slope is short enough to be a new row at the bottom. Now look for exceptions.
+++ Ours
Let first the slope not reach the shortest row. If $r \le s$, take the shortest row away and put one square at the end of each of the first $r$ rows. They stay different. The new slope has exactly $r$ squares, since row $r$ has grown and the next one has not. And the new shortest row is longer than $r$. If $r > s$, take the slope off and lay its $s$ squares below. Since $s < r$, and the last row has lost nothing, the rows are different. Now the shortest row is $s$, and the slope is at least as long as it was. So in the new picture one has the other case, and the move there undoes the first.

Now let the slope reach the shortest row, so that it has as many squares as there are rows. If $r < s$, everything is as before, for without the shortest row there are $s - 1 \ge r$ rows left. If $r > s + 1$, one can take the slope off, and the shortest row is left with $r - 1 > s$. That is good. But if $r = s$, a row is missing for the last square. And if $r = s + 1$, then the shortest row has only $s$ squares left, and a second row with $s$ squares would come. In these two cases neither move is possible.
:::

Each move changes the number of rows by one. So it pairs even with odd. And left over are only the two exceptions. In them every row is shorter by one than the one above, there are $k$ rows, and the shortest has $k$ or $k + 1$ squares. For three rows these are
$$5 + 4 + 3 = 12 \quad \text{and} \quad 6 + 5 + 4 = 15 .$$

:::try exceptions
Which numbers are these for $k$ rows? Which sign do they have?
+++ Ours
$k + (k+1) + \dots + (2k - 1) = \dfrac{k(3k - 1)}2$, and with one more in each row $\dfrac{k(3k+1)}2$. For $k = 1, 2, 3, 4$ these are $1, 2$; $5, 7$; $12, 15$; $22, 26$. All are different, so for each $n$ at most one picture is left over. It has $k$ rows, so the sign is plus for even $k$.
:::

So among all the sums of different numbers at most one stands alone. For $100$ there are $444\,793$ of them, an odd number, and $100$ is one of our special numbers, with $k = 8$. This is [Euler's pentagonal theorem](A:comb.partitions.pentagonal).

## What the one that is left is good for

Now take *all* sums for $n$ without order, equal terms allowed. Let $p(n)$ be how many there are, with $p(0) = 1$. For $n = 1, 2, 3, 4, 5, 6$ these are $1, 2, 3, 5, 7, 11$. There is no simple formula. But we have a staircase.

:::try smallest
Let $n \ge 1$. Take two sums, $\mu$ and $\lambda$, which together make $n$. In $\mu$ all numbers are to be different, in $\lambda$ everything is allowed, and both may be empty. The sign is plus if $\mu$ has an even number of terms. Put all such pairs $(\mu, \lambda)$ into pairs of plus and minus, so that nothing is left over.
+++ A hint
Look at the smallest number that occurs in both together.
+++ Ours
Let $t$ be the smallest number that occurs in $\mu$ or in $\lambda$. There is one, since $n \ge 1$. If $t$ is in $\mu$, move it over to $\lambda$. If it is not in $\mu$, it is in $\lambda$, and then move one $t$ from there to $\mu$. The numbers in $\mu$ stay different. The smallest number is still $t$. So the second move undoes the first, and $\mu$ has one term more or one less.
:::

Now sort the same pairs by $\mu$. For each $\mu$ with the sum $m$ there are $p(n - m)$ possible $\lambda$. But the $\mu$ with the same sum $m$ cancel, by the staircase, except for $m = 0, 1, 2, 5, 7, 12, 15, \dots$ So the result is
$$p(n) - p(n-1) - p(n-2) + p(n-5) + p(n-7) - p(n-12) - p(n-15) + \cdots = 0 .$$

:::law Each number from a few before
For $n \ge 1$ we have $p(n) = p(n-1) + p(n-2) - p(n-5) - p(n-7) + p(n-12) + p(n-15) - \cdots$, where the signs change after every two terms, and $p$ of a negative number is $0$.
:::

For $p(10)$ this needs four additions: $30 + 22 - 7 - 3 = 42$. For $p(100)$ one needs only the numbers before, and each from at most sixteen terms. The result is $190\,569\,292$. Nobody would like to write these sums down.

Two pairings, one after the other, and both say nearly nothing: move the smallest, move the slope. Together they count what one cannot list.

:::answer 1
Here something is counted by striking out. **What does it mean to count?** What does one know about the things that were struck out?
:::

# One formula, many counts
@ What does one count if one puts a strange number into a formula?

Take words with $n$ letters, of which $k$ are $1$ and the others $0$. In each word count the *disorder*: how often does a $1$ stand before a $0$, not necessarily next to it? The word $0011$ has disorder $0$, and $1100$ has $4$.

For $n = 4$, $k = 2$ there are six words, with disorders $0, 1, 2, 2, 3, 4$. Write this down as
$$W(x) = 1 + x + 2x^2 + x^3 + x^4 .$$
The $2$ before $x^2$ says: two words with disorder $2$.

:::piece words
:::

*Choose how long the words are and how many ones they have.* The bars say how many words have which disorder. Then put a number in for $x$.

If one puts in $x = 1$, each word counts once, and one gets the number of words. Nothing new. But what does one count for $x = -1$? Or for $x = 2$?

:::try minusone
For $x = -1$ a word counts plus if its disorder is even, and minus if it is odd. Put the words into pairs. Which are left over?
+++ A hint
If two neighbours $1\,0$ change places, the disorder falls by exactly one.
+++ Another hint
Divide the word into twos: first and second letter, third and fourth, and so on.
+++ Ours
Divide the word into twos, where for odd $n$ the last letter stands alone. Look for the first two that consists of different letters, $0\,1$ or $1\,0$, and exchange them. All other pairs of a $1$ and a $0$ stand as before, so the disorder changes by exactly one. Whoever does it twice is back.

Left over are the words that consist of $0\,0$ and $1\,1$ only, with perhaps a single letter at the end. All have even disorder: a double before a double gives $4$ or $0$, and a double before the single letter $2$ or $0$.
:::

:::law Put in minus one
Let $0 \le k \le n$. The words with $k$ ones and $n - k$ zeros, counted with plus for even and minus for odd disorder, give the number of ways to choose $\lfloor k/2 \rfloor$ things out of $\lfloor n/2 \rfloor$. Only if $n$ is even and $k$ is odd do they give $0$.
:::

*Proof.* The words left over are decided by which of the $\lfloor n/2 \rfloor$ twos are $1\,1$. If $n$ is even, there is no single letter, so $k$ must be even, and $k/2$ twos are $1\,1$. If $n$ is odd, the single letter is $1$ exactly if $k$ is odd. In both cases $\lfloor k/2 \rfloor$ twos are $1\,1$. All of them count plus. $\square$

:::try mirror
Show that this is also the number of words, with $k$ ones and $n - k$ zeros, that read the same backwards.
+++ Ours
Such a word is decided by its first $\lfloor n/2 \rfloor$ letters, and for odd $n$ by the letter in the middle. Each $1$ of the first half comes twice. So if $n$ is even, $k$ must be even, and if $n$ is odd, the middle is $1$ exactly if $k$ is odd. In each case $\lfloor k/2 \rfloor$ of the $\lfloor n/2 \rfloor$ places have a $1$.
:::

So if one puts in $-1$, one counts the words that look the same in a mirror. Nobody could have read this from the formula.

## And two?

A row of $n$ lamps. A *pattern* says which are on. Two patterns can be laid on one another: a lamp is on if it was on in exactly one of them. A set of patterns is called *closed* if it contains the dark pattern, and with any two patterns also what one gets by laying them on one another.

:::try tidy
Let $C$ be closed. Call a place *important* if some pattern in $C$ has its first burning lamp there. Show that for every important place there is exactly one pattern in $C$ that has its first lamp there, and that is dark at all other important places.
+++ A hint
For "at least one" begin with any pattern that has its first lamp there, and tidy it up from left to right. For "at most one" lay two of them on one another.
+++ Ours
*At least one.* Take a pattern with the first lamp at this place. Go through the later important places from left to right. If the pattern burns at one of them, lay a pattern on it that has its first lamp there. This changes nothing further to the left, and now it is dark there.

*At most one.* Lay two such patterns on one another. The result is in $C$. It is dark at the place itself, as both burn there, and at all other important places. If it were not wholly dark, its first lamp would stand at an important place. So it is dark, and the two are equal.
:::

So a closed set is known if one knows its tidy patterns. Write under each important place a $1$ and under each other place a $0$. That is a word! A tidy pattern has its first lamp at its $1$, is dark at all other $1$s, and may do what it likes at the $0$s that come later. So for each "$1$ before a $0$" there are two possibilities. And that is the disorder.

:::law Put in two
For $0 \le k \le n$ the number of closed sets of patterns on $n$ lamps that have $k$ important places is the sum of $2^{\text{disorder}}$ over all words with $k$ ones and $n - k$ zeros. Such a set has $2^k$ patterns.
:::

*Proof.* We have seen that the word and the choices at its free places are decided by the closed set. Now let a word and the choices be given. They give $k$ patterns. Take all that one gets by laying some of them on one another. This set is closed. At the place of the $i$th $1$ only the $i$th pattern burns. So one can read off at these places which patterns were used, and there are $2^k$ results, all different. The first lamp of a result stands at the first $1$ whose pattern was used. So the important places are the $1$s, and the given patterns are the tidy ones. $\square$

For four lamps and $k = 2$ this is $1 + 2 + 2 \cdot 4 + 8 + 16 = 35$.

If one puts in $3$, one counts the same for lamps with three states, and so on [for every prime number](A:comb.partitions.gaussian). So one and the same formula counts words, mirror words, and closed sets of lamps, each time by another number that is put in. The formula belongs to none of them. It is as if they all were shadows of one thing.

:::try backwards
Show that there are as many closed sets with $2^k$ patterns as with $2^{n-k}$.
+++ Ours
Read each word backwards, and then exchange $0$ and $1$. A $1$ before a $0$ becomes a $1$ before a $0$ again: reading backwards turns it into $0$ before $1$, and the exchange turns this into $1$ before $0$. So the disorder stays, and $k$ becomes $n - k$.
:::

# A dive, and ten fingers
@ Can one count what nobody can look at?

On a chessboard place eight queens such that none attacks another, so no two in the same row, column or diagonal. In how many ways can it be done? One begins with the first column, then the second, and each time one tries all the squares that are still free. This is a tree with many branches, and most of them end too early.

For a large board the tree is too large. Then one can do something daring: go down *once*, by chance. In each column choose one of the free squares, each with the same chance, and note how many there were. If one gets to the end, multiply these numbers. If one is stuck before, write $0$.

:::piece dive
:::

*Each dive gives one number.* Dive often, and look at the average.

The numbers are wild. Of a hundred dives, about thirteen come to the end, and then the number is at least $360$. So each single answer is badly wrong. And yet:

:::law One dive is right on average
Let a finite tree be given, and let some of its ends be *good*. Go from the root to an end, and at each fork choose one of the branches, each with the same chance. Write down the product of the numbers of branches if the end is good, and $0$ if not. Then the average of this number, over all that chance can do, is exactly the number of good ends.
:::

*Proof.* Let $e$ be a good end, and let $b_1, b_2, \dots, b_r$ be the numbers of branches on the way there. One gets to $e$ with the chance $\frac1{b_1} \cdot \frac1{b_2} \cdots \frac1{b_r}$, and then writes down $b_1 b_2 \cdots b_r$. So $e$ adds to the average exactly $1$. $\square$

So *each good end counts as one*, here too. Only this time chance counts them. Donald Knuth showed in 1975 how useful this is. Before one lets a machine search for weeks, one can ask a few hundred dives how long it will take.

For eight queens the average is $92$, and there are $92$ ways.

:::try badtree
"Right on average" does not mean "nearly right". Take this tree: twenty times one after the other there is a fork with two branches, where the left one ends at once and the right one leads on. All ends are good. How many are there? What do most dives say?
+++ Ours
There are $21$ ends. With chance $\frac12$ the first step goes left, and the dive says $2$. With chance $\frac14$ it says $4$, with $\frac18$ it says $8$, and so on. Each of these adds $1$ to the average. But whoever makes ten dives will hardly ever see more than $2, 4, 8, 16, 32$, and will think that there are about five or ten ends. The rest of the average hides in dives that almost never happen. For instance, with the chance of one in $2^{19}$ one goes right nineteen times, and then the number is $2^{20}$, more than a million.
:::

## On the fingers

You want to count the cars on a road, many hundreds of them, but you can only remember how many of your ten fingers are stretched. That gives eleven states. It cannot work. But it can nearly work.

Begin with no finger. When a car comes and $c$ fingers are stretched, toss a coin $c$ times. Only if it shows heads each time, stretch one more. So the first car always counts, the next one with chance $\frac12$, and later cars hardly ever. At the end say: *there were $2^c - 1$ cars.*

:::piece fingers
:::

*Let cars pass, and compare.* One pair of hands is often wrong by half. But many pairs of hands together are good.

:::law Right on average again
After $n$ cars the average of $2^c - 1$, over all that chance can do, is exactly $n$.
:::

*Proof.* At the beginning $2^0 - 1 = 0$. Let $c$ fingers be stretched. With the chance $\frac1{2^c}$ the number $2^c$ becomes $2^{c+1}$, so it grows by $2^c$. So on average it grows by $\frac1{2^c} \cdot 2^c = 1$ with each car, whatever $c$ is. $\square$

This is due to Robert Morris, who had to count many things at once in 1977, in a machine with very little room. Of course a pair of hands has only ten fingers, and the law allows more. With ten fingers one gets to $1023$, and then one needs toes. For a million twenty are enough, more or less.

:::try spread
How far is one pair of hands off? Show that the average of $4^c$ after $n$ cars is $1 + \frac{3n(n+1)}2$. Conclude that the average of the *square* of the error is $\frac{n(n-1)}2$.
+++ A hint
How much does $4^c$ grow on average if $c$ fingers are stretched? Use the law.
+++ Ours
With the chance $\frac1{2^c}$ it grows from $4^c$ to $4 \cdot 4^c$, so on average by $3 \cdot 2^c$. Before the car number $j + 1$ the average of $2^c$ is $j + 1$, by the law. So after $n$ cars the average is $1 + 3(1 + 2 + \dots + n)$.

The error is $2^c - (n + 1)$. Its square is $4^c - 2(n+1)2^c + (n+1)^2$, and on average this is $1 + \frac{3n(n+1)}2 - (n+1)^2 = \frac{n^2 - n}2$. So a usual error is about $0.7\, n$. If one takes the average of a hundred pairs of hands, it becomes ten times smaller.
:::

So there is a second meaning of the word. To count exactly means to match each thing with its own number. But one can also give each thing the same *weight* in an average, and then look at only a few.

:::answer 2
**What does it mean to count?** Somebody says: "There are about $92$, I have looked at a hundred dives." Have they counted?
:::

# Whose choice was it?
@ If there are as many, is there always a good reason?

Ada, Ben and Cleo can stand in a row in six ways. And they can exchange their hats in six ways, if it also counts when everybody keeps their own. So there are as many *orders* as *exchanges*, and for $n$ people both are $n! = 1 \cdot 2 \cdots n$.

Is there a matching? Certainly. Say: an order is compared with the alphabetical one. If Ben stands first, where Ada would stand in the alphabet, then Ada gets Ben's hat, and so on.

But who says that the alphabet counts? If the three had other names, the same row would belong to another exchange. Let us call a matching *fair* if it does not depend on names: if one renames the people everywhere, in the row and in the exchange, then partners are still partners.

:::piece rename
:::

*On the left are the orders, on the right the exchanges.* Choose how the people are renamed. A line that leads to a line again is dark, a line that is broken is red. Press an order and then an exchange to change the matching. How many lines can you make dark at once?

:::try fair
Show that for two or more people there is no fair matching between orders and exchanges.
+++ A hint
There is one exchange that every renaming leaves as it is.
+++ Ours
It is the exchange in which everybody keeps their hat. If one renames the people, it is still the same. So in a fair matching its partner would have to remain the same under every renaming too. But its partner is an order, in which somebody stands first and somebody second. If one gives each the name of the other, the order is another one.

So in the picture the line to "all keep" can never be dark. If two people swap names, at most four of the six lines stay, and if all three names move on, at most three.
:::

:::law As many, and no fair matching
For $n \ge 2$ people there are as many orders as exchanges of hats, but every matching between them needs a choice that treats the people differently.
:::

So "as many" and "the same" are different. The exchanges have a centre, the one in which nothing happens. The orders have none. Only when somebody has chosen *one* order, they become matched: every order comes from the chosen one by exactly one exchange. It is the same as with dates and durations. There is a duration zero, but there is no day zero, until somebody has fixed one.

And what about Ada? We asked her to join the group or leave it. That was not fair either.

:::try fairada
Groups with an even number of people and groups with an odd number: for which $n \ge 1$ is there a *fair* matching between them?
+++ A hint
For odd $n$ there is a very simple one. For even $n$ look for groups that no renaming changes.
+++ Ours
For odd $n$: match each group with all the others, those that are not in it. The sizes add up to $n$, so one is even and one is odd. Nobody is preferred.

For even $n$: the empty group remains the same under every renaming. So its partner must be a group with an odd number of people that remains the same too. But if somebody is in a group and somebody else is not, a renaming that exchanges the two changes it. So only the empty group and the group of all remain the same, and both are even. So there is no fair matching.
:::

So for six people one needs Ada, or somebody else whom one picks out. It is not that we have not been clever enough.

That is where counting ends as a way to understand. The number forgets everything except "as many". Whoever finds a matching knows more. And whoever finds a matching that needs no choice has perhaps found that the two things were one.

# Your turn
@ Who belongs to whom?

## Four problems

:::try three-kinds
**Three kinds of sums.** Now the order counts. Match, without calculating: the sums for $n$ made of ones and twos, the sums for $n + 1$ made of odd numbers, and the sums for $n + 2$ made of numbers that are at least $2$. Here $n \ge 1$.
+++ A hint
Cut each odd number into a one and some twos.
+++ Another hint
Cut each number that is at least $2$ into a two and some ones. What does every result begin with?
+++ Ours
Write $2j + 1$ as $1 + 2 + \dots + 2$. Then a sum for $n + 1$ with odd numbers becomes a sequence of ones and twos that begins with $1$. One can read it back, since a new number begins at each $1$. Leave out the first $1$. What remains is any sum for $n$ made of ones and twos.

Write $m \ge 2$ as $2 + 1 + \dots + 1$. Then a sum for $n + 2$ becomes a sequence that begins with $2$, and a new number begins at each $2$. Leave out the first $2$.

How many there are, was not asked. They are the Fibonacci numbers: for $n = 4$ there are five of each kind.
:::

:::try joinorbreak
**Join or break.** Take all sums for $n$ without order, equal terms allowed. How many more are there with an even number of terms than with an odd number? For $n = 4$ there are three of the first and two of the second kind. Show: without the sign this is the number of sums for $n$ with numbers that are *odd and different*.
+++ A hint
Pair by the moves from the very beginning: join two equal numbers, or break an even one.
+++ Another hint
Let $a$ be the largest even number in the sum and $b$ the largest number that occurs twice or more. Compare $a$ with $2b$.
+++ Ours
Put $a = 0$ or $b = 0$ if there is no such number. If both are $0$, all numbers are odd and different, and the sum is left over. Otherwise: if $2b > a$, join two of the $b$ to $2b$. If $a \ge 2b$, break one $a$ into two halves.

After joining, the largest even number is $2b$, and no number larger than $b$ occurs twice, so one has to break, and is back. After breaking, $\frac a2$ occurs twice, and it is the largest such number, since $b \le \frac a2$. And $a$ occurred only once, as otherwise $b \ge a$. So all even numbers left are smaller than $a = 2 \cdot \frac a2$, and one has to join, and is back.

The number of terms changes by one each time. In the sums that are left over, $n$ is a sum of odd numbers, so the number of terms is even or odd as $n$ is. So they all have the same sign. For $n = 4$ it is $3 + 1$ alone.
:::

:::try visitors
**Many visits.** All day long people come through a door, and many come several times. In the evening you want to know how many *different* people there were, but you can remember only one number. Somebody gives each person, when they come for the first time, a random number between $0$ and $1$ on a badge, and they keep it. You remember the smallest number you have seen. What can you say in the evening?
+++ A hint
Who comes twice shows the same badge. So you have the smallest of $n$ random numbers, where $n$ is what you want to know. What is its average?
+++ Another hint
Imagine one more person, who comes too late. What is the chance that their number would be the smallest of all?
+++ Ours
The average of the smallest of $n$ numbers is $\frac1{n+1}$. For think of one more, number $n + 1$. None of the $n + 1$ is preferred, so with the chance $\frac1{n+1}$ the new one is the smallest of all. On the other hand, if the smallest of the first $n$ is $m$, the chance that a new number lies below it is $m$. So on average $m$ is $\frac1{n+1}$.

So if you remember $m$, say about $\frac1m - 1$. A single number is a bad witness, but with many badges for each person, and the average of the smallest numbers, it becomes good.
:::

:::try lampgame
**All closed sets.** Let $G_n$ be the number of all closed sets of patterns on $n$ lamps. So $G_0 = 1$, $G_1 = 2$, $G_2 = 5$. Show that $G_{n+1} = 2 G_n + (2^n - 1) G_{n-1}$ for $n \ge 1$, and calculate $G_4$.
+++ A hint
Let $W_{n,k}$ be the number of closed sets with $k$ important places. Look at the last letter of the word.
+++ Another hint
From the last letter you get $W_{n+1,k} = W_{n,k-1} + 2^k W_{n,k}$. Now count in two ways: a closed set together with one of its patterns that is not dark.
+++ Ours
If the last letter of the word is a $1$, it makes no new disorder. If it is a $0$, all $k$ ones stand before it. So
$$W_{n+1,k} = W_{n,k-1} + 2^k W_{n,k} = W_{n,k-1} + W_{n,k} + (2^k - 1) W_{n,k} .$$
The last term counts pairs: a closed set with $2^k$ patterns on $n$ lamps, and one of its patterns $v$ that is not dark. There are $2^n - 1$ such $v$. In how many closed sets does a given $v$ lie? Choose a lamp that burns in $v$. Of such a closed set keep only the patterns in which this lamp is dark. They form a closed set on the other $n - 1$ lamps, with half as many patterns, and one gets the old set back by laying $v$ on each of them. So there are $W_{n-1,k-1}$, and $(2^k - 1) W_{n,k} = (2^n - 1) W_{n-1,k-1}$. Now add for all $k$.

So $G_3 = 2 \cdot 5 + 3 \cdot 2 = 16$ and $G_4 = 2 \cdot 16 + 7 \cdot 5 = 67$.
:::

## Still open

Take a square table with the entries $0$, $1$ and $-1$. In each row and in each column let the entries that are not $0$ be $1$ and $-1$ in turn, beginning and ending with $1$. For the sizes $1, 2, 3, 4, 5$ there are $1, 2, 7, 42, 429$ such tables.

Now take a box with sides of length $2n$, and pile cubes in one corner of it, so that no cube has a hole behind it or below it. Let the pile look the same from all three directions, also in the mirror, and let the empty part of the box have the same form as the pile. For $n = 1, 2, 3, 4, 5$ there are $1, 2, 7, 42, 429$ such piles.

It has been known since the 1990s that there are always as many piles as tables. Both are given by the same product of factorials. The proofs are long, and they go by calculation. *Nobody knows which pile belongs to which table.* People have looked for a matching for more than thirty years.

And the queens? Nobody knows a formula for the number of ways on a board with $n$ columns. For $27$ queens it was calculated in 2016, by special machines that worked for more than a year: $234\,907\,967\,154\,122\,528$. No larger board has been finished.

:::answer 3
**What does it mean to count?** Answer once more. What does one lose when a matching becomes a number, and what does one gain?
:::

:::ours
**Our answer.** To count means to match. Usually one matches with the numbers $1, 2, 3, \dots$, but one can also match things with each other, and then one knows more than a number: one knows who belongs to whom.

Matchings can be calculated with. If the same is taken away from both sides, a walk gives a matching of the rest, as long as what is taken away is finite. If things have signs, one pairs plus with minus, and only those left over count. In this way a whole crowd of sums shrinks to one staircase, and a formula into which one puts $-1$ tells about mirrors.

What nobody can look at, one can still count on average. For this each thing must have the same weight, and chance takes care of that. The answer is right on average, and a single one can be badly wrong.

And two things can be equally many without a fair reason. The number does not say so. Only whoever looks for the matching finds out that somebody has to choose.
:::

:::found
- Why there are as many sums of odd numbers as of different ones, and who belongs to whom
- Subtraction without numbers, and why it fails for infinite sets
- A rule that strikes out nearly everything, and the one that is left
- A way to calculate the number of all sums for $100$ by hand
- One formula that counts words, mirror words and closed sets of lamps
- A count by diving, and a count to a thousand on ten fingers
- A proof that some equal numbers have no fair matching
:::
