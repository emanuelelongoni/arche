---
title: Two hands, one form
question: When does a wish have only one answer?
design: uniqueness
needs: sets and maps, whole numbers, continuous functions, chances, how to follow a proof
colour: #9a3412
form: chapters
---
# Two hands, one form
@ Two people have filled in different parts of a form. What can the whole be?

Ada and Ben plan a trip. Ada knows only one thing about it: the way home is the way there, backwards. Ben knows only that they will go by the harbour first. Each of them writes down a form, and leaves a letter wherever something is open.
$$\text{trip}(x,\ \text{back}(x))$$
is Ada's form, and Ben's is
$$\text{trip}(\text{via}(\text{harbour}, y),\ z) .$$
In the first place of a trip stands the way there, in the second the way home. A letter may be filled in with anything, also with something that has letters itself. But the same letter must be filled in the same way each time.

:::try trip
Find a form that comes from both forms by filling in. Leave as much open as you can.
+++ A hint
What does Ben say about Ada's $x$?
+++ Another hint
Now $x$ is known in part. Then so is $\text{back}(x)$. What does this say about $z$?
+++ Ours
In the first place stand $x$ and $\text{via}(\text{harbour}, y)$. So $x$ must be $\text{via}(\text{harbour}, y)$. In the second place stand $\text{back}(x)$ and $z$. So $z$ must be $\text{back}(\text{via}(\text{harbour}, y))$. This gives
$$\text{trip}(x,\ \text{back}(x)) \quad\text{with}\quad x = \text{via}(\text{harbour}, y) ,$$
and $y$ is still open.
:::

There are many trips that both would accept. One can write "castle" for $y$, or "via the bridge to the castle". But all of them come from this one form by filling in what is open. Nothing in it is decided that Ada and Ben have not decided, and nothing they have decided is missing.

:::answer 0
**When does a wish have only one answer?** Ada and Ben have one wish together: a trip that suits them both. Many trips do. In what sense is there still only one answer? Write down a first thought.
:::

Let us fix the rules. A *form* is a letter, or a name with a fixed number of places in which there are forms again. "Harbour" is a name without places. *Filling in* means that each letter is replaced by a form, the same one wherever the letter stands. Letters have no meaning of their own, so two forms of different people never share one.

:::try clash
Which of these pairs have a common filling? As always, $x$, $y$ and $z$ are letters.
1. $\text{trip}(x, x)$ and $\text{trip}(\text{harbour}, \text{castle})$
2. $\text{trip}(x, \text{back}(x))$ and $\text{trip}(y, y)$
3. $\text{trip}(x, y)$ and $\text{trip}(z, \text{back}(z))$
+++ A hint
In the second pair, $y$ must be $x$ and also $\text{back}(x)$. Count the names in both.
+++ Ours
Only the third. There, every trip of the second form is one of the first.

In the first pair $x$ would have to be the harbour and the castle at once. In the second pair $x$ and $\text{back}(x)$ would have to become the same form. But whatever one puts for $x$, the second has one name more than the first.
:::

So there are two ways to fail: two different names in the same place, or a letter that would have to contain itself. And there is no third one.

:::law The most open form
If two forms have a common filling at all, then there is a common filling from which all the others come by filling in. It is called the *most open* one.
:::

The reason is a procedure. Write the two forms on top of each other and go through them from the left. As long as the same names stand in the same places, nothing has to be done. Stop at the first place where they differ. If two different names stand there, there is no solution. If a letter stands there, say $x$, and on the other side the form $t$, then *every* common filling has to give $x$ and $t$ the same value. If $x$ occurs in $t$, this is impossible, as for $x$ and $\text{back}(x)$. Otherwise write $t$ for $x$ everywhere, in both forms, and begin again.

This comes to an end, since each time a letter disappears. And nobody has made a choice on the way. Each step was forced on every solution. So each solution is a filling of what stands there at the end.

:::piece forms
:::

*Go step by step.* Try all four pairs. Before each step say what will be filled in.

John Alan Robinson published [a procedure of this kind](https://en.wikipedia.org/wiki/Unification_%28computer_science%29) in 1965, for machines that look for proofs. Many programming languages use it all the time. The programmer leaves out of which kind each thing is. The machine writes letters in these places, each line of the program says something about them, and the machine fills in the most open form that suits all the lines.

:::try growth
Lay $\text{row}(x_2, x_3, x_4)$ and $\text{row}(\text{pair}(x_1, x_1), \text{pair}(x_2, x_2), \text{pair}(x_3, x_3))$ on each other. Here the letters with the same number are the same. How often does $x_1$ occur in the most open common form? And what if the row is longer?
+++ A hint
How often does $x_1$ occur in $x_2$, in $x_3$ and in $x_4$?
+++ Ours
In $x_2$ it occurs $2$ times, in $x_3$ twice as often, so $4$ times, and in $x_4$ it occurs $8$ times. Together this is $14$.

With $n$ places it is $2 + 4 + \dots + 2^n = 2^{n+1} - 2$. For $n = 40$ one could not write down the answer, though the question fits on one page. A machine writes each part only once and points to it.
:::

:::try only-names
Let $s$ and $t$ both be most open common forms of the same two forms. How can they differ?
+++ A hint
$t$ comes from $s$ by filling in, and $s$ comes from $t$. Which of the two has more names in it?
+++ Another hint
If one puts something else than a letter for a letter, the number of names grows.
+++ Ours
Filling in never makes the number of names smaller. Since it goes from $s$ to $t$ and back, the number stays the same. So on the way from $s$ to $t$ each letter of $s$ is replaced by a letter. And different letters are replaced by different ones, since otherwise the way back could not separate them again. So $s$ and $t$ differ only in how the letters are called.
:::

Now let us look in the other direction. Two people bring finished forms, and we want to know what they have in common.

:::try ancestor
Look for a form from which both of these come by filling in, with as *little* open as possible:
$$\text{trip}(\text{harbour}, \text{back}(\text{harbour})) ,$$
$$\text{trip}(\text{castle}, \text{back}(\text{castle})) .$$
Show that for any two forms there is one that comes from all forms of this kind by filling in.
+++ A hint
Lay them on each other and write a letter where they differ. May one use the same letter twice?
+++ Another hint
If the same pair stands on top of each other in two places, use the same letter.
+++ Ours
In the example it is $\text{trip}(x, \text{back}(x))$. Ada's sentence has come out by itself.

In general go through both forms from the left. Where the same names stand, write this name. Where they differ, write a letter, and always the same letter for the same pair of different parts. Call the result $m$. Both forms come from $m$.

Let $g$ be another form from which both come. Each letter of $g$ stands at certain places. At each of them the first form has the same part $a$, and the second the same part $b$. So in $m$ there stands the same thing at all these places, namely what the procedure makes from $a$ and $b$. Where $g$ has a name, both forms have it, and so does $m$. So $m$ comes from $g$ by filling in.
:::

# There and back
@ Why can there not be two best answers that are really different?

The same thought stood behind the forms twice. Let us take away the forms and see what is left of it.

There is a wish, and there are *things that fulfil it*. And there are *ways* from one thing to another. For the forms a way from $s$ to $t$ was to fill in $s$ so that it becomes $t$. Ways can be joined, and for each thing there is the way that does nothing. We demand nothing else. Call a thing $B$ that fulfils the wish *best* if there is *exactly one* way from $B$ to each thing that fulfils it.

:::law There and back
Let $B$ and $C$ both be best for the same wish. Then there is exactly one way from $B$ to $C$ and exactly one way from $C$ to $B$, and each of them undoes the other.
:::

Look at the way from $B$ to $C$ and back to $B$. It is a way from $B$ to $B$. Doing nothing is another one. But $B$ also fulfils the wish, so there is *exactly one* way from $B$ to $B$. So going there and back is doing nothing. For $C$ it is the same. This is the whole proof, and [it holds wherever one can go along arrows](A:cat.quotients.initial-iso).

So "best" does not mean "better than the others, as far as we know". If somebody else finds a best thing tomorrow, it is ours, with other names, and there is no doubt which part of theirs belongs to which part of ours.

But one has to be careful with the word. It sounds as if the shortest or the largest were meant.

:::try shortest
We look for words in which both $abc$ and $cab$ stand as a piece. A way leads from a word to each word in which it stands as a piece. What is the shortest word of this kind? Is it best? Is there a best one?
+++ A hint
Write down two words in which both pieces overlap.
+++ Ours
The shortest is $cabc$. But $abcab$ also contains both, and $cabc$ does not stand in it. So the shortest is not best.

There is no best one. It would have to stand in $cabc$ and also in $abcab$. Each piece of $cabc$ that contains both is $cabc$ itself.
:::

"The shortest" speaks only about lengths. "Best" says something about *each* other solution: that it comes from this one.

:::try rulers
Two rods are $24$ and $36$ long. A ruler fits if both rods are a whole number of times as long as it. Now a way leads from $a$ to $b$ if $b$ is a whole number of times as long as $a$, and we look for a ruler *to* which there is exactly one way from each fitting ruler. Which one is it? What if the shop has only rulers of the lengths $1, 2, 3, 4, 6$ and $8$?
+++ A hint
Is the longest one good enough in the shop?
+++ Ours
It is the ruler of length $12$. The fitting whole lengths are $1, 2, 3, 4, 6, 12$, and each divides $12$. Also if other lengths are allowed: a ruler $a$ that goes into $36$ and into $24$ goes into the difference $12$.

In the shop $1, 2, 3, 4$ and $6$ fit. The longest is $6$, but $4$ does not go into $6$. So the longest one is not best, and no other one is, since $6$ would have to go into it.
:::

All the arrows are turned round here, and the proof is the same. The form that two finished forms have in common was best in this sense.

The words "exactly one" are two demands. What happens if one drops a half?

:::try spare
The wish is: a set with one marked point. A way is a map that sends the marked point to the marked point. Which set is best? Which sets have *at least one* way to each other one? Which ones have *at most one*?
+++ A hint
From a set with two points, where can the second one go?
+++ Ours
Best is the set that consists only of the marked point. It can go only to the marked point.

*At least one* way leads from every marked set to every other one: send everything to the marked point. So this demand alone says nothing at all.

*At most one* way to each other set: only the marked point alone has this property. If there is a second point, it can go to either point of a set with two points.
:::

"At least one way" says that nothing is decided too early. "At most one way" says that nothing superfluous is carried along.

Best things can often be built by sticking together what the wish wants to have equal.

:::try equal
Let $X = \{1, 2, 3, 4, 5, 6\}$. We wish for a map $f$ from $X$ to any set with $f(1) = f(4)$, $f(4) = f(5)$ and $f(2) = f(3)$. A way from $f$ to $g$ is a map $k$ from the one set to the other, with $k(f(x)) = g(x)$ for all $x$. Find a best $f$.
+++ A hint
Which numbers must land in the same place? Separate all others.
+++ Another hint
What about points of the set that are not hit?
+++ Ours
Let $f$ go to the three heaps $\{1, 4, 5\}$, $\{2, 3\}$ and $\{6\}$, each number to its heap. If $g$ fulfils the wish, it has one value on each heap. So $k$ has to send the heap to this value, and this is possible. There is exactly one way.

A fourth point that is not hit would be superfluous. $k$ could do with it what it likes.
:::

:::try after
First fulfil in the best way the wish that $f(1) = f(4)$. Then take the result and fulfil in the best way the wish that $2$ and $3$ come to the same place. Show that the two steps together are best for both wishes, whatever the two wishes are. What follows for the order?
+++ A hint
Let $g$ fulfil both. It fulfils the first. So there is exactly one way from the first result to $g$.
+++ Ours
Let $q : X \to Q$ be best for the first wish, and $r : Q \to R$ best for the demand that $r(q(2)) = r(q(3))$. Let $g$ fulfil both wishes. Then there is exactly one $k$ with $k \circ q = g$. This $k$ fulfils the second demand, since $k(q(2)) = g(2) = g(3) = k(q(3))$. So there is exactly one $l$ with $l \circ r = k$. Hence $l \circ r \circ q = g$. And if $l'$ does the same, then $l' \circ r$ is a $k$ too, so $l' \circ r = k$ and $l' = l$.

In the other order one also gets a best thing for both wishes. So both results are the same, up to exactly one way there and back.
:::

We never looked at heaps here. That is why it is true for the forms too: three people can lay their forms on each other in any order.

:::read R:dev.cat.universal.initial.write-it-once | Where is the best solution simply the first one?
:::

# One table from two lists
@ What does one get if one puts two lists together?

On one list stands who lives in which town. On another one stands which club there is in which town.

| Who | Town |
|---|---|
| Ada | Bern |
| Ben | Bern |
| Cleo | Rome |

| Club | Town |
|---|---|
| chess | Bern |
| choir | Bern |
| rowing | Rome |
| football | Oslo |

Who could go to which club without travelling? One writes a row for each person and each club that belong to the same town: Ada and chess, Ada and choir, Ben and chess, Ben and choir, Cleo and rowing. Every office does this, every shop and every library, many times a second. It is called *joining* two lists.

:::piece lists
:::

*Press a person or a club to move them to the next town.* How many rows can there be at most? How few?

:::try rows
There are $n$ people and $m$ clubs in $k$ towns. How many rows has the joined list? How large and how small can it be?
+++ A hint
Count town by town.
+++ Ours
If $a_t$ people and $b_t$ clubs are in the town $t$, there are $\sum_t a_t b_t$ rows. At most it is $n m$, when all are in the same town. At least it is $0$ if there are two towns or more, and with a single town it is always $nm$.
:::

So putting together can make much out of little, or nothing at all. What is it that makes the joined list the *right* one? Let us write $t(a)$ for the town of a person and $t(b)$ for the town of a club. A row of the joined list tells a person $p$ and a club $q$ with $t(p) = t(q)$.

:::law The joined list
Let $S$ be any set, and let each $s$ in $S$ name a person $p(s)$ and a club $q(s)$ with the same town. Then there is exactly one map from $S$ to the rows of the joined list that keeps what $s$ has named.
:::

Nothing is hidden here: $s$ must go to the row with $p(s)$ and $q(s)$. There is such a row, and only one. $S$ may be a list of evenings, each with a guest and a club, or a list of letters. So the joined list is best for its wish, and there is only one. It is [a product over the towns](A:cat.product-examples.slice).

:::try itself
Join the list of $n$ people with itself: who lives in the same town as whom? Each person is also joined with themselves. Show that for $k$ towns there are at least $\frac{n^2}k$ rows.
+++ A hint
There are $\sum a_t^2$ rows, and $\sum a_t = n$.
+++ Another hint
The sum of the squares $\left(a_t - \frac nk\right)^2$ is not negative.
+++ Ours
$$0 \le \sum_t \left(a_t - \frac nk\right)^2 = \sum_t a_t^2 - 2\,\frac nk\, n + k\,\frac{n^2}{k^2} = \sum_t a_t^2 - \frac{n^2}k .$$
So two people chosen at random, where one may choose the same one twice, live in the same town with a chance of at least $\frac1k$, however the people are spread.
:::

Now the other way round. Somebody has one long list and cuts it into two, to save space. Later the lists are joined again. Does one get the old list back?

:::try split
A school has a list with three columns: teacher, subject, book. Somebody makes from it a list of teachers and subjects, and a list of subjects and books. When does joining them give back the old list? Find the smallest list for which it does not.
+++ A hint
Each old row comes back. Which rows come in addition?
+++ Ours
Each old row comes back. In addition there come all rows with a teacher and a book for the same subject that had never stood in one row.

So nothing goes wrong exactly if for each subject *every* teacher of the subject is listed with *every* book of the subject. The smallest bad list has two rows: Ada teaches physics with the red book, and Ben teaches physics with the blue one. After joining there are four rows, and Ada has got the blue book as well.
:::

It is remarkable that one knows *less* although there are *more* rows. Nobody can tell any more which of the four were true.

:::try chain
Each club also has a street, and on a third list stands which tram runs through which street. So people and clubs can share a town, and clubs and trams can share a street. Show that it does not matter which two lists one joins first. Do not look at rows. Use only the law.
+++ A hint
What does a set $S$ with a map to each of the two results name?
+++ Another hint
Look at the sets $S$ in which each $s$ names a person, a club and a tram, so that both conditions hold.
+++ Ours
Let $J$ be the joined list of people and clubs, and $K$ the joined list of $J$ and the trams over the streets. To give a map from $S$ to $K$ is to give a map to $J$ and one to the trams with the same street. To give a map to $J$ is to give a person and a club with the same town. So maps from $S$ to $K$ are the same as choices of a person, a club and a tram for each $s$ with both conditions, each in exactly one way.

In the other order the same comes out. So both results are best for the same wish, and there is exactly one way there and back between them that keeps person, club and tram.
:::

This is useful, since a machine may choose the order that takes the least time. It can be sure of the result before it has seen a single row.

:::answer 1
**When does a wish have only one answer?** You have seen forms, words, rulers, heaps and lists. What had the good wishes in common, and what was missing where there was no best answer?
:::

:::read R:dev.cat.products.comparison.known-by-arrows | What does a product know of its factors?
:::

# Halves and halves
@ How little must one demand of an average so that it cannot be another one?

Somebody has measured the temperature for a whole day, without a gap. What was the average? There are infinitely many values, and one cannot add them up. But one can say how an average should behave.

Let $f$ be a continuous function on the stretch from $0$ to $1$. Its left half and its right half are functions on the whole stretch again, if one looks at them with a magnifying glass:
$$f_0(x) = f\left(\tfrac x2\right), \qquad f_1(x) = f\left(\tfrac{x + 1}2\right) .$$

We wish for a number $I(f)$ for each continuous $f$, with three demands.

- *Constant.* If $f$ has everywhere the value $c$, then $I(f) = c$.
- *Order.* If $f(x) \le g(x)$ everywhere, then $I(f) \le I(g)$.
- *Halves.* $I(f) = \frac{I(f_0) + I(f_1)}2$.

The third demand does not say what the average of a half is. It only says how the whole depends on the halves. It sounds as if one were going round in a circle.

:::try one-number
Show that at most one $I$ fulfils the three demands.
+++ A hint
Use the third demand several times, until the pieces are short.
+++ Another hint
On a piece $f$ lies between its smallest value $m$ and its largest value $M$. What do the first two demands say?
+++ Ours
After $n$ steps $I(f)$ is the average of $2^n$ numbers $I(g)$, where $g$ runs through the pieces of $f$ of length $2^{-n}$, each looked at with the magnifying glass. By the first two demands $I(g)$ lies between the smallest and the largest value of $f$ on this piece. So $I(f)$ lies between the average of the smallest values and the average of the largest ones.

If the pieces are short enough, the largest and the smallest value differ on each piece by less than any given $\varepsilon > 0$. This holds because $f$ is continuous on the stretch with both its ends. So two such $I$ differ by less than $\varepsilon$, for each $\varepsilon$.
:::

And there is one. It is the integral $\int_0^1 f(x)\,dx$. But the demand for halves is arbitrary. Perhaps the night should count for less than the day. Choose a number $p$ between $0$ and $1$ and demand instead
$$I(f) = (1 - p)\, I(f_0) + p\, I(f_1) .$$

:::law One average for each weight
For each $p$ from $0$ to $1$ there is exactly one $I$ with the demands *constant*, *order* and $I(f) = (1 - p) I(f_0) + p I(f_1)$.
:::

That there is at most one is seen as before. A piece now has the weight that it gets in $n$ steps, a factor $1 - p$ for each turn to the left and a factor $p$ for each turn to the right, and all the weights together are $1$.

:::try built
Show that there is one.
+++ A hint
Let $L_n$ be the weighted average of the smallest values on the pieces after $n$ steps, and $U_n$ that of the largest ones. How do they move?
+++ Ours
If one divides a piece, the smallest values on both parts are at least as large as before. So $L_n$ never falls, $U_n$ never rises, and $L_n \le U_n$. For large $n$ they differ by less than any $\varepsilon > 0$. So they come to the same number. Call it $I(f)$.

For a constant $c$ all $L_n$ are $c$. If $f \le g$, then $L_n(f) \le L_n(g)$ for all $n$. And $L_{n+1}(f) = (1 - p) L_n(f_0) + p L_n(f_1)$, since the first step divides the stretch into its halves. In the limit this gives the third demand.
:::

:::piece weights
:::

*Move $p$, and go deeper step by step.* The darker a piece, the more it weighs. The average is caught between two numbers.

For $p = \frac12$ all the pieces weigh the same. For other values between $0$ and $1$ the weight gathers in a dust that lies everywhere, but very unevenly.

Now we have a thing of which we know only what it is supposed to do. And this is enough to calculate with it. To prove that two things are equal, one shows that they fulfil the same wish.

:::try thirds
Let $I$ be the average with $p = \frac12$. Cut the stretch into *three* equal parts instead. Show that $I(f)$ is the average of the three values that $I$ gives to the thirds.
+++ A hint
Let $J(f)$ be the average of these three values. Does $J$ fulfil the three demands?
+++ Another hint
For the third demand, cut each third into halves, and each half into thirds.
+++ Ours
$J$ gives $c$ for a constant $c$, and it respects the order. For the third demand look at the six sixths of the stretch. $\frac{J(f_0) + J(f_1)}2$ is the average of $I$ over the thirds of the two halves. These are the six sixths. And $J(f)$ is the average of $I$ over the thirds, and by the demand for halves it is the average over the halves of the thirds. These are the same six sixths. So $J$ fulfils the three demands. But only $I$ does. So $J = I$.
:::

Look again at what happened. Nobody has calculated an integral, and no $\varepsilon$ occurred. The work was done once, when we showed that there is only one.

:::try sums
Show that $I(f + g) = I(f) + I(g)$ for each $p$.
+++ A hint
Let $D(f, g) = I(f + g) - I(f) - I(g)$. What does the third demand say about $D$?
+++ Another hint
How large can $D$ be if $f$ varies by at most $u$ and $g$ by at most $v$?
+++ Ours
$D(f, g) = (1 - p) D(f_0, g_0) + p D(f_1, g_1)$, since $(f + g)_0 = f_0 + g_0$. If $f$ lies between $m$ and $m + u$ and $g$ between $l$ and $l + v$, then $I(f + g)$ and $I(f) + I(g)$ both lie between $m + l$ and $m + l + u + v$. So $|D(f, g)| \le u + v$. After $n$ steps $D(f, g)$ is a weighted average of values $D$ on short pieces, and there $u$ and $v$ are as small as one likes. So $D(f, g) = 0$.
:::

In the same way $I(c f) = c I(f)$ for every number $c$. For $c \ge 0$ one sees at once that $f \mapsto I(cf)$ and $cI$ behave in the same way, and for $c = -1$ it follows from $I(f) + I(-f) = I(0) = 0$.

:::try squares
Calculate $I(x)$ and $I(x^2)$ for each $p$, only from the demands. What comes out for $p = \frac12$?
+++ A hint
If $f(x) = x$, then $f_0(x) = \frac x2$ and $f_1(x) = \frac x2 + \frac12$.
+++ Ours
Let $a = I(x)$. Then $a = (1 - p)\frac a2 + p\left(\frac a2 + \frac12\right) = \frac a2 + \frac p2$, so $a = p$.

Let $b = I(x^2)$. The halves are $\frac{x^2}4$ and $\frac{x^2}4 + \frac x2 + \frac14$. So
$$b = \frac b4 + p\left(\frac p2 + \frac14\right), \qquad b = \frac{2p^2 + p}3 .$$
For $p = \frac12$ this is $\frac12$ and $\frac13$, as one knows it from school. No antiderivative was needed.
:::

Tom Leinster has shown [in the same spirit](https://arxiv.org/abs/2011.00412) that a few words of this kind determine not only the integral, but also the functions that have one. One begins with a constant and with "put two halves side by side", and looks for the best thing with both.

# A strip of paper
@ How can a sentence that speaks of itself have exactly one solution?

Take a strip of paper. Put the right end on the left end and fold. Do it again, always the right end over to the left. After a few times open it up. There are creases in it, and some go down like a valley, others up like a roof.

:::try three-folds
Fold three times. Write down the creases from left to right, $D$ for down and $U$ for up. Hold the strip so that the first fold made a $D$.
+++ A hint
Really do it. A strip from the edge of a newspaper is enough.
+++ Ours
After one fold: $D$. After two: $D\,D\,U$. After three: $D\,D\,U\,D\,D\,U\,U$.
:::

After $n$ times there are $2^n$ layers, so $2^n - 1$ creases. Britney Gallivan folded a strip of tissue paper [twelve times](https://www.guinnessworldrecords.com/world-records/494571-most-times-to-fold-a-piece-of-paper) in 2002. It was more than a kilometre long. In it there were $4095$ creases. What is the order in them?

:::piece strip
:::

*Open the strip only as far as you like.* At a right angle it becomes a picture with corners. Fold again and again.

:::try odd-places
Look at the creases that the *last* fold has made. At which places do they stand, and what do they look like? And what do the others look like, if one leaves these out?
+++ A hint
Before the last fold there are $2^{n-1}$ layers. The fold goes through the middle of each.
+++ Another hint
Each second layer lies with its back upwards.
+++ Ours
The last fold puts one crease in the middle of each part between two old creases, and also in the first and the last part. So the new ones are at the places $1, 3, 5, \dots$ The layers lie alternately with the face up and with the back up. So opened up the new creases are alternately down and up: $D, U, D, U, \dots$ The first layer from the left end lies with its face up each time, since the left end is never moved. So it begins with $D$.

If one leaves the new ones out, one has the strip that was folded once less.
:::

At the odd places all strips agree, as far as they go. So they also agree at the even places, where the strip that was folded once less stands, and so on. A strip that is folded more often therefore begins with the creases of one that is folded less often. So there is one sequence without an end, $s_1, s_2, s_3, \dots$, of which each strip shows the beginning. And it fulfils two demands:
$$s_1, s_3, s_5, \dots = D, U, D, U, \dots \qquad\text{and}\qquad s_{2k} = s_k .$$
The second one says: at the even places stands the sequence itself.

:::law The sequence that stands in itself
There is exactly one sequence with these two demands. If $k = 2^a m$ with an odd $m$, then $s_k$ is $D$ if $m$ leaves the remainder $1$ on division by $4$, and $U$ if it leaves $3$.
:::

For one can halve $k$ until an odd number $m$ is left, and $s_k = s_m$. The letter at an odd place is known. And the sequence described in this way fulfils both demands.

:::try hundredth
What is the hundredth crease? And the one with the number $2048$?
+++ A hint
Halve as long as you can.
+++ Ours
$100 = 4 \cdot 25$, and $25$ leaves the remainder $1$. So it is $D$. And $2048 = 2^{11} \cdot 1$. So this is also $D$. It is the middle crease of a strip that was folded twelve times, so it comes from the very first fold.
:::

One would think that a sentence in which the unknown stands on both sides says too little. But here each place asks only about an *earlier* place. And the questions stop.

:::try which-equations
We look for sequences of $D$ and $U$ with the places $1, 2, 3, \dots$ How many solutions has each of these demands?
1. The sequence begins with $D$, and after it comes the sequence itself.
2. If one drops the first letter, the sequence itself remains.
3. $s_{2k} = s_k$ for all $k$.
4. If one exchanges $D$ and $U$ everywhere, the sequence does not change.
5. $s_1 = D$, and $s_{2k} = s_k$ and $s_{2k+1} \ne s_k$ for all $k \ge 1$.
+++ A hint
Which place asks which place?
+++ Ours
1. Exactly one: $s_1 = D$ and $s_{k+1} = s_k$, so all are $D$.
2. Exactly two: $s_k = s_{k+1}$, so all are the same, and the first one is free.
3. Infinitely many: at the odd places one can write what one likes, and all the others follow.
4. None.
5. Exactly one: each place is either the first or asks an earlier one. It begins with $D\,D\,U\,D\,U\,U\,D$.

There is exactly one whenever each place is given or asks a smaller place.
:::

Now there is a second description. Who folds the strip can also think from the outside to the inside. The first fold makes the middle crease. Then both halves lie on each other and are folded in the same way.

:::try mirror
Show that $s_{2^n + j} \ne s_{2^n - j}$ for $0 < j < 2^n$. What does this say about the two halves of the strip?
+++ A hint
Write $j = 2^a m$ with an odd $m$, and use the law.
+++ Ours
Let $j = 2^a m$ with an odd $m$. Since $j < 2^n$, we have $a < n$. And $2^n \pm j = 2^a(2^{n-a} \pm m)$, where the brackets are odd. If $n - a \ge 2$, the brackets leave the same remainders on division by $4$ as $m$ and $-m$, and one of these is $1$ and the other $3$. If $n - a = 1$, then $m < 2$, so $m = 1$, and the brackets are $3$ and $1$. In both cases the letters are different.

So the right half is the left half, read backwards and with $D$ and $U$ exchanged.
:::

So one has two descriptions of the strip, from the last fold and from the first. They sound quite different. But only one sequence fulfils the first, and the other belongs to it too.

:::try how-far
Open each crease to a right angle. All parts have the length $1$. How far is the end from the beginning after $n$ folds?
+++ A hint
Take the middle crease as the centre. What does the mirror say about the two halves?
+++ Another hint
Walk from the centre to both ends at the same time.
+++ Ours
Walk from the middle crease to the two ends. Going to the left end, one reads the left half backwards, and from this side a turn to the left is a turn to the right. By the last task one therefore meets the same turns on both walks. So both halves are the same figure, and they only begin in different directions, at a right angle to each other. So the two ends have the same distance $d_{n-1}$ from the centre, and there is a right angle between the two lines. Hence $d_n^2 = 2 d_{n-1}^2$ and $d_0 = 1$. So $d_n = \sqrt{2^n}$.

After twelve folds the way has $4096$ parts, and the end is $64$ away from the beginning.
:::

:::answer 2
**When does a wish have only one answer?** The average and the strip were described by what they do with themselves. Why was this enough in both cases? When is it not enough?
:::

# Two tossers
@ Two people toss coins without end. Can they get the same thing?

Take the points $1, 2, 3, \dots$ without end. For each two of them toss a coin. If it shows heads, join them with a line. This makes a network with infinitely many points. Somewhere else somebody does the same. Their coins know nothing of ours.

With a thousand points, two such networks hardly ever look alike. With infinitely many points one would expect it even less.

We look at the wishes that a network can fulfil. A *wish* consists of finitely many points to which one wants to be joined, and finitely many other points to which one does not want to be joined. Another point *fulfils* it if it is joined to all of the first and to none of the second.

:::try chances
Show that with chance $1$ every wish is fulfilled by some point.
+++ A hint
The wish has $k$ points. With which chance does a new point fulfil it? And with which chance does none of the first $N$ new points do so?
+++ Another hint
How many wishes are there?
+++ Ours
A point that does not occur in the wish fulfils it with the chance $2^{-k}$, independently of the others. So $N$ points all fail with the chance $(1 - 2^{-k})^N$, and this becomes as small as one likes. So the chance that all points fail is $0$.

There are as many wishes as there are pairs of finite sets of numbers. They can be listed one after another. If the first is not fulfilled with chance $0$, the second with chance $0$ and so on, then the chance that some wish is not fulfilled is also $0$.
:::

So both networks are as good as certain to fulfil every wish. But the coins fell quite differently. Does it follow from this one property that they are the same?

:::law Only one network
Let $G$ and $H$ be two networks whose points can be listed as $1, 2, 3, \dots$ without end, and let every wish be fulfilled in each of them. Then there is a matching of the points of $G$ with the points of $H$ under which lines correspond to lines, and missing lines to missing lines.
:::

Build the matching in pairs. Suppose that finitely many points are matched already. Take the first point $g$ of $G$ that has no partner. It is joined to some of the matched points and not to the others. Make a wish in $H$ out of this: joined to the partners of the first, and not to the partners of the others. Some point $h$ fulfils it. Give it to $g$. Then take the first point of $H$ without a partner, and look for a partner in $G$ in the same way. Go back and forth like this. On each side each point gets its turn.

:::piece twins
:::

*Go back and forth.* On the left and on the right stand networks that were tossed, and the coins had nothing to do with each other.

Paul Erdős and Alfréd Rényi found [this network](https://en.wikipedia.org/wiki/Rado_graph) in 1963. One can also build it without coins. Wilhelm Ackermann had already done so in 1937, when he thought about sets.

:::try digits
Write the numbers $0, 1, 2, \dots$ in binary. Join $a < b$ if the digit of $b$ with the value $2^a$ is a $1$. Show that every wish is fulfilled.
+++ A hint
Write a number with the digits that you need. How can it be made large enough?
+++ Ours
Let it be joined to the numbers in $U$ and not to those in $W$. Choose $M$ larger than all of them, and take
$$b = 2^M + \sum_{u \in U} 2^u .$$
Then $b \ge 2^M > M$, so $b$ is larger than all numbers in $U$ and $W$. Its digit with the value $2^u$ is $1$ for $u$ in $U$, and its digit with the value $2^w$ is $0$ for $w$ in $W$.
:::

So whoever tosses coins without end gets, with chance $1$, [the same network](A:logic.models.random-graph) as somebody who counts in binary. Chance has made something that leaves chance no room.

:::try spoil
Somebody rubs out finitely many points, with all their lines. Somebody else changes finitely many lines. Show that it is still the same network.
+++ A hint
One point that fulfils a wish is enough. But how many are there?
+++ Ours
Each wish is fulfilled by infinitely many points. For if there were only finitely many, one could add them to the points to which one does not want to be joined. The new wish would also be fulfilled, by a new point, and this one would fulfil the old wish.

So if finitely many points are missing, each wish still has others that fulfil it. If finitely many lines are changed, take a fulfilling point that is at the end of none of the changed lines. By the law it is the same network.
:::

:::try everybody
Show that every network with finitely many points, or with points $1, 2, 3, \dots$, is contained in it: one can choose points of the large network between which just the lines of the small one run.
+++ A hint
You need only the first half of back and forth.
+++ Ours
Choose points for $1, 2, 3, \dots$ one after another. The next one has to be joined to some of those chosen already and not to the others. This is a wish. Here one only goes forth.
:::

:::try two-colours
Each point of the network is painted red or blue. Show that the red points alone or the blue points alone, with the lines between them, form the same network again.
+++ A hint
If this is false, then there is a wish among the red points that no red point fulfils, and one among the blue points that no blue point fulfils.
+++ Ours
If among the red points every wish is fulfilled by a red point, and there are red points, then there are infinitely many of them, and by the law they form the same network. The same holds for blue.

Suppose that both fail. Then there is a wish about red points that no red point fulfils, and a wish about blue points that no blue point fulfils. If there are no points of one colour, take the empty wish for it. Put both wishes together. Some point fulfils both. It is red or blue. This is a contradiction.
:::

So is this network the best answer to a wish? Here the word gets a crack.

:::try swap
Show that for any two points $a$ and $b$ of the network there is a matching of the network with itself that sends $a$ to $b$. How many matchings with itself are there at least?
+++ A hint
With which pair may one begin to go back and forth?
+++ Ours
Begin with the pair $a$, $b$ and go back and forth. One pair alone breaks no rule, so this is possible. Since $a$ can go to each point, there are infinitely many matchings.

In fact there are at least as many as there are sequences of heads and tails. Each time one looks for a partner, there are infinitely many candidates, and one can choose between two of them. Different choices give different matchings.
:::

Here the chain breaks. For the best form, for the joined list and for the average there was exactly *one* way from one answer to the other. One could say: *this* letter of yours is *that* letter of mine. Of the tossed network one only knows that it is the same. If somebody asks which point of yours is my point $1$, there is no answer, or every one is right.

So "there is only one" can mean two things. It can mean that any two can be matched. Or it can mean that they can be matched in just one way. There and back gives the second. Back and forth gives only the first.

# The wish is the answer
@ What can one do if nothing fulfils the wish?

"Exactly one" may also fail because there is none. Then uniqueness does not help. It only says: *if* there is a best one.

:::try no-common
Calculate with $0, 1$ modulo $2$, or with $0, 1, 2$ modulo $3$. In both one can add, subtract and multiply, and divide by everything except $0$. We look for a third such system $K$, with a map to each of the two that keeps sums, products and $1$. Show that there is none.
+++ A hint
What is $1 + 1$ in $K$? It is sent to $0$ on the one side.
+++ Ours
A map of this kind sends only $0$ to $0$: if $a \neq 0$, there is an $a'$ with $a a' = 1$, and the values of $a$ and $a'$ have the product $1$, so the value of $a$ is not $0$. Now $1 + 1$ goes to $0$ modulo $2$. So $1 + 1 = 0$ in $K$. Then the map to the other side gives $1 + 1 = 0$ modulo $3$, which is false.

So there cannot be a best such $K$ either, since there is none at all.
:::

With lists it is more hidden. Here it can happen that everything fits in pairs, and yet there is no whole.

:::try round-table
Some people sit round a table. Each has a card, red or black, that nobody else sees. For each two neighbours there is a note. On it stands "the same colour" or "different colours". When can all the notes be true? Find three notes of which each two can be true together, but not all three.
+++ A hint
Go once round the table and count the changes of colour.
+++ Ours
If one goes round once, one comes back to the first colour. So the number of notes with "different" must be even. And if it is even, one can choose the first card and go round.

For three people let there be one note with "different" and two with "the same". Any two can be fulfilled, all three cannot. With "different" three times it is the same.
:::

Written as lists, each note is a list with two rows. Each two of them can be joined, and no row gets lost. But if one joins all three, the list is empty. If the lists form a chain and neighbours fit together, this cannot happen. It takes a circle.

What can one do if the best answer is missing? One can make a larger world in which it exists. And one does not have to look far. *One takes the wish itself as the answer.*

Let $P$ be a set with an order, for instance tasks of which some must be done before others, or numbers. For some parts of $P$ there is perhaps no smallest element above all of them. Call a part $D$ of $P$ *closed downwards* if with $x$ it also contains everything below $x$. For each $p$ let $D_p$ be the part of all $x \le p$. So each $p$ has become a part, and $p \le q$ exactly if $D_p$ lies in $D_q$. But now there are new things as well. For any parts that are closed downwards, all together are again one, and it is the smallest one that contains them all.

:::try mended
Let $L$ be an ordered set in which every part has a smallest element above it, its *top*. Let $f : P \to L$ keep the order. Show that there is exactly one map $F$ from the parts of $P$ that are closed downwards to $L$ that sends $D_p$ to $f(p)$ and respects tops: if one puts any number of parts together, the value is the top of their values.
+++ A hint
Each $D$ is put together from the parts $D_p$ with $p$ in $D$.
+++ Ours
$D$ is all the $D_p$ with $p$ in $D$ together. So $F(D)$ must be the top of all $f(p)$ with $p$ in $D$. So there is at most one.

Define $F$ in this way. Then $F(D_p) = f(p)$, since $f(p)$ is the largest of all $f(x)$ with $x \le p$. And if $D$ is put together from parts $D_i$, then something lies above all $f(p)$ with $p$ in $D$ exactly if it lies above all $F(D_i)$. So the tops are the same.
:::

So the parts that are closed downwards are the best way to give tops to an ordered set. A wish "above all these" has simply been made a thing, and nothing has been added beyond that. The best one is unique again, in exactly one way.

And now look back at Ada and Ben. There was one wish that failed for a strange reason: $x$ and $\text{back}(x)$ were to be equal.

:::try endless
Allow forms that go on without an end. They have a name at the top, below it the forms in its places, and so on for each depth. Show that there is exactly one form $x$ with $x = \text{back}(x)$. Is there exactly one $x$ with $x = \text{pair}(\text{pair}(x, x), x)$?
+++ A hint
What stands at the top of $x$? What stands one step below?
+++ Another hint
Show that what stands at the depth $n$ depends only on what stands higher up.
+++ Ours
At the top of $x$ stands $\text{back}$, since it stands at the top of $\text{back}(x)$. And what stands in $x$ at the depth $n + 1$ is what stands in $x$ at the depth $n$. So $\text{back}$ stands at each depth, and $x = \text{back}(\text{back}(\text{back}(\dots)))$. This one is a solution.

For the second one: at the top stands $\text{pair}$. At each place deeper down stands what stands in $x$ at a place one or two steps higher. So the solution is again fixed from the top down, and there is exactly one. It is the form that branches in pairs at each place. By the way this one is also the only solution of $x = \text{pair}(x, x)$.
:::

It is the strip of paper again. The place at the depth $n$ asks a place further up, and the questions stop. A wish that no finite form fulfils has exactly one answer among the endless ones.

# Your turn
@ What else has only one answer?

Four problems, each with a hint and with our way. They can be done in any order.

:::try other-cut
Somebody does not cut the day into halves. They cut at the place $c$, with $0 < c < 1$, and demand
$$I(f) = c\, I(\text{left part}) + (1 - c)\, I(\text{right part}) ,$$
where each part is stretched to the whole length again. The demands *constant* and *order* remain. Show that for each $c$ there is exactly one such $I$, and that it is always the same one.
+++ A hint
How long is the longest piece after $n$ steps?
+++ Another hint
You know one $I$ that fulfils the demand for every $c$.
+++ Ours
After $n$ steps the longest piece has the length $\max(c, 1 - c)^n$, and this becomes as small as one likes. So the proof that there is at most one works as before.

And the integral fulfils the demand: $\int_0^1 f = \int_0^c f + \int_c^1 f$, and if a part of the length $c$ is stretched to the length $1$, its integral is divided by $c$. So for each $c$ it is the integral. All these people have described the same thing.
:::

:::try bold
You have the part $t$ of a fortune and need the whole, $1$. In a game you win your stake with the chance $w$ and lose it with the chance $1 - w$, where $0 < w < 1$. You play boldly: you always stake all you have, or only as much as you need to reach $1$. Let $Q(t)$ be the chance to reach $1$. Show that
$$Q(t) = w\, Q(2t) \ \text{ for } t \le \tfrac12, \qquad Q(t) = w + (1 - w)\, Q(2t - 1) \ \text{ for } t \ge \tfrac12 ,$$
with $Q(0) = 0$ and $Q(1) = 1$. Show that only one function with values between $0$ and $1$ fulfils this. What is $Q\left(\frac34\right)$? What is $Q$ in the fair game?
+++ A hint
How far can two solutions be apart? Compare the distance at $t$ with the distance at the next place.
+++ Ours
If $t \le \frac12$, you stake $t$. Then you have $2t$ or nothing. If $t \ge \frac12$, you stake $1 - t$. Then you have $1$, or $2t - 1$. This gives both rules.

Let $Q$ and $R$ be two solutions, and let $d$ be the least number with $|Q(t) - R(t)| \le d$ for all $t$. By the rules the difference at $t$ is $w$ times or $1 - w$ times a difference at another place. So it is at most $\max(w, 1 - w)\, d$, for each $t$. Hence $d \le \max(w, 1 - w)\, d$, and $d = 0$.

$Q\left(\frac12\right) = w$, and $Q\left(\frac34\right) = w + (1 - w) w$.

In the fair game $w = \frac12$, and $Q(t) = t$ fulfils the rules. So it is the solution, also at places like $\frac13$, where the game can last for a long time.
:::

:::try triangles
Now no three points may be joined to each other. So one can only wish to be joined to finitely many points of which no two are joined, and not to be joined to finitely many others. Show that there is a network without triangles, with points $1, 2, 3, \dots$, in which every wish of this kind is fulfilled. Show that there is only one.
+++ A hint
Build it in rounds. In each round fulfil all the wishes that there are so far.
+++ Another hint
Go back and forth. Why is the wish that comes up always allowed?
+++ Ours
Begin with one point. In each round add for every allowed set $U$ of points that are there a new point that is joined just to $U$. Since no two points of $U$ are joined, no triangle arises. After all rounds every allowed wish is fulfilled: its points are all there after some round, and in the next round a point is added that is joined to those in $U$ and to no others. In each round there are finitely many new points, so they can be numbered.

For two such networks go back and forth. Let $g$ be the next point. The matched points to which $g$ is joined are not joined to each other, since there are no triangles. So their partners are not joined either, and the wish is allowed.
:::

:::try never-again
Show that the sequence of creases never begins to repeat itself: there is no place from which on it consists of one block, again and again.
+++ A hint
Let the block have the length $2^a m$ with an odd $m$. Look only at the places that $2^a$ divides.
+++ Another hint
Compare $s_k$ and $s_{k + m}$ for the multiples $k$ of $4$.
+++ Ours
Suppose that $s_{j + q} = s_j$ for all large $j$, with $q = 2^a m$ and an odd $m$. Put $j = 2^a k$. Since $s_{2^a k} = s_k$, we get $s_{k + m} = s_k$ for all large $k$. Let $k = 4i$. Then $k + m$ is odd and leaves the same remainder on division by $4$ as $m$. So $s_{k + m}$ is the same letter for all $i$. Hence $s_{4i}$ is the same for all large $i$. But $s_{4i} = s_i$, and both letters occur again and again in the sequence. This is a contradiction.
:::

:::answer 3
**When does a wish have only one answer?** You have now seen four kinds of proof: there and back, smaller and smaller pieces, earlier and earlier places, back and forth. What does each of them give? And what does each of them leave open?
:::

:::ours
Many things may fulfil a wish. There is only one *best* one, if "best" means that exactly one way leads from it to each of the others. Then two best ones have exactly one way there and one way back, and together these do nothing. So they are the same, and one also knows which part belongs to which. "At least one way" alone would not be enough, and neither would "the smallest".

Where a thing is described by itself, one has to see that the questions come to an end. In the strip each place asks an earlier one. In the average each piece asks shorter pieces, and on short pieces there is hardly any choice left.

If one has shown once that there is only one, one can calculate with the thing without building it. One shows that two things fulfil the same wish, and then they are equal.

Two things are not said by this. It may be that there is no answer at all. Then one sometimes finds a larger world in which the wish itself becomes the answer. And it may be that any two answers are the same but not in one particular way. Of the tossed network there is only one. But none of its points has a name that one could recognise.
:::

## Still open

*The smallest network that fulfils small wishes.* A network with finitely many points cannot fulfil every wish. But it can fulfil all wishes about at most $k$ points. For $k = 1$ the smallest one has $4$ points, and for $k = 2$ it has $9$. For $k = 3$ there is one with $28$ points, and it is known that at least $24$ are needed. [Nobody has found a smaller one](https://arxiv.org/abs/2609.10330) or shown that there is none. In networks without triangles one can only wish to be joined to points of which no two are joined. For these wishes it was unknown for thirty years whether there are finite networks at all for large $k$. In November 2026 [a construction for every $k$](https://arxiv.org/abs/2611.38718) was announced. It was first found by GPT-6.2 Sol, a program of OpenAI. Daniel Carter wrote it down in a slightly simpler form.

*More rows, whatever the lists are.* Two recipes say which lists are to be joined. Does the first one give at most as many rows as the second, whatever stands in the lists? Every row counts, also if the same row comes several times. Since the 1990s one has looked for a procedure that decides this. In December 2026 [a proof was announced](https://arxiv.org/abs/2612.33121) that there is none. It has still to be checked by others.

:::found
- *There and back*: two best things can be exchanged in exactly one way.
- *The most open form*: if two forms fit together at all, one common form gives all the others.
- *The joined list* is determined by what maps into it are.
- *One average for each weight*: constant, order and a rule for the two halves leave one number for each continuous function.
- *The sequence that stands in itself*: exactly one, since each place asks an earlier one.
- *Only one network* fulfils all wishes with points $1, 2, 3, \dots$ But it can be matched with itself in infinitely many ways.
- *The parts that are closed downwards* are the best way to give an ordered set the tops it lacks.
:::
