title: Higher or lower
question: What does it mean that the line has no gaps?
design: line-gaps
needs: fractions, inequalities, how to follow a proof; the idea of a program in the seventh chapter
colour: #7a1f2e
form: chapters

# Higher or lower
@ Must somebody who always has an answer have a number?

Somebody thinks of a number, and you have to find it. You name a fraction, and they say "higher", "lower", or "that is it". Everybody has played this. Here are four people who will play it with you.

:::piece guess
:::

*Play against Ada until you have her number. Then try the others.* The strip shows what is still possible, and under it stands the simplest fraction that fits all the answers so far, the one with the smallest denominator.

With Ada it ends. With the others you may go on for as long as you like. But you can never catch them in a lie either. Each time there is a fraction that agrees with everything they have said.

:::try caught
Why? Suppose that somebody has answered finitely many questions with "higher" or "lower", and has never contradicted themselves. Show that some fraction fits all the answers.
+++ A hint
Look at the largest fraction that got the answer "higher", and at the smallest that got the answer "lower".
+++ Ours
Let $l$ be the largest fraction with the answer "higher", and $u$ the smallest with the answer "lower". There are finitely many, so there is a largest and a smallest. As there is no contradiction, $l < u$. Then the fraction $\frac{l + u}2$ fits: it is above $l$, and so above all the others that were too low, and it is below $u$. If nobody has said "lower" yet, take $l + 1$. If nobody has said "higher", take $u - 1$. If nothing has been asked, take any fraction.
:::

So a finite conversation never shows that there is no number. The proof used one thing only: *between any two fractions there is another one*. Many people would say that this is what it means to have no gaps.

:::answer 0
A first answer, however rough. **What does it mean that the line has no gaps?**
:::

## What Bo does

Now imagine that Bo is asked about *every* fraction. He does not need to think of a number for that. He only needs a rule that never contradicts itself. Here is his:

- To a fraction $r$ that is negative, or whose square is less than $2$, he says "higher".
- To every other fraction he says "lower".

:::try bo
Check that Bo never contradicts himself. Then show that no fraction fits all his answers.
+++ A hint
If a fraction $s$ fitted everything, what would Bo have said when asked about $s$ itself?
+++ Another hint
Suppose $s > 0$ and $s^2 < 2$. Find a slightly larger fraction whose square is still less than $2$. For example $s' = \frac{2s + 2}{s + 2}$.
+++ Ours
*No contradiction.* Let $r$ get the answer "higher", and let $t < r$. If $t$ is negative, it gets "higher" too. If not, then $0 \le t < r$, so $t^2 < r^2 < 2$, and it gets "higher" as well.

*Nobody fits.* No fraction has the square $2$, so each fraction $s$ has got one of the two answers. Suppose that $s$ fits everything, and that $s$ itself got the answer "higher". As $1$ got "higher" too, $s \ge 1$. Let $s' = \frac{2s+2}{s+2}$. Then
$$s' - s = \frac{2 - s^2}{s + 2} > 0, \qquad s'^2 - 2 = \frac{2(s^2 - 2)}{(s+2)^2} < 0 .$$
So $s'$ is larger than $s$ and also got the answer "higher". Then $s$ is too low, and does not fit. If $s$ got the answer "lower", then $s > 0$ and $s^2 > 2$. The same two lines, with the signs reversed, give a smaller $s'$ that also got "lower", so $s$ is too high.
:::

So here is somebody who has an answer to everything, who never contradicts himself, and who has no number. At least, he has no number *among the fractions*. If you know $\sqrt2$, you will say that this is Bo's number, and that he has it.

And Cem? He says "higher" to $0$ and to everything negative, and "lower" to every positive fraction. What number does he have? It would have to be larger than $0$ and smaller than each of $1, \frac12, \frac13, \frac14, \dots$ Dana says "higher" to everything. Her number would have to be larger than $1, 2, 3$ and all the others.

Bo, Cem and Dana play equally well. Yet most of us want to give Bo a number, and not Cem or Dana. Is there a difference, or only a habit?

## The promise

Look at how strict they are. Cem insists that his number is *higher than* $0$. If he said only "not lower than $0$", then $0$ itself would do. So let us ask for a little less. Collect what has been said in two heaps: a heap $L$ of numbers that are not too high, and a heap $U$ of numbers that are not too low.

:::law The promise
Let $L$ and $U$ be two sets of numbers, both not empty, such that no number in $L$ is larger than any number in $U$. Then there is a number $c$ with $l \le c \le u$ for all $l$ in $L$ and all $u$ in $U$.
:::

This is a demand on a system of numbers. The fractions do not keep it: Bo's two heaps have nothing between them. We say that a system of numbers has *no gaps* if it keeps the promise. The real numbers are a system in which one can add, subtract, multiply, divide and compare as usual, and which keeps the promise. For the moment we take such a system as given.

Now go through the four again. Bo gets a number $c$. Cem gets the number $0$. He has only told a small lie, "higher than $0$" for "not lower than $0$". And to Dana nothing was promised, because her heap $U$ is empty.

So there seems to be a difference after all. But we have made it ourselves, by choosing the words of the promise. Does it really shut the door on Cem's number, or does it only fail to mention it?

:::try least
Here is another way to say the promise, which you may have met: *if a set is not empty and some number is at least as large as all its members, then there is a least such number*. Show that it says the same.
+++ A hint
A number that is at least as large as all members of a set is called an *upper bound* of the set. For one direction let $L$ be the set, and let $U$ be the set of all its upper bounds.
+++ Ours
Suppose that the promise is kept. Let $L$ be a set that is not empty, and let $U$ be the set of its upper bounds, also not empty. By the definition of an upper bound, no member of $L$ is larger than any member of $U$. The $c$ of the promise is at least as large as all members of $L$, so it is an upper bound. And it is not larger than any member of $U$, so it is the least one.

Suppose that least upper bounds exist. Given $L$ and $U$ as in the promise, every $u$ in $U$ is an upper bound of $L$. Let $c$ be the least one. Then $l \le c$ for all $l$ in $L$, and $c \le u$ for all $u$ in $U$.
:::

:::read R:dev.ana.line.equivalent-forms.six-promises | In how many ways can one say that the line has no gaps?
There are at least six forms of the promise: with borders, rising sequences, nested intervals, and others. There they are proved from one another. Here we shall see what the promise is good for.
:::

# The number that swallows one
@ Can a system of numbers have somebody infinitely large?

Is there a world of numbers in which Dana is right? In which some number is larger than $1$, than $2$, than every whole number? There is one, and it is not at all mysterious. You find it wherever things grow.

:::piece race
:::

*Choose two runners, and move the time.* A thousand is far ahead of $x$ at the start. But from some moment on $x$ is ahead, and it stays so for ever. We call one expression *larger* than another if this is so: if it is larger from some moment on. The expression $\frac{x^2}{1000}$ is larger than $1000x$, although one has to wait until $x$ is a million.

Take all expressions that are made from $x$ and real numbers by adding, subtracting, multiplying and dividing. Such an expression is a polynomial divided by a polynomial. It has only finitely many zeros and only finitely many places where it is not defined. So from some moment on it is always positive, or always negative, or always $0$. So any two of them can be compared, and one can calculate with inequalities in the usual way. In this world $x$ is larger than $1$, than $2$, and than every number. And $\frac1x$ is positive and smaller than $\frac12$, $\frac13$ and so on.

So in this world Dana has a number, and so has Cem. They even have too many. Dana's number may be $x$, but also $x - 1$ or $\frac x2$ or $x^2$.

:::try between
Has this world gaps? Look for two heaps $L$ and $U$ with nothing between them.
+++ A hint
Put into $L$ whatever is smaller than some whole number. What is left?
+++ Ours
Let $L$ be the expressions that stay below some whole number, from some moment on, and let $U$ be all others. Then $L$ contains $1000$ and $5 - x$ and $\frac{3x}{x+1}$, and $U$ contains $x$ and $\frac{x}{1000}$. Everything is in one of the two heaps, and nobody in $L$ is larger than anybody in $U$. Suppose that $c$ lies between. If $c$ is in $L$, then $c + 1$ is in $L$ too, but it is larger than $c$. If $c$ is in $U$, then $c - 1$ is in $U$ too, but it is smaller than $c$. So there is no such $c$.
:::

One might want to repair this. Between the finite and the infinite nobody stands, so put somebody there! Call the new number $c$, and let it be larger than all in $L$ and smaller than all in $U$. But then, what is $c + 1$? It is still larger than all in $L$, and it is still smaller than all in $U$. For if $u$ is in $U$, so is $u - 1$, and $c < u - 1$. So $c + 1$ stands in the same gap. If there is room for one only, then $c + 1 = c$, and nobody can subtract any more. If we want to go on calculating, then with $c$ we must also let in $c + 1$, $c - 1$, $\frac c2$ and $2c$. They all crowd into the old gap, and between the finite and the infinite there is again nobody.

This is not bad luck in one example.

:::law Nobody is infinitely large
Let a system of numbers, in which one can calculate and compare as usual, keep the promise. Then for every number there is a larger whole number, and for every positive number $d$ there is a whole number $n \ge 1$ with $\frac1n < d$.
:::

:::try swallow
Prove it. Suppose that some number is at least as large as all whole numbers, and let $c$ be the number that is promised.
+++ A hint
What should $L$ and $U$ be? And what does "$c \le u$ for all $u$ in $U$" say about $c - 1$?
+++ Ours
Let $L$ be the set of the whole numbers, and $U$ the set of those numbers that are at least as large as all of them. We have supposed that $U$ is not empty. Let $c$ be between $L$ and $U$. Then $c - 1 < c$, so $c - 1$ is not in $U$. So some whole number $n$ is larger than $c - 1$. Then $n + 1 > c$, although $n + 1$ is in $L$. This cannot be.

For the second part take a whole number $n \ge 1$ that is larger than $\frac1d$.
:::

So the difference between Bo and the other two was no habit. The promise speaks only of heaps, and says nothing about large or small. But whoever keeps it for *all* heaps, and can still subtract, has no number for Dana and none for Cem. *To have no gaps is not to have as many numbers as possible.* A number that is infinitely large does not fill a gap, it tears one open.

## Known by the answers

There is a second consequence. In a system that keeps the promise, any two numbers can be told apart by a fraction.

:::try apart
Let $x < y$ in such a system. Find a fraction between them.
+++ A hint
Choose $n$ so that $\frac1n$ is smaller than $y - x$, and walk in steps of this length.
+++ Ours
Choose a whole number $n \ge 1$ with $\frac1n < y - x$. As nobody is infinitely large, some multiple of $\frac1n$ is above $x$, and some whole number is above $-x$, so some multiple is below $x$. Between the two there are finitely many multiples. Let $\frac mn$ be the first that is larger than $x$. Then $\frac{m-1}n \le x$, so $\frac mn \le x + \frac1n < y$.
:::

So a number is known by its answers in the game. If $x$ and $y$ are different, there is a fraction to which the one says "higher" and the other "lower". And the other way round, if somebody answers for all fractions, never contradicts themselves, and uses both words, then exactly one number lies between their two heaps. This is the sense in which the real numbers have no gaps and nothing superfluous: *to every way of answering there belongs one number, and to every number one way of answering*, up to the word that one says when the number itself is named. So any two systems that keep the promise can be matched, number by number, and [the matching respects sums and products](A:ana.line.unique).

In 1872 Richard Dedekind published a way to make the real numbers out of the fractions. It is this thought, turned round. Whenever the fractions fall into two heaps, a lower one and an upper one, let there be a number at the border. So nobody has to take the real numbers as given. Bo, and all his relatives, are enough to make them.

:::read R:dev.ana.line.supremum.the-missing-border | What is missing between the fractions?
A sheet of paper that keeps its shape when it is halved, and the first things that one gets from the promise: roots, limits, and points in nested intervals.
:::

:::answer 1
You know now which players have a number, and why the others have none. **What does it mean that the line has no gaps?** Compare with your first answer.
:::

# Dominoes without a next one
@ Can one prove something for all points, one after the other?

If the first domino falls, and each one pushes over the next, then all fall. This is how one proves something for all whole numbers. On the line there is no next point. After $0$ there comes no first number that is larger. Yet people argue all the time as if one could walk along the line: "here it is true, and from here on a bit further, and so on, and so everywhere". When is this right?

Here is a fence, painted by many hands. *Around every point of the fence there is a stretch, perhaps a very short one, that has only one colour.* Nobody has ever seen a place where the colour changes. Is the whole fence of one colour?

Begin at the left end, at $0$, and walk. The point $0$ promises you one colour for some stretch. Go to its end, or nearly. The point where you are now promises something again. Go on.

:::piece creep
:::

*Let each point carry you as far as it promises.* You see what may happen. The steps can become shorter and shorter, and pile up at a point that no step ever reaches. Then one has to say something new: *look at the point where they pile up*. It has its own promise, and its promise reaches a little to the left as well as to the right. To the left it meets the points that you have already passed. So you may stand on it, and from there you go on.

Then choose "only fractions", and look at the same place.

:::law Walking along the line
Let $a < b$, and let $S$ be a set of numbers between $a$ and $b$, ends included. Suppose that
1. the start $a$ belongs to $S$,
2. for every $x$ in $S$ other than $b$, all numbers from $x$ to some larger number $y \le b$ belong to $S$,
3. for every $x$ with $a < x \le b$, if all numbers from $a$ to $x$ except perhaps $x$ belong to $S$, then $x$ belongs to $S$ as well.

If the numbers have no gaps, then $S$ contains all numbers from $a$ to $b$.
:::

:::try walkproof
Prove it. Let $L$ be the set of all $t$ such that everything from $a$ to $t$ belongs to $S$.
+++ A hint
Let $c$ be the least upper bound of $L$. Which of the three rules shows that $c$ belongs to $L$? Which one shows that $c$ is $b$?
+++ Ours
The start $a$ is in $L$, and $b$ is an upper bound of $L$. So there is a least upper bound $c$, and $a \le c \le b$. If $x$ is smaller than $c$, and at least $a$, then $x$ is not an upper bound, so some $t$ in $L$ is larger than $x$, and so $x$ belongs to $S$. So everything from $a$ to $c$, except perhaps $c$, belongs to $S$. If $c = a$, then $c$ is in $S$ by the first rule, and otherwise by the third. So $c$ is in $L$.

If $c$ were smaller than $b$, the second rule would give a $y > c$ with everything from $c$ to $y$ in $S$. Then $y$ would be in $L$, and $c$ would be no upper bound. So $c = b$.
:::

The third rule is the one that is forgotten. For whole numbers it is not needed, since there one never arrives at a place without coming from the one before.

And the law describes the line. If there *is* a gap, it fails. Take the fractions from $0$ to $2$, and let $S$ be those to which Bo says "higher". The start $0$ is in $S$. From each point of $S$ one can go a bit further. And if all fractions below $x$ belong to $S$, then $x$ does as well, for the fractions to which Bo says "lower" have others just before them. All three rules hold, and yet $2$ is not in $S$. So one can walk along the line, one point after the other, *exactly because there are no gaps*.

:::try fence
Now settle the question of the fence. Then paint the fractions from $0$ to $2$ with two colours so that around every fraction there is a stretch of one colour.
+++ Ours
Let $S$ be the set of all $x$ on the fence such that everything from the left end to $x$ has the colour of the left end. The left end is in $S$. If $x$ is in $S$, then the stretch around $x$ has one colour, the colour of $x$, and so one can go further. If everything before $x$ has the colour of the left end, then the stretch around $x$ contains some of it. So the whole stretch has this colour, and $x$ too. By the law everything is in $S$, and the fence has one colour.

Among the fractions, paint those to which Bo says "higher" red, and the others blue. Around each fraction there is a stretch of one colour. Red meets blue, and nobody has ever seen a place where they meet.
:::

## Uphill, everywhere

Here is a use that one would not call obvious. Say that a function *climbs at* the point $x$ if near $x$, everything to the left has a smaller value than $f(x)$ and everything to the right has a larger one. "Near" may mean something else at each point.

:::try climbs
Let $f$ climb at every point from $a$ to $b$ (at the ends only on the side where there is something). Show that $f(a) < f(b)$.
+++ A hint
Let $S$ consist of $a$ and of all $x$ such that $f(t) > f(a)$ for all $t$ with $a < t \le x$.
+++ Ours
The first rule holds. For the second, let $x$ be in $S$ and $x < b$. Then $f(x) \ge f(a)$, and near $x$ on the right the values are larger than $f(x)$. So one can go further. For the third, let everything before $x$ be in $S$, with $x > a$. As $f$ climbs at $x$, some $t$ with $a < t < x$ has $f(t) < f(x)$. And $f(t) > f(a)$, so $f(x) > f(a)$, and $x$ is in $S$. So $b$ is in $S$.
:::

Nothing was assumed about slopes or about continuity. The function may jump at every fraction. That it climbs at each single point is enough, *if no point is missing*. On the fractions it is not enough. Take the values $x$ for those below Bo's gap and $x - 5$ for those above. This climbs at every fraction, and it falls from $0$ at the beginning to $-3$ at the end.

So the absence of gaps is what turns "at each point" into "everywhere". That is why it stands, often without being mentioned, behind nearly every theorem on functions of one variable.

# Two who close in
@ Can somebody write down a list of all points?

So far we have gone from left to right. Now two people come from both sides. Lena plays on the left and Rolf on the right. She names a number between $0$ and $1$. He names a number between hers and $1$. Then again Lena, between his number and her last one, and so on for ever, always strictly between. Her numbers rise and his fall:
$$a_1 < a_2 < a_3 < \cdots < b_3 < b_2 < b_1 .$$

Lena's numbers have a least upper bound $c$, since there are no gaps. *Lena wins if $c$ is a fraction. Otherwise Rolf wins.*

It seems that Lena has the better part. There are fractions everywhere, however closely the two stand together. You are Lena.

:::piece closing
:::

*Move your point, and play some rounds.* The picture is enlarged after each round, so that the free interval always fills it.

:::try rolf
Rolf plays without thinking hard. He has a list of all fractions between $0$ and $1$, for instance $\frac12, \frac13, \frac23, \frac14, \frac34, \frac15, \dots$ What does he do, and why does he always win?
+++ A hint
How can he prevent a certain fraction $s$ from being $c$?
+++ Ours
In each round he takes the first fraction in his list that is still free, that is, one between her last number and his own last number. (There always is one.) If he plays $s$ himself, then all later numbers of Lena are below $s$. More than that, they are below his next number, which is smaller than $s$. So $c < s$.

Let $s$ be the fraction at the place $n$ in his list. In each round, as long as $s$ is still free, he crosses out a fraction that is at the place $n$ or before it. After at most $n$ rounds $s$ is no longer free. It is then at most Lena's last number or at least Rolf's last number, and $c$ lies strictly between the two. So $c \ne s$, for every $s$ in the list.
:::

Rolf did not use that they are fractions. He used only that they stand in a list. Any list will do.

:::law No list contains them all
Let $s_1, s_2, s_3, \dots$ be any list of real numbers. Between $0$ and $1$ there is a number that is not in the list.
:::

For let Rolf play the game with this list, and let him play anything he likes when nobody in the list is free. If all the numbers between $0$ and $1$ were in it, Lena could not lose, whatever she did. But Rolf wins. [So the real numbers do not fit into a list](A:top.trace.interval-uncountable). The game is described in [a paper by Matthew Baker](https://arxiv.org/abs/math/0606253) from 2006.

Where was the promise used? In a single place, where we said that Lena's numbers have a least upper bound. Among the fractions the game can end with no result at all, because the two close in on nobody. So the same argument says something about systems of numbers: *a system in which one can calculate as usual, and whose members can be written in a list, must have gaps.* The fractions can be listed. So can the fractions together with $\sqrt2$ and everything that one gets from it by calculating, and so can all real solutions of polynomial equations with whole coefficients. None of these systems is without gaps. One cannot fill the line by adding what one happens to miss, one number after another.

## When Lena can win

:::try threefour
Now let Lena win if $c$ is one of the numbers $0.3344343\dots$ whose digits after the point, going on for ever, are all $3$ or $4$. Can she win against every Rolf?
+++ A hint
She should always play a number from the set, and one that has other members of the set just above it. How far above a member can Rolf go, so that no other member is below him?
+++ Another hint
Take the numbers that end in $3333\dots$ To find a member of the set a little larger than such a number, change one of the late digits.
+++ Ours
She begins with $a_1 = 0.333\dots$ and always plays numbers of the set that end in $3333\dots$ Such a number $a$ has members of the set as near above it as one likes: change one digit $3$ far to the right to $4$. If the digit at the place $k$ is changed, the new number is larger by $\frac1{10^k}$, and it ends in $3333\dots$ again. So whatever $b$ Rolf has played, she finds such a number between $a$ and $b$.

And $c$ belongs to the set. For her numbers $a_1 < a_2 < \cdots$ all have the digits $3$ and $4$ only. The first digit never falls, so in the end it stays the same. From then on the second digit never falls, and so on. The digits that stay give a number of the set. It is at least as large as every $a_n$, and for each $k$ the numbers $a_n$ agree with it in the first $k$ digits from some moment on. So it is $c$.
:::

So this set, which looks like dust and contains no interval, cannot be written in a list either. In general Lena can win if the target is a set of numbers between $0$ and $1$ with at least two members that contains its border points, and in which no member stands alone, that is, in which each has others as near as one likes. Baker shows this in the same paper.

:::try lonely
Where the members do stand alone, the opposite is true. Let $S$ be a set of real numbers such that each member $s$ has a stretch around it in which there is no other member. Show that $S$ can be written in a list, even if its members come as near to each other as they like.
+++ A hint
Give each member a fraction as a name, so that no two get the same.
+++ Ours
Let $s$ be a member, and let no other member be within the distance $d_s > 0$ of $s$. Choose a fraction $r_s$ with $s < r_s < s + \frac{d_s}2$. If two members $s < t$ had the same name $r$, then $t < r < s + \frac{d_s}2$, so $t$ would be within the distance $d_s$ of $s$. This cannot be. So different members have different names. The fractions can be listed, and so can the names, and with them the members.
:::

# Endless wishes
@ Can one point grant infinitely many wishes?

Closing in from two sides is not only a game. It is a way to find a number that has infinitely many properties at once. You grant one wish after the other, each time in a smaller interval.

Here are the wishes. *Multiply $x$ by $5$, by $25$, by $125$, and so on. The result should never be near a whole number, always at least $\frac14$ away.* A little trying shows that it is not so easy. If $x = 0.3$, then $5x = 1.5$ is as far away as possible, but $25x = 7.5$, good again, $125x = 37.5$. So this one works. Are there others? How many?

:::piece wishes
:::

*Press one of the marked stretches.* There the next wish is granted, and all the earlier ones too. The picture is enlarged each time.

:::law Endless wishes
Let $m_1, m_2, m_3, \dots$ be positive numbers, each at least three times as large as the one before. Then there is a number $x$ such that every product $m_n x$ is at least $\frac14$ away from all whole numbers.
:::

:::try grant
Prove it. When does a stretch for one wish contain a whole stretch for the next one?
+++ A hint
Where the wish number $n$ is granted, $m_n x$ runs from $k + \frac14$ to $k + \frac34$ for some whole number $k$. How far does $m_{n+1} x$ run in the same time?
+++ Ours
Let $I_n$ be an interval, ends included, in which $m_n x$ runs from $k + \frac14$ to $k + \frac34$. There $m_{n+1}x$ runs through a stretch of a length of at least $3 \cdot \frac12 = \frac32$, say from $u$ to $u + \frac32$ or further. There is a whole number $j$ with $u - \frac14 \le j \le u + \frac34$, since this is a stretch of length $1$. Then $j + \frac14 \ge u$ and $j + \frac34 \le u + \frac32$. So $m_{n+1}x$ runs through all of the stretch from $j + \frac14$ to $j + \frac34$ inside $I_n$. Let $I_{n+1}$ be the part where it does so.

So we get intervals $I_1, I_2, I_3, \dots$, each inside the one before. Their left ends are never larger than their right ends. By the promise there is a number $x$ with all left ends on its left and all right ends on its right, or equal to it. It lies in all the intervals, and there all wishes are granted.
:::

For the factor $5$ there are three stretches to choose from in each step after the first. So no list contains all the numbers that grant all wishes. For whatever the list is, one can choose in the step $n + 1$ a stretch that does not contain the number at the place $n$. And yet such numbers are rare. If one takes $x$ between $0$ and $1$ by chance, then the first wish is granted with the chance $\frac12$. In a stretch where all wishes so far are granted, three fifths of the length grant the next one too. So the chance for the first $n$ wishes is $\frac12 \cdot \left(\frac35\right)^{n-1}$, and for infinitely many it is $0$. *Something can be true for no number that anybody would meet by accident, and still for more numbers than fit into a list.*

## What one may wish

Why did we take the ends of the intervals with us? And would it work with any wishes at all?

:::law All at once
Let a list of conditions on a number between $a$ and $b$ be given, ends included. Each condition is *closed*: if numbers that satisfy it come closer and closer to a number, then this number satisfies it too. If any finitely many of the conditions can be satisfied together, then all of them can be satisfied together.
:::

:::try allatonce
Prove it. Let $x_n$ be the *smallest* number that satisfies the first $n$ conditions. Why is there a smallest one, and what do the numbers $x_1, x_2, x_3, \dots$ do?
+++ Ours
Let $A_n$ be the set of the numbers from $a$ to $b$ that satisfy the first $n$ conditions. It is not empty, and it has a greatest lower bound $x_n$ (the promise, read from the other side). There are members of $A_n$ as near to $x_n$ as one likes. So $x_n$ satisfies each of these conditions, as they are closed, and it lies between $a$ and $b$. So it is the smallest member.

With more conditions the smallest number cannot become smaller. So $x_1 \le x_2 \le x_3 \le \cdots \le b$. Let $x$ be the least upper bound. The numbers $x_n$ come as near to $x$ as one likes. Take the condition number $k$. All $x_n$ with $n \ge k$ satisfy it, and they come closer and closer to $x$. So $x$ satisfies it too.
:::

Think of Cem again. His conditions are "above $0$" and "below $1$", "below $\frac12$", "below $\frac13$" and so on. Any finitely many of them can be satisfied together, and not all at once. The condition "above $0$" is not closed. Dana's conditions are "at least $1$", "at least $2$" and so on. They are closed, and any finitely many can be satisfied, but there is no upper end $b$. And Bo's conditions are all right on the line, and fail among the fractions. *Each of the three players from the beginning shows what happens if one of the hypotheses is missing.*

The law is a tool for making things out of finite pieces of information. If something infinite can be described by closed conditions between two bounds, then one only has to see that no finite part of the description contradicts itself. In the game of the first four players a finite conversation could never show that there is no number. On the line, with these precautions, endless demands cannot show it either, as long as each finite part of them can be met.

:::answer 2
Points can be reached by walking, by closing in, and by wishing. **What does it mean that the line has no gaps?** Which of the ways to say it seems to you now to be the one that does the work?
:::

# What the order knows
@ Can one see from the order alone which numbers are missing?

Take the number $0$ out of the fractions. Now there is a hole. The negative fractions are on one side, the positive ones on the other, and between them nothing. Surely one can see the difference between the fractions with $0$ and the fractions without it?

It depends on what one is allowed to look at. Suppose that you cannot see the numbers themselves. You can only ask of two of them which is the larger one.

:::piece match
:::

*Here are two different sets. Above are all fractions between $0$ and $1$. Below are only those that one gets by halving: $\frac12, \frac14, \frac34, \frac18$ and so on.* The piece names a number that has no partner yet, sometimes from the row above and sometimes from the row below. Show it a gap in the other row where its partner can be. Two lines must never cross.

:::law All alike
Take two ordered sets, not empty, whose members can be written in a list. Suppose that in each of them there is a member between any two members, and that there is no smallest and no largest member. Then one can match the members of the one with the members of the other so that the order is the same.
:::

:::try backforth
Prove it. Say what you do in the odd steps and what in the even steps, and why nobody is left without a partner.
+++ A hint
If finitely many pairs have been formed, in the same order, then a new member of the first set stands before all the others, or between two neighbours, or after all.
+++ Ours
Write both sets as lists. In the odd steps take the first member of the first list that has no partner yet. It stands before all matched members of its set, or after all of them, or between two neighbours among them. In the second set there is somebody in the corresponding position, since there is no smallest, no largest, and always somebody between two. This one has no partner yet, as the matched ones stand elsewhere. Make them partners. In the even steps do the same with the two sets exchanged.

The order stays the same in each step. And nobody is left over: the member at the place $n$ of the first list has a partner after at most $n$ odd steps, and the member at the place $n$ of the second list after at most $n$ even steps.
:::

This is [a theorem of Georg Cantor](A:logic.models.dense-orders). The fractions, the fractions between $0$ and $1$, the halves of halves, the fractions without $0$, the real solutions of all polynomial equations with whole coefficients: for the order they are all the same. So the hole that you made at $0$ cannot be seen. It is one gap among the many that were there before, like Bo's. *Between any two there is another* describes the fractions completely, and it says nothing about gaps, since every such order has them.

:::try notline
Why does the same not work for the real numbers and the real numbers without $0$? Say which property of the order tells them apart.
+++ Ours
The promise speaks only of larger and smaller, so an order-preserving matching carries it from one set to the other. The real numbers keep it. The real numbers without $0$ do not: let $L$ be the negative ones and $U$ the positive ones. If $c$ were between them, then $\frac c2$ would show that $c$ is not the largest negative and not the smallest positive number. So the two orders are different. By the law above at least one of the two sets then cannot be written in a list. In fact neither can.
:::

## The line, described by order alone

Now one can say what the line is, to somebody who has never heard of adding.

:::law What the line is
Let an ordered set be given, not empty, without a smallest and without a largest member, that keeps the promise. Suppose that some list of its members has a member strictly between any two members of the set. Then the set can be matched with the real numbers so that the order is the same.
:::

:::try cantorline
Prove it, with what you know of the fractions.
+++ A hint
Match the list with the fractions first. What is the partner of somebody who is not in the list?
+++ Ours
Let $D$ be the members in the list. Between two members of $D$ there is always another one of $D$. No member $d$ of $D$ is the smallest one: there is some $e < d$ in the set, and between $e$ and $d$ there is somebody of $D$. In the same way there is no largest one. So $D$ can be matched with the fractions, in the same order.

Now take any $x$ in the set. Let $L$ be the partners of those in $D$ that are at most $x$, and $U$ the partners of those that are at least $x$. Both are sets of fractions, not empty, and no member of $L$ is larger than any of $U$. So there is a real number $c$ between them. There is only one. For suppose that there were two of them, and let $p < q$ be two fractions strictly between them, with the partners $d < e$ in $D$. Then $p$ is not in $L$, so $d > x$, and $q$ is not in $U$, so $e < x$. This contradicts $d < e$. Let $c$ be the partner of $x$. If $x$ is in $D$, then $c$ is the partner that it had.

If $x < y$, there are two members of $D$ between them, so the partner of $x$ is smaller than the partner of $y$. And each real number $c$ is somebody's partner: look at the members of $D$ whose partners are at most $c$, and at those whose partners are at least $c$. The set keeps the promise, so there is an $x$ between them, and its partner is $c$.
:::

Each condition is needed. Without the promise one could have the fractions. Without the list one could have something much longer than the line. So there are three things that make the line: *somebody between any two, a list that comes near to everybody, and an answer to every pair of heaps.* The first two hold for the fractions as well. The third is the one that we were looking for.

And from any order one can make one without gaps. Take all ways of cutting it into two heaps $L$ and $U$, such that $L$ contains everybody who is at most as large as all of $U$, and $U$ everybody who is at least as large as all of $L$. Order them by their heaps $L$. Whoever was there before is there again, as the cut at the place where they stand. Do this with the fractions, and you have the line, with one more point at each end. Do it with the line and its two ends, and nothing new appears.

# What a program can say
@ Would anybody notice?

A calculator knows only finitely many numbers. A program knows more. Let us say that a program *knows* a number $x$ if for each $n$ that one gives it, it prints a fraction that is at most $\frac1{2^n}$ away from $x$. There are programs that know $\sqrt2$, $\pi$ and $e$. If a program knows $x$ and another knows $y$, one can put them together and get one that knows $x + y$, and one that knows $xy$, and one that knows $\frac xy$, if $y$ is not $0$.

So the numbers that are known by programs are a world in which one can calculate as usual. Everything that anybody has ever calculated lies in it. A program is a text, and texts can be written in a list. So by the game of Lena and Rolf this world has gaps. *Most numbers are not known by any program.* Perhaps one shrugs. Who will miss a number that nobody can calculate?

It is more serious than that. One can fall into one of these gaps by walking in the most harmless way, upwards, from one fraction to the next, under a ceiling, with every step calculated by a program.

:::piece waiting
:::

*Here are eight programs. Each one looks for something, and stops if it finds it. Let them run.* When the program number $k$ stops, it adds $\frac1{2^k}$ to the sum.

The sum can only grow, and it stays below $1$. After a while nearly nothing happens. But is the sum finished? The program number $1$ looks for an odd number that is equal to the sum of its smaller divisors, as $6 = 1 + 2 + 3$ is among the even ones. Nobody knows such a number, and nobody can prove that there is none. If it stops one day, the sum jumps by a half.

Now do not take eight programs, but all of them. Write in a list all programs that run without asking for anything: $P_1, P_2, P_3, \dots$ Let $a_n$ be the sum of $\frac1{2^k}$ over all $k \le n$ such that $P_k$ stops within $n$ steps. Each $a_n$ is a fraction that one can calculate, by letting $n$ programs run for $n$ steps. The numbers rise, and none is above $1$. So on the line they have a least upper bound $c$. It is the sum of $\frac1{2^k}$ over all $k$ such that $P_k$ stops at some time.

:::try specker
Suppose that a program knows $c$. Show that one could then find out, for each program $P_k$, whether it will ever stop.
+++ A hint
If $a_n$ is already nearer to $c$ than $\frac1{2^k}$, and $P_k$ is still running, can it stop later?
+++ Another hint
You do not see $c$ itself, but only a fraction $q$ near $c$, as near as you order it. Order $q$ with a distance of at most $\frac1{2^{k+2}}$.
+++ Ours
Order a fraction $q$ that is at most $\frac1{2^{k+2}}$ away from $c$. Calculate $a_1, a_2, a_3, \dots$ until some $a_n$ is at least $q - \frac1{2^{k+1}}$, with $n \ge k$. This happens, since the $a_n$ come as near to $c$ as one likes, and $c \ge q - \frac1{2^{k+2}}$. Then
$$c - a_n \le \frac1{2^{k+2}} + \frac1{2^{k+1}} < \frac1{2^k} .$$
If $P_k$ has not stopped within $n$ steps, then it will never stop. For otherwise its $\frac1{2^k}$ would still have to be added, and $c$ would be at least $a_n + \frac1{2^k}$.
:::

[No program can do that for all programs](A:logic.diagonal.halting), as Alan Turing proved in 1936. So no program knows $c$. In the world of the numbers that programs know, the numbers $a_1, a_2, a_3, \dots$ rise under a ceiling and arrive nowhere. Ernst Specker found such a sequence in 1949.

:::law A gap that one can walk into
There are fractions $a_1 \le a_2 \le a_3 \le \cdots$, all below $1$, which one program can print one after the other, and whose least upper bound is a number that no program knows.
:::

What is so strange about $c$? It has a first binary digit, a second, and a third. One of them says whether there is an odd number like $6$. Another one says whether every even number above $2$ is a sum of two primes. For all that can be answered by waiting there is a digit. The number $c$ is a perfectly definite point of the line, and it lies between two points that anybody can mark. It only knows too much.

:::try bothsides
Bo's number was also given by rising fractions, and it is known by a program. What is the difference? Show: if one program prints rising fractions $a_1 \le a_2 \le \cdots$, and another prints falling fractions $b_1 \ge b_2 \ge \cdots$, with $a_n \le b_n$, and if $b_n - a_n$ comes as near to $0$ as one likes, then a program knows the number between them.
+++ Ours
To find it with an error of at most $\frac1{2^n}$, calculate pairs $a_m, b_m$ until $b_m - a_m \le \frac1{2^n}$, and print $a_m$. This happens at some time. The number lies between $a_m$ and $b_m$, so the error is at most $\frac1{2^n}$.

So it is not enough to come closer. *One must know how close one is.* From one side alone one cannot see that. For Bo's number the fractions $\frac{17}{12}$ and $\frac{24}{17}$, with the product $2$, hold it between them. For $c$ there is nobody on the other side.
:::

So the promise is a very large one. It does not say how the number between $L$ and $U$ is to be found, and in general there is no way to find it. One may think that this speaks against it. But look at what one would have to give up. In the world of the programs one can no longer say that whatever rises under a ceiling arrives. Each time one would have to ask first how fast it does so. The line without gaps is a world in which one may stop asking. It contains many points that nobody will ever name, and this is the price for a simple truth about all the others.

# Your turn
@ Which way leads there?

You can now walk along the line, close in from two sides, grant wishes one after the other, and give names to things with fractions. In each of the following problems you have to choose.

## Four problems

:::try bounded
**Locally tame.** Let $f$ be a function on the numbers from $a$ to $b$, ends included. Around each point there is a stretch on which $f$ stays between two bounds. The bounds may be different at each point. Show that $f$ stays between two bounds everywhere. Then find a function on the *fractions* from $0$ to $2$ for which this fails.
+++ A hint
"At each point" is to become "everywhere". Which of the tools does that?
+++ Ours
Walk. Let $S$ be the set of all $x$ such that $f$ stays between two bounds from $a$ to $x$. Then $a$ is in $S$. If $x$ is in $S$, the stretch around $x$ carries the walk further, with the larger of the two upper bounds and the smaller of the two lower ones. If everything before $x$ is in $S$, take a point $t$ before $x$ in the stretch around $x$. From $a$ to $t$ there are bounds, and from $t$ to $x$ too. So $x$ is in $S$. So $b$ is in $S$.

On the fractions take $f(r) = \frac1{r^2 - 2}$. No fraction has the square $2$, and around each fraction $f$ stays between two bounds. But near Bo's gap the values are as large as one likes.
:::

:::try double
**The best that doubling allows.** Now let the wishes be made with the factor $2$: the numbers $x, 2x, 4x, 8x, \dots$ are all to be at least a distance $d$ away from every whole number. What is the largest $d$ for which there is such an $x$?
+++ A hint
The law about wishes does not help, since $2$ is less than $3$. Try some fractions with small denominators.
+++ Another hint
What if $x$ is more than $\frac13$ away from all whole numbers? Where is $2x$?
+++ Ours
For $x = \frac13$ one gets $\frac13, \frac23, \frac43, \frac83, \dots$, and each of them is exactly $\frac13$ away from the nearest whole number. More is impossible. If $x$ is more than $\frac13$ away from all whole numbers, then it lies strictly between $k + \frac13$ and $k + \frac23$ for some whole number $k$. Then $2x$ lies strictly between $2k + \frac23$ and $2k + \frac43$, and so it is less than $\frac13$ away from $2k + 1$. So the largest distance is $\frac13$. No tool was needed but a good look.
:::

:::try peaks
**As many peaks as you like.** A function on the real numbers has a *peak* at $x$ if $f(x)$ is larger than all other values in some stretch around $x$. The function may be as wild as you like. Show that its peaks can be written in a list.
+++ A hint
Peaks need not stand alone: there can be a peak at every fraction. So one name of the kind that we gave to the lonely points is not enough. But one can use two fractions.
+++ Ours
For each peak $x$ choose two fractions $r < x < s$ such that $f(x)$ is larger than all other values between $r$ and $s$. If two peaks $x$ and $y$ had the same pair, both would lie between $r$ and $s$. Then $f(x) > f(y)$ and $f(y) > f(x)$. So different peaks have different pairs. The pairs of fractions can be listed, and so can the peaks.

(There is such a function with a peak at every fraction: let $f\!\left(\frac pq\right) = \frac1q$ in lowest terms with $q \ge 1$, and $f(x) = 0$ if $x$ is not a fraction. Around $\frac pq$ there is a stretch in which all other fractions have a denominator larger than $q$.)
:::

:::try chain
**Two heaps that meet.** Let $A$ and $B$ be two sets, both not empty, which together contain all real numbers. Show that at least one of them has a member that is as near as one likes to members of the other, or belongs to the other as well. Is this also true for the fractions?
+++ A hint
Suppose not. What does the fence look like?
+++ Ours
Suppose not. Then no number belongs to both. And every member of $A$ has a stretch around it without members of $B$, and every member of $B$ has one without members of $A$. Paint $A$ red and $B$ blue. Around each point there is a stretch of one colour. Take a red point and a blue one, and look at the fence between them. It has one colour. This is a contradiction.

For the fractions it is false. Let $A$ be the fractions to which Bo says "higher", and $B$ the others.
:::

## Still open

**The factor one and a half.** With factors of at least $3$, wishes of our kind can always be granted, and with the factor $2$ one can say exactly how far one gets. In 1968 Kurt Mahler asked about the factor $\frac32$. Is there a positive number $x$ such that all the products
$$x,\quad \tfrac32x,\quad \left(\tfrac32\right)^2x,\quad \left(\tfrac32\right)^3x,\ \dots$$
lie less than $\frac12$ above the whole number just below them (or on it)? He conjectured that there is none. Such numbers have been searched for [until today](https://arxiv.org/abs/2510.11723), and neither has one been found nor has it been proved that there is none. The next stretch is too short to contain a whole stretch of the kind that is wanted, and so one may be left with nothing after many steps, or not.

**One digit.** Whether there is an odd number that equals the sum of its smaller divisors is one of the oldest open questions of mathematics. It is still being worked on, for instance in [a paper of December 2026](https://arxiv.org/abs/2612.17714). In our picture it is a question about where one single point lies: to the left or to the right of $\frac12$.

:::answer 3
**What does it mean that the line has no gaps?** Answer for the last time. Say what is promised, to whom, and what it does not include.
:::

:::ours
**Our answer.** It means that whoever describes a place on the line by naming what is not above it and what is not below it, without contradicting themselves, describes a point that is there. If both kinds are named, there is always a number between them.

It does not mean that between any two points there is another. The fractions have that too, and by their order alone one cannot even see whether one of them has been taken away. Nor does it mean that there are as many numbers as possible. If one can calculate as usual, an infinitely large number would open a gap and not close one.

From this one promise it follows that one can walk along the line point by point, if one looks at the places where the steps pile up. So what holds around each point often holds everywhere. Two who close in on each other meet at a number, and so no list contains all of them. And between two bounds, infinitely many closed conditions can be satisfied together as soon as any finitely many can.

The order, the promise, and a list that comes near to every point, with somebody between any two and no first or last, describe the line completely. But the promise does not say how the number is to be found. There are fractions that rise under a ceiling, printed by a program, and no program can say with a known error where they arrive.
:::

:::found
- Why a finite conversation never shows that there is no number
- What is promised, and that it says the same as least upper bounds
- That a system of numbers without gaps has nobody infinitely large or infinitely small
- How one proves something by walking along the line, and that this works because there are no gaps
- A game that shows that no list contains all real numbers
- Numbers that grant infinitely many wishes, and which wishes one may have
- That all countable orders of the kind of the fractions are alike, and what describes the line
- Fractions that rise under a ceiling to a number that no program knows
:::
