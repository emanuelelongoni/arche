title: What gets through
question: What does a homomorphism forget, and what does it keep?
design: homs
needs: remainders, prime numbers, proof by contradiction, simple chances, permutations are explained
colour: #1f5f3f
form: chapters

# The wrong sum
@ Which mistakes does a check not see?

Before there were machines, clerks multiplied by hand, page after page, and they had a quick way to find mistakes. Add up the digits of a number, and add up the digits of the result again, until one digit is left. For $4738$ this gives $22$ and then $4$. For $629$ it gives $17$ and then $8$. Now multiply the two small numbers instead of the large ones: $4 \cdot 8 = 32$, and that gives $5$. If $4738 \cdot 629$ has been multiplied correctly, the digits of the result must lead to $5$ as well.

:::piece check
:::

*The result is right. Change its digits, and try to deceive the check.* One wrong digit is nearly always noticed. With two it can be done.

:::try sees
Why does the check work at all? Compare a number with the sum of its digits.
+++ A hint
What does $1000$ leave on division by $9$?
+++ Ours
$10$, $100$ and $1000$ are each one more than a multiple of $9$. So $4738 = 4 \cdot 1000 + 7 \cdot 100 + 3 \cdot 10 + 8$ differs from $4 + 7 + 3 + 8$ by a multiple of $9$. A number and the sum of its digits leave the same remainder on division by $9$. (The check says $9$ where the remainder is $0$, except for the number $0$ itself. We count $0$ and $9$ as the same.)

And remainders may be multiplied. If $x$ and $y$ leave the remainders $r$ and $s$, then $xy$ and $rs$ differ by a multiple of $9$, for $(9a + r)(9b + s) = 9(\dots) + rs$. So the way through the small numbers must end where the way through the large ones ends.
:::

So the clerk has two ways to the same place. Calculate first and then make small, or make small first and then calculate. We shall write $f(x)$ for the remainder of $x$ on division by $9$. Then
$$f(x + y) = f(x) + f(y), \qquad f(x \cdot y) = f(x) \cdot f(y) ,$$
if one calculates on the right with remainders. The map $f$ is a poor picture of the numbers. It has only nine values for endlessly many of them. But it *goes along with the calculation*, and so a mistake in the calculation can be seen in the picture.

It can be. Which mistakes are not seen?

:::try blind
A clerk writes $y$ instead of the right result $x$. When does the check say nothing? Suppose that there is no reason behind the mistake, so that $x - y$ leaves each of the nine remainders on division by $9$ with the same chance. How often does the check say nothing?
+++ Ours
It says nothing exactly if $x$ and $y$ leave the same remainder, that is, if $x - y$ is a multiple of $9$. What $x$ is does not matter. Of every nine numbers in a row, one is not told apart from $x$. So the check says nothing in one case out of nine.
:::

Look at this answer once more. One might have expected that the check is sharp for some numbers and dull for others. It is not. What it confuses with $0$ is $9, 18, 27, \dots$ and also $-9, -18, \dots$ What it confuses with $x$ is the same row, moved to $x$. *It is equally blind everywhere.* So one has to ask only once.

## Mistakes with a reason

Real mistakes have reasons. The most frequent are a single wrong digit, and two neighbouring digits in the wrong order.

:::try swap
Show that a check by nines never sees that two digits have changed places. Then find a check for the remainder on division by $11$ that is just as easy, and show that it always sees when two different neighbouring digits have changed places.
+++ A hint
On division by $11$ the numbers $1, 10, 100, 1000, \dots$ are very nearly multiples of $11$, on one side or on the other.
+++ Ours
The sum of the digits does not know in which order they stand, so the check by nines is blind to every change of order.

On division by $11$ the number $10$ is as good as $-1$, so $100$ is as good as $1$, $1000$ as good as $-1$, and so on. So one takes the digits from the right, adds the first, subtracts the second, adds the third, and so on. For $629$ this is $9 - 2 + 6 = 13$, and it is as good as $2$. Indeed $629 = 57 \cdot 11 + 2$.

If the digits $a$ and $b$ stand side by side and change places, then one of them loses its sign plus and the other its sign minus. The result changes by $2(a - b)$ or $2(b - a)$. This is a multiple of $11$ only if $a - b$ is, and two different digits are too near to each other for that.
:::

:::try both
Now use both checks. Which mistakes are still not seen? How often do both checks say nothing, if $x - y$ leaves each of the $99$ remainders on division by $99$ with the same chance?
+++ Ours
Those by a multiple of $9$ and of $11$. As the two have no common divisor except $1$, these are the multiples of $99$. So both say nothing in one case out of $99$. Two poor pictures together are as good as one picture with $99$ values, and nobody had to divide by $99$.
:::

:::piece both
:::

*Here a result has been spoilt. Say which check will notice it.* The mistakes are chosen for practice: the four answers are equally frequent. So here one mistake in four gets past both checks, and not one in $99$.

All this uses little about numbers. Let us say what it uses. We have a collection of things that one can put together, such as numbers that one adds. Let us call it a **group** if the following holds. Putting together $x$ and $y$ gives a thing $xy$ of the collection. Brackets do not matter. There is a thing that changes nothing, called $1$. And each $x$ can be undone by some $x^{-1}$, so that $x\,x^{-1} = x^{-1}x = 1$. The order may matter, $xy$ and $yx$ may be different. The whole numbers are a group if "put together" means *add*. Then the thing that changes nothing is $0$, and $-x$ undoes $x$.

A **homomorphism** is a map $f$ from one group to another that goes along with putting together:
$$f(xy) = f(x)\,f(y) \quad\text{for all } x \text{ and } y .$$

It follows that $f(1) = 1$, because $f(1)f(1) = f(1)$, and one can undo one of them. And $f(x^{-1})$ undoes $f(x)$, because together they give $f(1) = 1$.

:::law Equally blind everywhere
Let $f$ be a homomorphism from a group $G$, and let $K$ be the set of all $k$ in $G$ with $f(k) = 1$. Then $f$ confuses $x$ with exactly the elements $xk$, for $k$ in $K$. If $G$ is finite, every value that $f$ takes at all is taken equally often, namely as often as $K$ has elements.
:::

:::try kernel
Prove it. Then use it: a homomorphism from a group with $1000$ elements takes the value $1$ exactly $40$ times. How many different values does it take?
+++ Ours
$f(y) = f(x)$ means $f(x)^{-1}f(y) = 1$, that is $f(x^{-1}y) = 1$. So $k = x^{-1}y$ is in $K$, and $y = xk$. And conversely $f(xk) = f(x) \cdot 1$. Different $k$ give different $xk$, because $x$ can be undone. So as many elements as $K$ has go where $x$ goes.

The $1000$ elements are cut into lots of $40$, one lot for each value. So there are $25$ values.
:::

The set $K$ is called the **kernel** of $f$. It holds what is forgotten. One set, seen from one place, says everything about what $f$ cannot tell apart.

:::answer 0
A first answer, however rough. **What does a homomorphism forget, and what does it keep?** You may think of the clerk.
:::

:::found
- The remainder on division by $9$, which one reads from the digits, as a map that goes along with adding and multiplying
- Two poor checks that are together a good one
- The kernel, and why a homomorphism is equally blind everywhere
:::

# One coin
@ Can a map that forgets nearly everything be of any use?

A clerk is sorry for each mistake that gets through. Now think of somebody who *wants* to forget, and to keep only a very little, but the right thing.

You and a friend are led to a board with $16$ squares, one after the other. On each square lies a coin, heads or tails as somebody pleased. You go in first. You are shown a square, it is the *secret*. Then you must turn over exactly one coin, whichever you like. You leave by another door, and your friend comes in, looks at the board, and has to say which square was the secret. You could agree on something before, but the coins were laid after that.

:::piece coins
:::

*The gold square is the secret. Turn one coin over.* The line below says to which square your friend points when they see the board. You do not know yet how your friend calculates. Can you find out, and can you always make them point to the gold square?

This looks impossible. One coin of sixteen, turned over in a board that you did not choose, and you cannot even choose to turn none. And yet your friend is always right, if both of you know what to do.

:::try friend
Turn over single coins, watch how the answer changes, and find out how your friend calculates. The squares have the numbers $0$ to $15$. Write them with four binary digits.
+++ A hint
Turn a coin over and turn it back. Then do the same with another coin. How does the answer change when the coin on the square $0$ is turned? The coin on $1$? On $8$?
+++ Another hint
Every coin has its own change. It is always the same change, whatever the other coins show. So it looks as if something were *added*.
+++ Ours
Your friend takes the numbers of all squares with heads, writes them in binary, and adds them without carrying: in each place $1 + 1 = 0$. For heads on $3 = 0011$, on $6 = 0110$ and on $9 = 1001$ this gives $1100 = 12$.

If the coin on the square $j$ is turned over, the number $j$ is added once more, or it is taken away. Without carrying the two are the same, because $j + j = 0$. So turning over the coin $j$ always adds $j$ to the answer.
:::

:::try turn
So which coin must you turn over? Why is there always exactly one?
+++ Ours
Let $v$ be the number that the board shows when you come in, and $s$ the secret. You need a $j$ with $v + j = s$, without carrying. As $v + v = 0$, there is exactly one, $j = v + s$. It is one of the numbers $0$ to $15$, because these are all numbers with four binary digits. If the board happens to show $s$ already, then $j = 0$, and you turn over the coin on the square $0$, which adds nothing.
:::

Here is the homomorphism. The boards form a group: put two boards together by turning over, on the first, every coin that shows heads on the second. There are $2^{16} = 65536$ boards. The map $f$ that your friend calculates goes from this group to a group with only $16$ elements, the numbers $0$ to $15$ with addition without carrying. It forgets nearly everything. By the law, each of its $16$ values is taken by $65536 : 16 = 4096$ boards. But it has been *made* so that the sixteen smallest changes of a board give sixteen different values. You do not have to know the board by heart. You only ask what $f$ says of it, and correct that.

## Only some boards

Is it important that there are $16$ squares? With $64$ it goes just as well, with numbers of six digits. What about a board with $12$ squares, or with $100$?

:::try twelve
Suppose that with $n \ge 1$ squares you and your friend have found *some* method, perhaps a very complicated one and without any homomorphism. So your friend has a rule that reads a square from every board, and from each board you can reach every answer by turning over one coin. Show that $n$ is a power of $2$.
+++ A hint
Fix one square $s$. Let $C$ be the set of the boards from which your friend reads $s$. How many boards of $C$ can one reach from a given board by turning over one coin?
+++ Another hint
Exactly one. Now count the pairs of a board and a board of $C$ that differ in one coin, in two ways.
+++ Ours
From a board there are $n$ ways to turn over one coin, and they must lead to $n$ different answers, as every answer has to be possible. So each answer is reached in exactly one way. So from each board exactly one of its $n$ neighbours is in $C$.

Count the pairs consisting of any board and a neighbour of it in $C$. Taking the boards first, one finds one pair for each, so $2^n$. Taking the boards of $C$ first, one finds $n$ neighbours for each, so $n$ times the size of $C$. So $n$ divides $2^n$, and it is a power of $2$.
:::

So for $12$ squares nobody needs to look. And look at what was used: that all answers are taken equally often. With a homomorphism we know this from the law. Here the game itself enforced it.

:::law One coin
On a board with $n \ge 1$ squares there is a method for the two friends exactly if $n$ is a power of $2$. Such a method is to add the numbers of the squares with heads in binary, without carrying.
:::

## What is left is the image

The kernel says what is lost. What remains? The values that are taken. If one forgets the names, then nothing else remains: a value *is* the lot of elements that go there. To multiply two values, take any element from each lot, multiply, and look in which lot the product lies. It does not matter which ones you take, because $f$ goes along with the product.

:::law What is left
Let $f$ be a homomorphism from $G$ with the kernel $K$. The values that $f$ takes are a group, and up to names it can be found in $G$ alone: its elements are the lots $xK$, and the product of the lots of $x$ and $y$ is the lot of $xy$. So two homomorphisms from $G$ with the same kernel have the same values, up to names.
:::

So a homomorphism has no secrets beside its kernel. Whoever knows what it forgets knows what it keeps.

:::read R:dev.grp.homs.first-isomorphism.dividing-out-the-kernel | What does dividing out the kernel leave?
A real line that is wound round a circle, and other cases in which one recognises what is left without multiplying two lots.
:::

:::try balance
Somebody turns over not one coin but two different ones, on two squares that the friend is to name. The board had been prepared with the sum $0$. Can the friend find out which two coins it was? How many possibilities remain, for $16$ squares?
+++ Ours
The friend learns the sum $i + j$ of the two numbers, without carrying, and nothing more. It is not $0$, as $i \ne j$, so the friend sees that something has happened. For each sum $t \neq 0$ there are the pairs $\{i, i + t\}$. The $16$ numbers fall into $8$ such pairs. So there are $8$ possibilities, always, whichever two coins it was. *Equally blind everywhere*, here too.
:::

:::found
- A map that keeps $4$ bits of $16$ and is made so that the sixteen smallest changes lead to sixteen different answers
- Why the board must have $1, 2, 4, 8, 16, \dots$ squares, whatever one invents
- What a homomorphism keeps is known when one knows what it forgets
:::

# A machine with faults
@ What if the rule holds only most of the time?

Up to now the rule $f(xy) = f(x)f(y)$ held without exception. Who would promise us that? Imagine a machine that somebody has built. You type in $x$, and it gives $f(x)$. The builder says that it is a homomorphism. You can ask it some questions, but not all of them, for there are too many.

Here is a small one. On a clock with $100$ hours, from $0$ to $99$, it is to multiply by a fixed number, which you do not know. We write $h(x)$ for the number that it should give, and $f(x)$ for the one that it gives. Some of its answers are wrong, and nobody knows which.

:::piece faulty
:::

*Choose an $x$. The machine gives $f(x)$, and this may be different from $h(x)$. Now ask by detours.* A detour goes over a number $r$ taken by chance: ask for $f(x + r)$ and for $f(r)$, and subtract. (The piece takes each $r$ only once.)

:::try detour
Why is a detour better than the direct question? Suppose that $5$ of the $100$ answers are wrong. You ask the direct question for an $x$ that somebody else has chosen, perhaps out of malice. Or you take a detour. How likely is it in both cases that you learn $h(x)$?
+++ A hint
If $r$ is any of the $100$ numbers with the same chance, what about $x + r$?
+++ Ours
With the direct question it is not a matter of chance. If the machine is wrong at $x$, it is always wrong there, however often you ask.

On a detour $r$ is any number with the same chance, and so is $x + r$. The machine is wrong at $r$ with the chance $\frac5{100}$, and at $x + r$ too. So with a chance of at least $\frac{90}{100}$ both answers are right, and then their difference is $f(x + r) - f(r) = h(x + r) - h(r) = h(x)$. And this holds for *every* $x$, also for one where the machine itself is wrong, so that $f(x) \ne h(x)$. If one takes many detours, each with a new $r$, and believes the majority, one is nearly sure.
:::

So the rule repairs the machine. What stands at one place is also written everywhere else, in other words: at $r$ and at $x + r$. A homomorphism is so rigid that it is not lost when some of its values are.

But wait. Here we have *assumed* that a homomorphism stands behind the machine, and that the machine deviates from it only at a few places. How do we know this? The only thing that we can try is the rule itself. Take $x$ and $y$ by chance, and test whether $f(x)f(y) = f(xy)$.

Say the test nearly always succeeds. Does it follow that there is a true homomorphism that nearly always agrees with the machine? That is not obvious at all. The answers might fit together in small groups and still have nothing to do with one another as a whole.

:::try votes
Let $G$ be a finite group and $H$ any group. Let $f$ be any map from $G$ to $H$, and let the test $f(x)f(y) = f(xy)$ fail for a share $\varepsilon$ of all pairs $(x, y)$. Fix an $x$. Each $r$ in $G$ gives a *vote* for the value at $x$, namely $f(xr)f(r)^{-1}$. Take two votes by chance: from $r$ and from $s$, where each of the pairs $(r, s)$ has the same chance, also those with $r = s$. Show that the two votes agree with a chance of at least $1 - 2\varepsilon$.
+++ A hint
Let the votes come from $r$ and $s$. Write $s = r\,t$, so $t = r^{-1}s$. Which two tests have to do with $f(xr)$, $f(xs)$, $f(r)$, $f(s)$ and $f(t)$?
+++ Ours
Let $t = r^{-1}s$. The first test is $f(r)f(t) = f(s)$, and the second is $f(xr)f(t) = f(xs)$. Different pairs $(r, s)$ give different pairs $(r, t)$. So in the first test $(r, t)$ is any pair with the same chance, and the test fails with the chance $\varepsilon$. In the second one the pair $(xr, t)$ is any pair with the same chance too. So with a chance of at least $1 - 2\varepsilon$ both succeed. Then
$$f(xs)f(s)^{-1} = f(xr)f(t)f(t)^{-1}f(r)^{-1} = f(xr)f(r)^{-1} ,$$
and the two votes agree.
:::

If two votes nearly always agree, nearly all of them must be for the same value. More exactly, let the values have the shares $p_1 \ge p_2 \ge \dots$ among the votes. Two votes agree with the chance $p_1^2 + p_2^2 + \dots$, and this is at most $p_1(p_1 + p_2 + \dots) = p_1$. So $p_1 \ge 1 - 2\varepsilon$. *For each $x$ there is a value that gets at least the share $1 - 2\varepsilon$ of the votes.* If $\varepsilon < \frac14$, this is more than half, and there is only one such value. Call it $\varphi(x)$. This is what the detours find.

:::try majority
Let $\varepsilon < \frac16$. Show that $\varphi$ is a homomorphism, without a single exception.
+++ A hint
You want $\varphi(xy) = \varphi(x)\varphi(y)$. Find one single $r$ for which three votes are the elected ones.
+++ Another hint
For $xy$ let $r$ vote, for $y$ also $r$, and for $x$ let $yr$ vote.
+++ Ours
Take $r$ by chance. The three votes are
$$f(xyr)f(r)^{-1}, \qquad f(yr)f(r)^{-1}, \qquad f(x\,yr)f(yr)^{-1} .$$
The first is a vote for $xy$, the second for $y$, and the third for $x$, given by $yr$, which is any element with the same chance. Each of them differs from the elected value with a chance of at most $2\varepsilon$. As $6\varepsilon < 1$, there is an $r$ for which all three are the elected ones. For this $r$
$$\varphi(x)\varphi(y) = f(xyr)f(yr)^{-1}f(yr)f(r)^{-1} = f(xyr)f(r)^{-1} = \varphi(xy) .$$
The chance was only a way to find the $r$. The equation itself is certain.
:::

:::law Nearly is nearly
Let $f$ be a map from a finite group to a group, and let $f(x)f(y) = f(xy)$ fail for a share $\varepsilon < \frac16$ of all pairs. Then there is a homomorphism $\varphi$ that differs from $f$ for at most the share $\frac\varepsilon{1 - 2\varepsilon}$ of all elements.
:::

:::try near
One thing is missing: that $\varphi$ and $f$ nearly always agree. Prove it.
+++ A hint
Suppose that $f(x) \ne \varphi(x)$. How many $r$ can vote for $f(x)$? And what does it mean that $r$ votes for $f(x)$?
+++ Ours
That $r$ votes for $f(x)$ means $f(xr)f(r)^{-1} = f(x)$, so that the test for the pair $(x, r)$ succeeds. If $f(x) \neq \varphi(x)$, at most the share $2\varepsilon$ of all $r$ does so, because at least $1 - 2\varepsilon$ vote for $\varphi(x)$. So for such an $x$ the test fails for at least the share $1 - 2\varepsilon$ of all $r$. If $\delta$ is the share of these $x$, then the share of the failures among all pairs is at least $\delta(1 - 2\varepsilon)$. So $\delta(1 - 2\varepsilon) \leq \varepsilon$.
:::

Manuel Blum, Michael Luby and Ronitt Rubinfeld had this idea around 1990. They wanted programs that check and repair themselves. One need not know how the program works. If the test says that it seldom fails, there is a homomorphism near to the program, and the detours find it. Only one thing the test cannot tell: whether this is the homomorphism that the builder had in mind. A machine that multiplies by the wrong number, always by the same one, passes every test.

## Where it breaks

Must one really ask for so few failures? What if the test fails in one case out of four?

:::piece table
:::

Here $x$ is an hour on a clock with nine hours, and $f(x)$ is an hour on one with three. The table has a place for each pair $(x, y)$, and the red places are the failures. *Press the values of $f$ and change them. Look for an $f$ with few failures that is far from every homomorphism.*

:::try rounding
What are the homomorphisms here? And here is a map that everybody knows: divide $x$ by $3$ and *round* to the nearest whole number. Which values does it have, how many failures, and how far is it from each homomorphism?
+++ A hint
Write $x = 3a + i$, where $i$ is $-1$, $0$ or $1$. When does rounding spoil a sum?
+++ Ours
A homomorphism is known if one knows $f(1) = c$, for then $f(x) = cx$. There are three, $c = 0, 1, 2$, and they are taken on division by $3$.

Rounding gives $f(0), \dots, f(8) = 0, 0, 1, 1, 1, 2, 2, 2, 0$, where $\frac83$ is rounded to $3$, and $3$ hours are $0$ on the small clock. Let $x = 3a + i$ and $y = 3b + j$. Then $f(x) + f(y) = a + b$, and $f(x + y)$ is the same unless $i + j$ is $2$ or $-2$. This happens for two of the nine pairs $(i, j)$. So the test fails for $18$ of $81$ pairs, for the share $\frac29$.

And it agrees with each of the three homomorphisms at exactly three of the nine places. So it is far from all of them. If the nine values are chosen purely by chance, they agree with a given homomorphism at three places on average, too.
:::

So rounding nearly goes along with addition. It succeeds in seven cases out of nine, and there is no homomorphism behind it. The faults are not faults of a machine. They come back in the same pattern all over the table, and no majority can remove them. (Between $\frac16$ and $\frac29$ our proof says nothing. The example goes back to Don Coppersmith, and [with Michael Ben-Or, Michael Luby and Ronitt Rubinfeld](https://eccc.weizmann.ac.il/report/2004/052/) he studied by a finer proof how far one can go. We shall not need it.)

:::answer 1
**What does a homomorphism forget, and what does it keep?** You have seen one that has forgotten nearly everything and one that has been damaged. What is it that cannot be damaged so easily?
:::

:::found
- To ask by a detour, and to believe the majority
- If the rule holds for more than $\frac56$ of all pairs, a true homomorphism stands behind it
- Rounding, which nearly respects sums and is near to nothing that does
:::

# Nothing alone
@ Can one choose what to forget?

A clerk who knows the kernel knows the check. So let us begin at the other end. We choose something that we want to forget, and look for a homomorphism that does so. For whole numbers this is easy. Who wants to forget $9$ must forget its multiples, and need not forget anything else. Where the order matters it is not so easy.

Take cards in a row. A **move** rearranges the places. The moves of four cards are a group with $24$ elements, those of five cards one with $120$. We write $ab$ for "first $b$, then $a$". Let us now decide that some move is to count as nothing. What else must count as nothing then?

:::piece forget
:::

*Make a move by letting cards change places, and then forget it. Follow what goes with it.* Compare four cards with five.

:::try looks
Suppose that $f(k) = 1$. Show that $f(gkg^{-1}) = 1$ for every $g$. What is $gkg^{-1}$, if $k$ is the exchange of the cards on the first and the second place?
+++ Ours
$f(gkg^{-1}) = f(g) \cdot 1 \cdot f(g)^{-1} = 1$.

The move $gkg^{-1}$ undoes $g$, does $k$, and does $g$ again. If $g$ carries the first place to the place $p$ and the second to the place $q$, then it is the exchange of $p$ and $q$. So whoever counts one exchange as nothing counts them all as nothing. And as every move can be made of exchanges, nothing is left at all.
:::

We call $gkg^{-1}$ a **look** of $k$: the same move, done at other places. A homomorphism that forgets a move forgets all its looks, and all products of what it forgets. That is a first bond between things that seemed to be independent. For four cards there are just four possibilities. One can forget nothing; or the three double exchanges, with "nothing" these are $4$ moves; or the $12$ moves that are made of an even number of exchanges; or all $24$. In the second case six values are left, and they multiply like the moves of *three* things. The three things are the three ways to divide four cards into two pairs. We shall soon see why there are no other possibilities.

We call a move **even** if it can be made of an even number of exchanges, and **odd** if it can be made of an odd number. No move is both. To see this, count the pairs of cards that stand in the wrong order. If two neighbours change places, only their own pair changes, and the count goes up or down by $1$. If the cards on two places at the distance $d$ change places, one can do it by $2d - 1$ exchanges of neighbours, and this number is odd. So each exchange changes the count by an odd number, and the count says whether the number of exchanges was even or odd. One more exchange makes an odd move of each even one, and the other way round. So exactly half of all moves are even. The map that says only "even" or "odd" is a homomorphism with two values.

:::read R:dev.grp.homs.kernel.which-subgroups | Which subgroups are kernels?
Those that contain all looks of their elements, and only those. There one also sees how to find the homomorphism.
:::

With five cards one of the four possibilities is missing. Whatever move one begins with, one ends with $1$, $60$ or $120$.

:::try three
Let there be at least three cards, and let a homomorphism forget one *round of three*, a move that takes the card on $a$ to $b$, that on $b$ to $c$ and that on $c$ to $a$. We write $(a\,b\,c)$ for it. Show that it forgets every even move.
+++ A hint
Which product of two exchanges is a round of three? And how does one make two exchanges that share no card out of rounds of three?
+++ Ours
All rounds of three are looks of one another: choose a $g$ that carries $a, b, c$ to the wanted places. So all of them are forgotten.

An even move is a product of pairs of exchanges. The pair $(a\,b)(b\,c)$ does this: the card on $c$ goes to $b$ and then to $a$, the one on $b$ to $c$, the one on $a$ to $b$. So it is the round $(a\,b\,c)$. And for four different places $(a\,b)(c\,d) = (a\,b)(b\,c) \cdot (b\,c)(c\,d)$, two rounds. Twice the same exchange is nothing. So every even move is a product of rounds of three.
:::

And whoever forgets all even moves and a single odd move $k$ forgets everything. For any other odd move $m$ the move $mk^{-1}$ is even, and $m$ is the product of $mk^{-1}$ and $k$.

:::try pairings
Now four cards. Show that each move rearranges the three ways to divide the cards into two pairs, that all six orders of these three things occur, and which moves are forgotten. Then show that there are only the four possibilities.
+++ A hint
What do the exchanges $(1\,2)$ and $(2\,3)$ do to the three ways? For the second part take a forgotten move other than $1$, and ask of which sort it is.
+++ Another hint
The square of a round of four is a double exchange. What is $(a\,b\,c\,d)$ times $(a\,b)(c\,d)$?
+++ Ours
A move carries two pairs to two pairs, and to do one move after the other means the same for the three ways. So we have a homomorphism to the moves of three things. $(1\,2)$ keeps $12|34$ and exchanges the other two ways. $(2\,3)$ keeps $14|23$ and exchanges the other two. From two different exchanges of three things one can make all six moves. So there are six values, and by the law $24 : 6 = 4$ moves are forgotten. The move $1$ and the three double exchanges keep all three ways, so they are these four.

Now let any homomorphism forget a move $k \ne 1$. There are four sorts. If $k$ is an exchange, everything is forgotten, as we have seen. If it is a round of three, all even moves are forgotten, and then either no odd one or everything. If it is a double exchange, its looks are the other double exchanges, so all three are forgotten. If it is a round of four, $k = (a\,b\,c\,d)$, then its square $(a\,c)(b\,d)$ is forgotten, so all double exchanges are, and also $k \cdot (a\,b)(c\,d) = (a\,c)$. So everything is.

So if anything is forgotten and it is not everything, it is the three double exchanges with $1$, or all even moves.
:::

So everything depends on this: does one get a round of three from *any* move other than $1$? The way is a trick that will be useful again. If $k$ is forgotten, then so is its look $gkg^{-1}$, and so is
$$k\,g\,k^{-1}g^{-1} ,$$
the product of $k$ and a look of $k^{-1}$. This is a **commutator**. It measures by how much $k$ and $g$ fail to change places. If $g$ moves few cards, then so does the commutator, because it is also the product of $kgk^{-1}$, a look of $g$, and $g^{-1}$.

:::try small
Let $k \neq 1$ be a move of at least four cards. It takes the card on $a$ to a place $b \ne a$. Choose a third place $c$, different from $a$, from $b$ and from the place $k(b)$ to which the card on $b$ goes. Let $g = (a\,b\,c)$. Show that $kgk^{-1}g^{-1}$ is not $1$, that it moves cards on at most five places, and that it is even.
+++ A hint
The look $kgk^{-1}$ is the round $(k(a)\ k(b)\ k(c))$, and $k(a) = b$.
+++ Ours
The look $kgk^{-1}$ is the round $(b\ k(b)\ k(c))$. So the product with $g^{-1}$ moves only cards on the places $a$, $b$, $c$, $k(b)$ and $k(c)$. These are at most five. It is a product of two rounds of three, and so it is even.

Were it $1$, then $(b\ k(b)\ k(c))$ would be the round $(a\,b\,c)$. This one takes $b$ to $c$, and the other takes $b$ to $k(b)$. But $c$ was chosen different from $k(b)$.
:::

So we may continue with an even move other than $1$ on five places. There are only three sorts of them: a round of three, two exchanges $(a\,b)(c\,d)$, and a round of all five.

:::try five
Finish the proof. From $k = (a\,b)(c\,d)$ and from $k = (a\,b\,c\,d\,e)$ make a round of three, by a commutator with a suitable round $g$ of three. Where does one need the fifth card?
+++ A hint
For $(a\,b)(c\,d)$ take a round $g$ that contains $a$, $b$ and the fifth place $e$.
+++ Ours
Let $k = (a\,b)(c\,d)$ and $g = (a\,b\,e)$. Then $kgk^{-1} = (b\,a\,e)$, and this is $g^{-1}$. So the commutator is $g^{-1}g^{-1}$, which is $g$, because three times $g$ is nothing. It is a round of three. Without the fifth card this is not possible, and that is why with four cards one can forget the double exchanges alone.

Let $k = (a\,b\,c\,d\,e)$ and $g = (a\,b\,c)$. Then $kgk^{-1} = (b\,c\,d)$, and $kgk^{-1}g^{-1} = (b\,c\,d)(a\,c\,b)$. First $(a\,c\,b)$, then $(b\,c\,d)$: from $a$ to $c$ to $d$, from $d$ to $b$, from $b$ to $a$, and from $c$ to $b$ and back to $c$. It is the round $(a\,d\,b)$.
:::

So whoever forgets any move other than $1$ forgets a round of three, hence all even moves, and with one odd move everything.

:::law All or nothing
Let $n \ge 5$. A homomorphism from the group of all moves of $n$ cards to any group forgets nothing, or exactly the even moves, or everything. The group of the even moves has only homomorphisms that forget nothing or everything.
:::

For the second sentence one has to see that in our proof only even moves were used as $g$, also where we said that all rounds of three are looks of one another. For $n \geq 5$ this can be done: if a $g$ that carries $a, b, c$ to their new places is odd, let two of the other cards change places first. (The library has [the theorem and another proof](A:grp.permutations.an-simple).)

:::try images
Somebody has a machine with four lamps that change places when one presses a button, and there are $120$ buttons. Pressing them follows exactly the moves of five cards: the button of $gh$ has the effect of the button of $h$ and then that of $g$. In how many ways, at most, can the four lamps be rearranged by it?
+++ Ours
This is a homomorphism from the $120$ moves of five cards to the $24$ moves of four lamps. It has at least $5$ elements in its kernel, so it does forget something. So it forgets all even moves or all moves, and takes at most two values. So the machine knows two arrangements at most, although five is only one more than four. Two are possible: let every button of an odd move exchange the first two lamps, and let the other buttons do nothing. The four lamps cannot give a picture of the five cards.

With four cards and three lamps it is different. There a homomorphism takes all six values, as we have seen.
:::

With whole numbers one may forget as much or as little as one likes: multiples of $9$, multiples of $18$, multiples of $90$. Five cards do not let anybody do this. *Either one sees them completely, or one sees a single bit, or nothing.*

:::found
- Whoever forgets a move forgets its looks and all products
- A commutator with a small round makes something small out of everything
- For five cards or more: all, a single bit, or nothing
:::

# Five cups
@ What can a group do that forgets nothing?

It seems a weakness that five cards have no simple pictures. We shall see now that it is a power.

You have four switches, and they stand far apart. A messenger walks from one to another. They cannot remember anything, not even what they have just seen. But they carry a tray with five cups in a row, each of another colour. At each switch they look, and rearrange the cups by a rule that depends on whether this switch is on or off. The list of the switches and of the rules is written down before, and it is the same whatever the switches show. At the end somebody looks how the cups stand, and they know how the cups stood at the beginning. *Can one tell from it whether all switches are on?*

To the messenger every rule is a move of the five cups, and the walk makes one product of moves. We demand more than the question does. This product is to be some fixed $\sigma \ne 1$ if all switches are on, and $1$ in all other cases, whatever they are. We shall need this in order to use one walk as a part of another. (If it is so, a single ball is enough. Put it under a cup that $\sigma$ moves, and look at the end whether it is still at its place.)

:::try one
For one switch this is easy. How? And why does it not simply work to go to the switches one after the other in this way?
+++ Ours
"If it is on, do $\sigma$, otherwise do nothing." For two switches one after the other, first with $\sigma$ and then with $\tau$, the product would be $\tau\sigma$ if both are on, but it would be $\sigma$ if only the first is on, and not $1$. The messenger cannot know at the second switch what was the matter at the first one.
:::

Now remember the commutator. If one of $a$ and $b$ is $1$, then $aba^{-1}b^{-1}$ is $1$ too. Only if both of them do something can something remain.

:::piece program
:::

*Choose three cups for the round $a$ and three for the round $b$.* Whoever goes four times, first to the switch $y$, then to $x$, then to $y$, then to $x$, does $b^{-1}$, $a^{-1}$, $b$, $a$ where the switch is on, and nothing where it is off. Try the four positions of the switches. The threads show where each cup goes.

:::try two
For which choices of the two rounds does it work? When is what remains again a round of three?
+++ A hint
How many cups can the two rounds have in common?
+++ Ours
If only one switch is on, $a$ and $a^{-1}$ cancel, or $b$ and $b^{-1}$ do. If both are on, the commutator remains.

Two rounds of three among five cups share at least one cup. If they share all three, then $b$ is $a$ or $a^{-1}$, they can change places, and nothing remains. 
If they share two, call these two $1$ and $2$, so that $a$ carries $1$ to $2$, and call the third cup of $a$ $3$ and the third cup of $b$ $4$. Then $a = (1\,2\,3)$, and $b$ is $(1\,2\,4)$ or $(1\,4\,2)$. The commutator is $(1\,2)(3\,4)$ in the first case and $(1\,4)(2\,3)$ in the second. So two exchanges remain, whatever the directions are.

If they share exactly one cup, call it $3$, and give the other numbers along the two rounds, so that $a = (1\,2\,3)$ and $b = (3\,4\,5)$. This is always possible. The commutator is $(1\,4\,3)$, a round of three.
:::

:::try four
Now four switches. The product is to be a round of three if all four are on, and $1$ otherwise. How many visits does the messenger make? And how many with $2^k$ switches?
+++ A hint
In the walk for two switches put "the walk for the switches $1$ and $2$" in the place of $a$, and the same for $3$ and $4$ in the place of $b$. What must be checked, so that this is allowed?
+++ Ours
Let $P$ be the walk for the switches $1$ and $2$, and $Q$ the one for $3$ and $4$. The walks that undo them are $P^{-1}$ and $Q^{-1}$, the same visits backwards with the opposite moves. Then $PQP^{-1}Q^{-1}$ makes a commutator if all are on, and otherwise $P$ or $Q$ is $1$, and all cancels.

One must be able to choose what $P$ and $Q$ leave. They are to be two rounds that share one cup. And that is possible: the walk for two switches leaves *some* round of three, and if one renames the cups, it leaves any round that one wants. So the rounds never run out. Every round is a commutator of two rounds.

Each step takes four times as many visits and twice as many switches: $1, 4, 16, \dots$ For $2^k$ switches there are $4^k$ visits, the *square* of the number of switches.
:::

:::law And
Let $n = 2^k$. There is a fixed list of $n^2$ visits to $n$ switches, with a move of five cups for "on" and "off" at each visit, such that all moves together are $1$ if some switch is off, and a certain round of three if all are on.
:::

"Not" costs no visit either. Let a walk leave $\sigma$ if something is true, and $1$ if it is false. Change the last visit, so that $\sigma^{-1}$ is done after it in both cases. Now the walk leaves $1$ if the thing is true, and $\sigma^{-1}$ if it is false. That is a round of three again. And with "and" and "not" one can say everything that can be said about switches. David Barrington showed in 1986 how far this goes. Take a tree of "and", "or" and "not" in which each "and" and each "or" joins two things, and in which each path from the root has at most $d$ of the signs "and" and "or". What it says about the switches can also be said by a messenger with five cups after at most $4^d$ visits.

## Why four cups are worse

:::try calm
Suppose that the messenger has instead of cups a dial, and the moves are turns of it. Or anything else for which $ab = ba$ always holds. Show that then no walk meets our demand for two switches, however long it is and whatever its rules are.
+++ A hint
The order of the visits does not matter now. So collect all that is done at the switch $x$, and all that is done at $y$.
+++ Ours
As all moves can change places, the whole product is $u \cdot v$, where $u$ depends only on the switch $x$, and $v$ only on $y$. Write $u_1, u_0$ and $v_1, v_0$ for "on" and "off". Then
$$u_1v_1 \cdot u_0v_0 = u_1v_0 \cdot u_0v_1 .$$
On the right both products are to be $1$, and so is $u_0v_0$. So $u_1v_1 = 1$. If the walk says nothing in the three other cases, it says nothing if both are on.
:::

Here the demand matters, that the product is $1$ in all other cases. If one only wants to tell whether both switches are on, a dial with three positions is enough. Turn it by one position at each switch that is on. It has gone on by two positions exactly if both are on. But with one switch on it does not stand still, and so this walk cannot be put into another one like a commutator.

So for our demand the messenger needs moves that cannot change places. And here a homomorphism comes into the matter. From *every* group there is a homomorphism to a group in which all things can change places. (At worst it forgets everything.) It sends every commutator $aba^{-1}b^{-1}$ to $1$. Turn this round: whatever is made by "and" can be seen in *no* such picture.

:::try fewercups
Do the trick of the last pages with four cups, and with three. Begin with any moves for a single switch, not only with rounds of three. How often can one put a walk into a walk, and for how many switches does this give what we demand?
+++ A hint
A commutator is an even move. Which moves are commutators of even moves of four cups?
+++ Another hint
Remember what one could forget with four cards.
+++ Ours
*Three cups.* For two switches take the exchanges $a = (1\,2)$ and $b = (2\,3)$. Their commutator is a round of three. But commutators are always even, and the three even moves of three cups are nothing but turns, which can all change places. So the commutators of the next step are $1$. One can treat two switches in this way, and not four.

*Four cups.* With two exchanges that share a cup one gets a round of three for two switches, and by other names for the cups any round of three. Two rounds of three that share two cups leave a double exchange, as we have seen. So one can treat four switches. With eight it ends. The walks for two switches leave even moves. There is a homomorphism that forgets the three double exchanges, and the values that the even moves have there are $12 : 4 = 3$ turns, which can change places. So it forgets the commutator of two even moves, and what the walks for four switches leave is a double exchange or $1$. And double exchanges can change places with one another. So for eight switches nothing is left.

*Five cups.* Every round of three is a commutator of two rounds of three. So the trick never ends. A homomorphism that forgets all commutators forgets every even move here.
:::

So the row of pictures decides. With four cups one finds a picture in which the moves lose a part of their unrest, and what this picture forgets is a smaller group, and there one finds another picture. After three steps all is calm. With five cups one can ask whether a move is even or odd, and there it stops. The even moves have no picture between all and nothing. *What cannot be simplified can be used for calculating.*

:::answer 2
**What does a homomorphism forget, and what does it keep?** Some groups can be forgotten little by little, and others only as a whole. What does this say about what they can do?
:::

:::found
- "And", made of moves, by a commutator
- Five cups that answer a question about any number of switches
- Why the same demand cannot be met where all moves can change places
:::

# Shadows
@ Can something be there and leave no trace in any finite picture?

Until now the picture was given, and we asked what is lost in it. Now take the thing that might be lost, and ask for a picture that shows it.

A whole number other than $0$ always shows somewhere. The number $90$ is $0$ on a clock with $9$ hours, and with $10$. On a clock with $91$ hours it is not. No single clock shows every number, for one with $N$ hours shows $0$ for the number $N$. But for each number other than $0$ there is a clock that shows it: take one with more hours than the number has, without its sign. So finitely many hours are enough for each. Let us call a homomorphism to a *finite* group a **shadow**. Does everything that is not $1$ have a shadow that is not $1$?

:::try fractions
Take the fractions, all of them, positive and negative, with addition. Show that every one of their shadows is dark: a homomorphism from this group to a finite group sends every fraction to the thing that changes nothing.
+++ A hint
In a group with $N$ elements any element, put together $N$ times with itself, gives $1$.
+++ Another hint
Every fraction can be divided by $N$.
+++ Ours
Let the finite group have $N$ elements. For each fraction $x$ let $y = \frac xN$. Then $x = y + y + \dots + y$, with $N$ terms, and so $f(x) = f(y)^N = 1$. (That $h^N = 1$ holds in a group with $N$ elements is [a theorem of Lagrange](A:grp.cosets.order-of-element-divides).)
:::

So there is a group, a very ordinary one, of which nothing whatever gets through. It is not that the pictures are poor. The fractions are too soft. Each can be divided by everything, and in a finite world nothing survives that.

Now to the opposite end, to a group in which there are no rules at all.

## Words

Take two letters $a$ and $b$, and two more that undo them, $a^{-1}$ and $b^{-1}$. Write words, such as $a\,b\,a^{-1}b^{-1}$. If $a$ and $a^{-1}$ stand side by side, in either order, or $b$ and $b^{-1}$, they may be struck out, and such a pair may also be put in anywhere. That is the *only* rule. Two words that become one another by such steps count as the same. Words are put together by writing them one after the other. This is a group, and the empty word is its $1$. A word is undone by reading it backwards and replacing each letter by its opposite. We shall see below that a word in which nothing can be struck out, and which is not empty, is not $1$ here.

If somebody chooses two elements in any group, and calls them $a$ and $b$, there is a homomorphism from this group to that one. It sends each word to what the word gives there. So the question becomes: *is there an equation in two letters that holds in all finite groups, apart from those that hold by striking out?* It might be $abab = baba$, or something with a thousand letters.

:::piece word
:::

*Write a word, from right to left.* Each new letter leads one step on, from the last point to a new one. Only if it is the opposite of the letter before it, both are struck out, and the way becomes one step shorter.

:::try path
Explain the picture. For a word with $n$ letters in which nothing can be struck out, find a move $a$ and a move $b$ of the $n + 1$ points $0, 1, \dots, n$, such that the word carries the point $0$ to the point $n$.
+++ A hint
Let the first letter from the right carry $0$ to $1$, the next one $1$ to $2$, and so on. If a letter is $a^{-1}$ and carries $i - 1$ to $i$, what does $a$ do?
+++ Another hint
It must not happen that $a$ is asked to carry one point to two different ones, or two points to one. When would that happen?
+++ Ours
If the letter number $i$ from the right is $a$, we demand that $a$ carries $i - 1$ to $i$. If it is $a^{-1}$, we demand that $a$ carries $i$ to $i - 1$. In the same way for $b$.

Is $a$ asked for two things at the point $i$? Only the letters number $i$ and $i + 1$ have to do with this point. If $a$ is to carry $i$ both to $i - 1$ and to $i + 1$, then these letters are $a^{-1}$ and $a$, side by side, and they could have been struck out. If $a$ is to carry both $i - 1$ and $i + 1$ to $i$, they are $a$ and $a^{-1}$, and the same holds.

So $a$ is told where some points go, and they go to different points. As many points are left over as goals. Give each remaining point one of the remaining goals, in any way. Then $a$ is a move of the $n + 1$ points. Do the same for $b$. The word carries $0$ to $1$, to $2$, and at last to $n$. So it is not $1$.
:::

:::law No equation for all
For each word in $a$ and $b$ with $n \ge 1$ letters, in which nothing can be struck out, there are two moves of $n + 1$ cards for which this word does not give $1$.
:::

If a pair is struck out of a word or put in, the move that the word gives does not change. So such a word is not $1$ in the group of words either, and the group is seen completely by its shadows. Each word that is not $1$ there is seen by some finite group, and a small one at that. No single finite group sees them all. If it has $N$ elements, the word $a^N$ gives $1$ in it, whatever $a$ is.

There is a use for this. Suppose that a group is given by letters and by a finite list of rules, words that shall be $1$. Somebody asks whether a certain word is $1$ in it. One person begins to write down everything that follows from the rules. If the word is $1$, this will come to light some day. A second person goes through all finite groups and all ways to choose elements that obey the rules, and looks for one in which the word is not $1$. If every element of the group other than $1$ has a shadow that is not $1$, then one of the two will be finished some day, and the question is decided. For groups in general there is [no method at all](A:grp.undecidable.novikov-boone).

## Four in a circle

So one would like to know which groups are seen by their shadows. Here is one that behaves badly, though its rules are short. Four elements stand in a circle, and each of them makes the next one, when it looks at it, twice as fast:
$$a\,b\,a^{-1} = b^2, \qquad b\,c\,b^{-1} = c^2, \qquad c\,d\,c^{-1} = d^2, \qquad d\,a\,d^{-1} = a^2 .$$

:::try circle
Suppose that four elements of a *finite* group obey these rules. Show that all four are $1$.
+++ A hint
If one of them is $1$, all are. Otherwise each of them has an *order*: the smallest $m \ge 1$ with $b^m = 1$. Take the smallest prime $p$ that divides one of the four orders. Say it divides the order of $b$.
+++ Another hint
If $a$ looks $k$ times, $a^k b\,a^{-k} = b^{2^k}$. Let $k$ be the order of $a$. What follows for the remainder of $2^k$ on division by $p$?
+++ Ours
If $a = 1$, then $b = b^2$, so $b = 1$, and in the same way $c$ and $d$. The circle has no beginning, so this holds for each of the four.

Now suppose that none is $1$. Let $p$ be the smallest prime that divides one of the orders. We may say that it divides the order of $b$. Let $k$ be the order of $a$. From $a^kb\,a^{-k} = b^{2^k}$ we get $b = b^{2^k}$. So the order of $b$ divides $2^k - 1$, and so does $p$. In particular $p \neq 2$.

Let $t$ be the smallest number $\geq 1$ for which $2^t$ leaves $1$ on division by $p$. Then $t$ divides $k$. It also divides $p - 1$, because $2^{p-1}$ leaves $1$, by Fermat's theorem. And $t > 1$, as $2$ does not leave $1$. So $t$ has a prime factor $q$. It divides $k$, the order of $a$, and it is at most $p - 1$. So $q$ is a prime smaller than $p$ that divides one of the four orders. There is none.
:::

:::law Four in a circle
If four elements of a finite group obey $aba^{-1} = b^2$, $bcb^{-1} = c^2$, $cdc^{-1} = d^2$ and $dad^{-1} = a^2$, all four are $1$.
:::

A prime is chased round the circle, and with each step it must become smaller.

Then perhaps the four are always $1$, in every group? No. [Graham Higman showed in 1951](https://en.wikipedia.org/wiki/Higman_group) that there is an infinite group in which these rules hold and the four elements are not $1$. It was the first infinite group, given by finitely many letters and rules, that has only dark shadows. There it is, and seen from any finite world there is nothing. With *three* in a circle, by the way, the elements are always $1$, [also in infinite groups](A:grp.free.higman-three-generators-trivial).

:::found
- Each whole number other than $0$, and each word that cannot be struck out completely, is seen by some finite picture
- No fraction is seen by any
- Two searches of which one must end, if the shadows show everything
- Four elements in a circle that are all $1$ in every finite group
:::

# Your turn
@ What is forgotten here?

In each of these problems there is a map that goes along with something, or one that nearly does. Find it, and ask what it forgets.

## Four problems

:::try product
**A clerk for large tables.** Two tables $A$ and $B$ of numbers with $n$ rows and $n$ columns have been multiplied. That took about $n^3$ multiplications, and the result is said to be $C$. All numbers are remainders on division by a prime $p$. Find a check that needs only about $3n^2$ multiplications, and that notices each wrong result with a chance of at least $1 - \frac1p$.
+++ A hint
Do not calculate $AB$. What can one do quickly with a table? Multiply it by a single column.
+++ Another hint
Take a column $r$ by chance and compare $A(Br)$ with $Cr$. For which $r$ does one not see the mistake?
+++ Ours
Choose the $n$ entries of a column $r$ by chance. Calculate $Br$, then $A(Br)$, and $Cr$. Each takes $n^2$ multiplications. If $C = AB$, then $A(Br) = Cr$.

Let $C \neq AB$, and let $D = AB - C$. One sees nothing if $Dr = 0$. The columns are a group with $p^n$ elements, by addition, and $r \mapsto Dr$ is a homomorphism. As $D$ is not $0$, some column $r$ has $Dr \ne 0$. So the kernel is not everything. By the law the number of its elements divides $p^n$, so it is at most $p^{n-1}$. So at most the share $\frac1p$ of all $r$ overlooks the mistake. If one repeats the check with a new $r$, chosen without regard to the first, the chance to overlook it twice is at most $\frac1{p^2}$.

This idea of Rūsiņš Freivalds is the clerk again. The map $D \mapsto Dr$ goes along with adding tables, and it forgets much. But a table other than $0$ is forgotten for at most the share $\frac1p$ of all $r$.
:::

:::try squares
**Two that are not, and their product.** Let $p$ be an odd prime. Show that exactly half of the remainders $1, \dots, p - 1$ are squares, and that the product of two of them that are not squares is a square. Now let $N = pq$ with two different odd primes, and take the remainders on division by $N$ that have no common divisor with $N$ except $1$. Which part of them are squares? Find two that are not squares and whose product is not a square either, for $N = 15$.
+++ A hint
$x \mapsto x^2$ is a homomorphism of the group of these remainders with multiplication. What is its kernel?
+++ Ours
The remainders $1, \dots, p-1$ are a group with multiplication: if $x$ is one of them, the products of $x$ with $1, \dots, p-1$ are all different and not $0$, so one of them is $1$, and $x$ can be undone. And $f(x) = x^2$ is a homomorphism. $x^2 = 1$ means that $p$ divides $(x - 1)(x + 1)$, so $x$ is $1$ or $-1$. So the kernel has two elements, and by the law there are $\frac{p-1}2$ values. The squares cut the group into two lots, the squares and the others. Let $u$ be no square. The products of $u$ with the squares are no squares, and they are half of all, so they are *all* that are not. So another one is $uv$ with a square $v$, and $u \cdot uv = u^2v$ is a square.

On division by $N$ a remainder is known by its remainders $r$ on division by $p$ and $s$ on division by $q$, and all pairs occur. So $x^2 = 1$ has four solutions, $r = \pm1$ and $s = \pm1$, and only a quarter are squares. Now there are four lots, and two lots that are not the squares need not give the squares. For $N = 15$ these remainders are $1, 2, 4, 7, 8, 11, 13, 14$, and the squares are $1$ and $4$. The product $2 \cdot 7 = 14$ is no square.
:::

:::try threequarters
**Three quarters.** Let $f$ be a homomorphism from a finite group $G$ to itself, and let $f(x) = x^{-1}$ for more than three quarters of all $x$. Show that in $G$ all elements can change places, and that $f(x) = x^{-1}$ for all $x$. Find a group and a homomorphism for which it is exactly three quarters.
+++ A hint
Let $S$ be the set of these $x$. Take $a$ in $S$. For how many $x$ are both $x$ and $ax$ in $S$?
+++ Another hint
For these $x$ calculate $f(ax)$ in two ways. And if some elements of $G$ form a group by themselves and are more than half, what then?
+++ Ours
Fix $a$ in $S$. Less than a quarter of all $x$ is not in $S$, and for less than a quarter $ax$ is not in $S$. So for more than half of all $x$ both are. Then $f(ax) = (ax)^{-1} = x^{-1}a^{-1}$, and $f(a)f(x) = a^{-1}x^{-1}$. So $x^{-1}a^{-1} = a^{-1}x^{-1}$, and $x$ and $a$ can change places.

The elements that can change places with $a$ form a group $H$. The number of its elements divides that of $G$, for the lots $xH$ cut $G$ into parts of equal size. As it is more than half, it is all. So each $a$ in $S$ can change places with everything. The elements that can do this form a group too, and it contains $S$, so it is all of $G$. Now $f(x) = x^{-1}$ holds for a set of $x$ that is a group, since $(xy)^{-1} = x^{-1}y^{-1}$. It is more than half, so it is everything.

*Exactly three quarters.* Take the eight moves by which a square fits its hole, and $f(x) = x$. Then $x = x^{-1}$ holds for doing nothing, for the half turn and for the four flips, so for $6$ of $8$.
:::

:::try curve
**Repairing a parabola.** On division by a prime $p > 3$ somebody has a program for a polynomial $P(x) = \alpha x^2 + \beta x + \gamma$, whose coefficients are not known to you. The program is wrong for at most one $x$ in twenty. This $P$ is in general no homomorphism. Find a detour all the same, with which one learns $P(x)$ for *every* $x$, with a chance of at least $\frac{17}{20}$ at each attempt.
+++ A hint
For a polynomial of degree $1$ one has $P(x) = 2P(x + r) - P(x + 2r)$. What is it for degree $2$?
+++ Another hint
Take the differences of the values at $x, x + r, x + 2r, x + 3r$, then the differences of the differences, and once more.
+++ Ours
With each step of taking differences the degree in $x$ becomes smaller by at least one, or nothing but $0$ is left. A polynomial of degree at most $2$ has first differences of degree at most $1$, constant second differences, and third differences $0$:
$$P(x + 3r) - 3P(x + 2r) + 3P(x + r) - P(x) = 0 .$$
So $P(x) = 3P(x + r) - 3P(x + 2r) + P(x + 3r)$. Take $r$ by chance among all $p$ remainders. As $p > 3$, the numbers $1$, $2$ and $3$ have inverses, and so $x + r$, $x + 2r$ and $x + 3r$ are, each for itself, any number with the same chance. Each is one of the wrong places with a chance of at most $\frac1{20}$. So with a chance of at least $1 - \frac3{20}$ all three answers are right.

For a degree of at most $d$ the same detour takes $d + 1$ questions and a prime $p > d + 1$, and it succeeds with a chance of at least $1 - \frac{d + 1}{20}$. The homomorphisms of the clock with $p$ hours to itself are among these polynomials: they are $x \mapsto \beta x$. What makes the repair possible is a law that binds few values together and holds everywhere.
:::

## Still open

**Four cups.** With four cups one can also find out whether all $n$ switches are on. One must walk differently, and longer. [Armin Weiß has shown](https://arxiv.org/abs/2002.10145) that a number of visits of the size $2^{c\sqrt n}$ is enough, with some constant $c$. For three cups David Barrington, Howard Straubing and Denis Thérien had shown in 1990 that there the number must grow like a power $2^{cn}$ with a $c > 0$. This holds even if one drops our demand and only wants to tell from the cups, in any way, whether all switches are on. In this sense they conjectured that with every group that can be calmed step by step the number of visits must grow faster than any power of $n$. For four cups, as far as we know, this is not proved.

**When the test mostly fails.** We needed a test that nearly always succeeds. Suppose that we only know that it succeeds for at least one pair in a hundred, for a map from boards to boards such as those with the coins. Is there a homomorphism behind it? There is one that agrees with the map on a share of the places, and how small this share can be depends only on the hundred, and not on the size of the boards. Katalin Marton had a famous conjecture on sets of boards that give few new boards when they are put together. Timothy Gowers, Ben Green, Freddie Manners and Terence Tao [proved it in 2023](https://arxiv.org/abs/2311.05762), and they deduce this: if the test succeeds for at least the share $\frac1K$ of all pairs, some homomorphism agrees with the map on at least the share $\frac1{(2K)^C}$ of all places, with a fixed power $C$. What the best power is remains open.

:::answer 3
**What does a homomorphism forget, and what does it keep?** Give your answer for the last time. Say what decides it, what must be forgotten together, and what happens to a rule that is only nearly kept.
:::

:::ours
**Our answer.** It forgets its kernel, and the same amount everywhere. Two things look equal in the picture exactly if they differ by something in the kernel. So it is enough to know what goes to $1$. The rest is kept, completely: the picture is the group of the lots, and nothing else can be in it.

One cannot choose freely what to forget. With a move one forgets its looks and all products, and the more things fail to change places, the more goes with it. Some groups can be simplified step by step, and the steps can be seen in what they are able to calculate. Others are kept as a whole or lost as a whole.

The rule $f(xy) = f(x)f(y)$ holds a map so tightly that it can be repaired if a few of its values are wrong. If it holds nearly always, something stands behind it for which it holds always. But "nearly" has a border, and rounding is beyond it.

And there are things that no finite picture shows. A homomorphism is a way of looking. That one sees nothing in any of them does not mean that nothing is there.
:::

:::found
- A check for large tables, half of all squares, and a rule for three quarters
- How to repair a program that calculates a parabola
- Where the border runs between what is known and what is not
:::
