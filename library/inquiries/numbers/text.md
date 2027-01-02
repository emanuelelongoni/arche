title: Half a move ahead
question: How are the numbers made?
design: numbers
needs: whole numbers and fractions, induction, a first idea of real numbers and of limits
colour: #84332a
form: chapters

# Pulling sticks
@ By how much can one be ahead?

Lia and Rob sit in front of a few sticks. They stand on the ground, one upon the other, in rows that go straight up. Some are Lia's, and some are Rob's. They move in turn. A move consists in pulling out *one of one's own* sticks, and whatever stood above it in the same row falls and is gone. Whoever has to move and cannot has lost.

There is no luck in it, and nothing is hidden. The game always ends, since every move takes away at least one stick.

:::piece play
:::

*You are Lia, and Rob plays as well as one can.* Choose who begins. At which positions can you win?

Let us write a row from the ground upwards, with $L$ for a stick of Lia's and $R$ for one of Rob's. So $LR$ is a stick of Lia's with one of Rob's on top.

:::try simple
Who wins if only the two rows $L$ and $R$ are there, each with one stick? Who wins with $LL$ and $R$? Does it matter who begins?
+++ Ours
With $L$ and $R$ each has exactly one move. Whoever begins has made it, then the other makes the other one, and then the first has none. So *whoever begins loses*.

With $LL$ and $R$ Lia can make two moves if she always takes the upper stick first, and Rob can make one. So Lia wins, whoever begins. She is ahead by one move.
:::

As long as no row is mixed, one only has to count. Each has as many moves as sticks. Now take the row $LR$.

Lia wins it. If she begins, she takes the lower stick, and everything is gone. If Rob begins, he takes the upper stick, and she takes the other. So she is ahead. By how much? It cannot be a whole move, for beside the row $R$, which is one move for Rob, she loses. If she begins, she takes her only stick, and Rob still has his. If he begins, he takes the stick on top of hers, she makes her last move, and he still has the row $R$.

So Lia is ahead in $LR$, but by less than one move. How can that be measured? Put *two* such rows beside one move of Rob's.

:::try half
Three rows: $LR$, $LR$ and $R$. Show that whoever begins loses.
+++ A hint
If Lia begins, she has only one kind of move. Which answer leaves each with one move?
+++ Another hint
Rob can begin in two ways. He can take the row $R$, or a stick on top of one of Lia's.
+++ Ours
If Lia begins, she takes the lower stick of one of the rows $LR$. Now $LR$ and $R$ are left. Rob takes the upper stick of $LR$. Then $L$ and $R$ are left, and Lia has to move. She loses.

If Rob begins with the stick on top of an $L$, then $L$, $LR$ and $R$ are left. Lia takes the lower stick of $LR$. Again $L$ and $R$ are left, and now Rob has to move. He loses. If Rob begins with the row $R$, only the two rows $LR$ are left. Lia takes one of them away, he takes the upper stick of the other, and she takes the last one. He loses.
:::

Two rows $LR$ together are worth exactly as much as one move. So one such row is worth *half a move*.

Nobody has divided anything here. There is no half stick, and nobody makes half a move. Still the word "half" says something exact: two of them balance one. Perhaps it says it better than the fraction does, for $\frac12$ is a sign that we agreed on, and the two rows really stand there.

:::try quarter
Find a row that is worth a quarter of a move. How would you test it?
+++ A hint
One more stick of Rob's makes things worse for Lia.
+++ Ours
$LRR$. To test it, put two of them beside $RL$, the row $LR$ with exchanged owners. If whoever begins loses, then two rows $LRR$ are worth as much as one $LR$.

Suppose for example that Lia begins with the lowest stick of an $LRR$. Then Rob takes the uppermost stick of the other one. Now $LR$ and $RL$ are left, and Lia has to move. Whatever she does in one of them, Rob does the same in the other, with the roles exchanged. So she loses. The other beginnings are not more difficult, but there are several, and one soon wishes for a better way than going through them.
:::

And there is something more serious. When we say "is worth", we have made a promise. If two positions are worth the same, then it should not matter which of the two one has before one, whatever else stands on the table. That is not obvious at all. It is the first thing that we have to prove.

:::answer 0
**How are the numbers made?** You know many: $3$, $-2$, $\frac12$, $\sqrt2$. Where do they come from? Give a first answer, however rough.
:::

# The copycat
@ When are two positions worth the same?

From now on a *position* need not consist of sticks. It is anything in which Lia has some moves and Rob has some moves, each of them leads to another position, and every play comes to an end. Chess is not one of them, for the sake of the draws. But whatever is such a game can be put beside the sticks: two positions beside each other, $G$ and $H$, make a new one, and a move consists in moving in *one* of the two. We write $G + H$ for it. And $-G$ is the same as $G$ with exchanged roles: all sticks change their owner.

:::piece copy
:::

*On the left there is a position, and on the right its mirror image.* Begin with any stick, of Lia's or of Rob's. The other one answers.

:::try mirror
Show that in $G + (-G)$ whoever begins loses, whatever $G$ is.
+++ Ours
The other one copies. If the first one moves in one of the two halves, the other makes the same move in the other half, where the roles are exchanged, so the move is allowed there. After that the halves are mirror images again. So the one who copies always has an answer. Since the play ends, it is the first one who at some time has no move.
:::

Somebody who knows nothing about a game can play it like this and not lose. They only need the mirror image on the same table, and the second move.

If Lia wins a position although Rob begins, we write $G \ge 0$. So $G \ge 0$ means that she is not behind. If Rob wins although Lia begins, we write $G \le 0$. If both are true, whoever begins loses, and we write $G = 0$. And now the definition on which everything rests:

> $G \ge H$ means that $G + (-H) \ge 0$.
> Lia prefers $G$ to $H$, or finds it as good, if she does not lose when she gets $G$ and has to give Rob a mirror image of $H$, and he begins.

Also $G = H$ means that in $G + (-H)$ whoever begins loses. With this, $LR + LR = L$ is what we have proved.

Is it an *order*? If $G$ is as good as $H$, and $H$ as good as $K$, is then $G$ as good as $K$? Nobody has compared $G$ and $K$. One has to get a way of playing out of two others.

:::try sides
Let $G \ge 0$ and $H \ge 0$. Show that $G + H \ge 0$.
+++ Ours
Rob begins. Lia answers every move of his in the part in which he has made it, as she would if that part stood alone. There she always has an answer, because in each part he is the one who began. So she never runs out of moves before he does.
:::

:::try spare
Let $X + Z \ge 0$, and let $Z = 0$, so that in $Z$ alone whoever begins loses. Show that $X \ge 0$. In words: a position that is worth nothing may be taken off the table.
+++ A hint
Lia plays $X$ against Rob, and imagines that $Z$ stands beside it. What does she do if her good answer is a move in $Z$?
+++ Another hint
In $Z$, if Lia moves first, Rob has a good answer. She may play it for him, in her head.
+++ Ours
Rob begins in $X$. Lia imagines $Z$ beside it, and looks for her winning answer in $X + Z$. If it lies in $X$, she plays it. If it lies in $Z$, she makes this move only in her head. Then she makes in her head also Rob's best answer in $Z$, which exists, because in $Z$ whoever begins loses. After these two moves Lia is still the one who wins $X + Z$ and has to answer, and in $Z$ it is again so that she would lose if she began. So she looks again. Since $Z$ comes to an end, she finds at some time an answer in $X$, and plays it.

So she always has an answer, and Rob runs out of moves.
:::

:::law Ahead is an order
For all positions $G \ge G$. If $G \ge H$ and $H \ge K$, then $G \ge K$. If $G \ge H$, then $G + K \ge H + K$. Positions that are equal may replace each other, in any company, without a change in who wins.
:::

*Proof.* $G \ge G$ is the copycat. If $G + (-H) \ge 0$ and $H + (-K) \ge 0$, then all four together are $\ge 0$. Among them are $-H$ and $H$, and together these are worth nothing. Take them off the table, and $G + (-K) \ge 0$ is left. For the sum put $K$ and $-K$ beside $G + (-H)$.

Let $G = H$. If Lia wins $G + K$ when Rob begins, then $H + K \ge G + K \ge 0$, and she wins $H + K$ as well. The same is true for Rob. And "Lia wins when she begins" means only that Rob does not win when she begins. So all four questions have the same answers for $G + K$ and for $H + K$. $\square$

So "worth the same" is a good word, and we may calculate. From $A = B$ and $C = D$ it follows that $A + C = B + D$, the order of the parts does not matter, and $G - G = 0$. All the laws of adding and taking away hold, and not one of them had to be calculated. They are ways of playing.

:::read R:dev.set.numbers.laws.same-step | Why is m + n = n + m?
For the whole numbers the same law has to be proved step by step, because there the sum is defined step by step. Here it is the remark that two rows may change places on the table.
:::

What is still missing is a *number*. Not every order is made of numbers. Could it happen that in some position whoever begins *wins*? Then it would be neither $\ge 0$ nor $\le 0$. We shall see that this does not happen with sticks. And we shall see where it does.

# Every row is a number
@ How much is a row worth?

Here is a rule that one can guess after a few trials.

> The lowest stick counts $1$, and so does each one above it as long as the owner does not change. From the first change on, each stick counts half as much as the one below it. Lia's sticks are added, and Rob's are taken away.

So $LR$ is $1 - \frac12 = \frac12$, and $LRR$ is $1 - \frac12 - \frac14 = \frac14$. And $LLRL$ is $1 + 1 - \frac12 + \frac14 = \frac74$.

:::piece row
:::

*Build a row, stick by stick.* Each new stick is a step on the line, to the right for Lia and to the left for Rob. Try to come to $\frac58$.

:::law The value decides
Let finitely many rows of sticks stand on the table, and let $v$ be the sum of their values. If $v > 0$, Lia wins, whoever begins. If $v < 0$, Rob wins. If $v = 0$, whoever begins loses.
:::

Two things have to be shown. First, that every move costs something. And second, that one can move so cheaply that one does not throw away a lead.

:::try cost
Show that each move of Lia makes the sum smaller.
+++ A hint
She loses her stick, but also everything above it, and there Rob's sticks may stand. What is the most that the ones above it can be worth for him?
+++ Ours
Let her stick count $s$.

If the owner has changed already below it, then the sticks above it count $\frac s2, \frac s4, \dots$, and these are finitely many. Even if all are Rob's, together they are less than $s$. So she loses more than she gets rid of.

If all the sticks below it are hers, then it counts $1$. Above it there are perhaps more sticks of hers that count $1$, and then, after the first change, sticks that count $\frac12, \frac14, \dots$, which together are less than $1$. So again the whole that falls is worth more than $0$ for her.
:::

:::try cheapest
Let $v > 0$. Show that Lia has a move after which the sum is still $\ge 0$.
+++ A hint
Let $2^{-m}$ be what the smallest stick on the table counts. Then $v$ is a multiple of $2^{-m}$. So it is enough to find a move that costs *exactly* $2^{-m}$.
+++ Another hint
Look at a row whose top stick counts $2^{-m}$. If it is Lia's, she takes it. If it is Rob's, go down to her highest stick.
+++ Ours
If $m = 0$, no row is mixed. Then $v$ is the number of Lia's sticks minus that of Rob's, so she has one, and she takes the top one of a row. This costs $1$.

Let $m \ge 1$, and take a row whose top stick counts $2^{-m}$. In this row the owner changes at least once. If the top stick is Lia's, taking it costs $2^{-m}$. Otherwise the top of the row consists of $r$ sticks of Rob's that stand on one of Lia's. They count $2^{-m}, 2 \cdot 2^{-m}, \dots, 2^{r-1} \cdot 2^{-m}$ from above, and hers counts $2^r \cdot 2^{-m}$. If she takes it, she loses
$$\left(2^r - (1 + 2 + \dots + 2^{r-1})\right) \cdot 2^{-m} = 2^{-m} .$$
As $v$ is a positive multiple of $2^{-m}$, at least $0$ is left.
:::

*Proof of the theorem.* Let $v \ge 0$ and let Rob begin. His move makes the sum larger, by the first task with exchanged roles. So it is now greater than $0$, and by the second task Lia has a move after which it is $\ge 0$. So she always has an answer. As the play ends, Rob loses. If $v > 0$ and Lia begins, she moves so that the sum stays $\ge 0$, and then it is Rob's turn, and he loses as before. For $v \le 0$ exchange the roles. $\square$

Look at what the proof says to Lia: *pull at a smallest stick, and if it is not yours, at your stick that carries it*. That is all one has to know to play perfectly.

So $G \ge H$ for two rows means the same as the order of their values, and two or three or a hundred rows can be added by adding their values. And no number is missing among those with a denominator $2, 4, 8, \dots$:

:::try names
Show that every fraction whose denominator is a power of two, positive, negative or zero, is the value of exactly one row. The empty row has the value $0$.
+++ A hint
You want to get to $x$, and you stand at $0$. In which direction must the first step go? And all the others?
+++ Another hint
What can the sticks above a certain one change at most?
+++ Ours
*At most one.* Look at the sticks above a certain height. Their sum has the sign of the lowest of them. For if this one counts $s$, then, as we have seen, it is stronger than everything above it. So, if one stands at a number $y$ and wants to get to $x$, the next stick has to be Lia's if $y < x$ and Rob's if $y > x$, and there must be no further stick if $y = x$. So $x$ leaves no choice.

*At least one.* Let $x > 0$, walk like this, and go in steps of $1$ until $x$ is reached or passed for the first time. If one has passed it, the distance is less than $1$. Now the steps are $\frac12, \frac14, \dots$, always towards $x$. If before a step of length $s$ the distance is less than $2s$, then after it the distance is less than $s$. So after the step of length $2^{-n}$ one is less than $2^{-n}$ away from $x$. If $2^n$ is the denominator of $x$, then the distance is a multiple of $2^{-n}$. So it is $0$ at the latest then.
:::

So a number is a row of decisions: more, more, less, more. Each row is a number, and each such number has one name. What was "a half" in the last chapters, a thing of which two balance one, has become a place on a line.

:::piece balance
:::

*Four rows stand on the table.* Build a fifth with which whoever begins loses.

And which number is missing? One third. Three equal rows never balance one stick of Rob's, for three times a fraction with denominator $2^n$ is never $1$. Is there something in the game that is worth a third of a move?

:::answer 1
Numbers have come out of a game in which nobody mentioned them. **How are the numbers made?** What did one need for it, and what not?
:::

# The simplest in between
@ What is a position worth if one knows only what the moves lead to?

Forget the sticks for a moment. Lia has a position before her of which she knows only this: if she moves, it becomes worth $0$, and if Rob moves, it becomes worth $1$. How much is it worth now?

One wants to say $\frac12$, as it lies in the middle, and this is right, since the row $LR$ is such a position. Now let her move lead to $0$ and his to $\frac14$. The middle is $\frac18$, and again it is right. Then let her move lead to $2$ and his to $7$. Is it worth $4\frac12$?

:::piece between
:::

*Choose what Lia's move leads to, and what Rob's move leads to.* The place in between that belongs to the position is marked.

It is $3$, and not $4\frac12$. Where the position would be worth $\frac12$, it is not because of the middle. It is because $\frac12$ is the number with the *shortest row* among all between $0$ and $1$.

:::try shortest
Let $a < b$ be two numbers. Show that among the rows with a value strictly between $a$ and $b$ there is exactly one that is shorter than all the others. Call its value the *simplest* number between $a$ and $b$.
+++ A hint
Suppose that two rows of the same length lie in between. Go up from the ground to the first place where they differ.
+++ Ours
There are such rows, since between two numbers there is always a fraction with denominator $2^n$, if $n$ is large. Take a shortest one. Suppose that there is another one of the same length. Up to some height they are equal, and then one goes on with $L$ and the other with $R$. Let $p$ be what they have in common. All that comes above $p$ has the sign of the first stick. So one of the two is larger than $p$, and the other smaller. So $p$ lies between them, hence between $a$ and $b$, and its row is shorter. That cannot be.
:::

:::law The simplest number
Suppose that in a position all of Lia's moves lead to numbers and all of Rob's moves lead to numbers, and that each of hers is smaller than each of his. Then the position is equal to the simplest number that is larger than all of hers and smaller than all of his.
:::

Here each of them has finitely many moves, a number is a fraction with a power of two below, and if one of the two has no move, the condition on that side is dropped.

*Proof.* Let $G$ be the position and $x$ the simplest number. We have to show that in $G - x$ whoever begins loses. Let Lia begin; for Rob it is the same with exchanged roles.

If she moves in $G$, she makes a number $a$ of it, and $a < x$. So $a - x < 0$, and Rob wins.

If she moves in $-x$, she takes a mirrored stick. That is a stick of Rob's in the row of $x$. What is left of this row is a shorter row, with a value $y > x$. As $x$ was the simplest, $y$ does not lie in between. It is larger than $x$, and so larger than all of hers. So some move of Rob leads to a number $b \le y$. He makes it. Now $b - y \le 0$ is on the table, Lia has to move, and she loses. $\square$

Now one can turn the law round. Instead of asking what a position is worth, one can *make* numbers with it, out of nothing. Write $\{a \mid b\}$ for the position in which Lia's move leads to $a$ and Rob's to $b$.

On the first day there is nothing. So there is only the position in which nobody has a move, $\{\ \mid\ \}$. Call it $0$.

On the second day one can use $0$. Then $\{0 \mid\ \}$ is $1$, since Lia has one move and Rob has none, and $\{\ \mid 0\}$ is $-1$.

On the third day there are $\{1 \mid\ \} = 2$ and $\{0 \mid 1\} = \frac12$, and $-\frac12$ and $-2$.

:::try days
How many numbers are there after $n$ days? Which ones are new on the fourth day?
+++ A hint
What has the day to do with the length of the row?
+++ Ours
On the day $n$ the rows with $n - 1$ sticks come. There are $2^{n-1}$ of them. So after $n$ days there are $1 + 2 + 4 + \dots + 2^{n-1} = 2^n - 1$ numbers.

On the fourth day come the rows with three sticks: $3, \frac32, \frac34, \frac14$, and the four negative ones. Each falls into a gap between two neighbours of the day before, or beyond the two ends.
:::

Usually the numbers are made in four steps, and each step has a recipe of its own. Integers are made from pairs of whole numbers, fractions from pairs of integers, and real numbers from sets or sequences of fractions. Here there is one single rule.

> If $A$ and $B$ are sets of numbers that have been made already, and each member of $A$ is smaller than each member of $B$, then the simplest number in between may be made.

John Conway found this, when he studied how games of Go end. Donald Knuth wrote a small novel about it in 1974, in which two people discover the rule, and he called the numbers *surreal*.

:::read R:dev.set.numbers.pairs.minus-times-minus | What is a negative number, and what is a fraction?
The usual way, with pairs. A negative number is there a question without an answer, and here it is a position in which Rob is ahead.
:::

# Rows without end
@ What happens if the rule is allowed to go on for ever?

Let a row have a lowest stick, and above every stick another one, without end. Can one play with it? Yes! Whoever moves pulls a stick, and everything above it is gone. What is left is a finite row. So a play with finitely many rows, finite and endless ones, always comes to an end. One only cannot say in advance how long it will take.

Now walk to $\frac13$. From $0$ to $1$ is too far, and back by $\frac12$ is still too far. Back by $\frac14$, and one is at $\frac14$, and now it is not enough.

:::piece endless
:::

*Choose a number, and see the row grow.*

:::try third
Find the row of $\frac13$, and show that three such rows beside the row $R$ are worth nothing. You may use that Lia can find moves that cost as little as she wants.
+++ A hint
After $L$, $R$, $R$ one is at $\frac14$. By how much is it wrong, compared with the last step?
+++ Ours
The walk goes $1, \frac12, \frac14, \frac38, \frac5{16}, \dots$ From $\frac14$ on it jumps over $\frac13$ each time, as $\frac13 - \frac14 = \frac1{12}$ is a third of the last step, and then the next step, a half of the last one, leads to the other side, at a distance that is again a third of the step. So the row is $L R R L R L R L \dots$

Three rows and $R$: the sum is $3 \cdot \frac13 - 1 = 0$. Let Rob begin. His move makes the sum larger than $0$. Now Lia looks for a move that costs at most what the sum is. If there is still an endless row, she has in it sticks that count as little as she wants, and a stick that counts $s$ costs at most $2s$. If there is no endless row any more, she takes a smallest stick, or the one that carries it. So the sum is again $\ge 0$ after her move. She always has an answer. For Rob it is the same.
:::

The reasoning did not use anything about $\frac13$. It works for all rows in which *both* kinds of sticks come again and again.

:::law Every real number is a row
Take all finite rows, and all endless rows in which neither player has a last stick. The value of an endless row is the limit of the values of its finite beginnings. Then every real number is the value of exactly one of these rows. And if finitely many of them stand on the table, the sum of their values decides the game as before.
:::

*Proof.* Walk towards the real number $x$, as before. If one arrives, the row is finite. If not, the distance after the step $2^{-n}$ is less than $2^{-n}$, so the limit is $x$. Could all sticks from some height on belong to Lia? Then with $s$ for the one before them the rest would be $\frac s2 + \frac s4 + \dots = s$, and $x$ would be a fraction with a power of two below. But such a number the walk reaches. So neither player has a last stick.

That there is only one row for $x$ follows as in the finite case. If a stick counts $s$ and not all above it belong to the other player, then those above it count together less than $s$ against it. So the sum of all sticks from some height on has the sign of the lowest one, and is not $0$.

For the same reason each move costs its player something, and a stick of size $s$ costs at most $2s$. So one can go on as with the rows of $\frac13$. $\square$

There they are, the real numbers, all at once, with their order and with their sum. $\sqrt2$ is a row of sticks. That $\sqrt2 + \sqrt3$ is a certain number $z$ means that the rows of $\sqrt2$ and $\sqrt3$ and the mirrored row of $z$ make a game in which whoever begins loses. There is [only one way](A:ana.line.unique) in which the real numbers can be, whatever they are made of.

:::read R:dev.set.numbers.unique.three-books | What must one remember about the real numbers?
Three recipes for the real numbers, and why nobody has to know which one was used. Rows of sticks would be a fourth one.
:::

## The rows that we left out

We were careful. We left out the endless rows in which somebody has a last stick. Here is the simplest: one stick of Lia's, and above it only Rob's, $LRRRR\dots$ The values of the beginnings are $1, \frac12, \frac14, \frac18, \dots$ So its value should be $0$.

:::try tiny
Play it. Who wins?
+++ Ours
Lia wins, whoever begins. If she begins, she takes the lowest stick, and all is gone. If Rob begins, he pulls one of his, and leaves $L$ with finitely many $R$ on it. Then she takes the lowest stick.
:::

So Lia is ahead, and the row is *not* worth $0$. But it is worth less than each $\frac1{2^n}$. Call it $\varepsilon$. To prove such things one needs a fact that is true for all rows, whether they have a value or not.

:::try worse
Let $G$ be a row, finite or endless, and let $G'$ be what is left when Lia has taken one of her sticks. Show that $G' < G$: whoever begins, Lia wins $G + (-G')$.
+++ A hint
If she begins, she can make the two halves mirror images of each other. If Rob begins, what has he changed?
+++ Ours
If Lia begins, she takes that stick in $G$. Now $G'$ and $-G'$ are left, Rob has to move, and the copycat beats him.

Let Rob begin. If he takes a stick in $G$ above her stick, she takes hers, and the same is left. If he takes one in $G$ below it, then the same stick stands also in $G'$. In $-G'$ it is hers, and she takes it there. If he takes one in $-G'$, then the same stick is hers in $G$, and she takes it there. Each time mirror images are left, and he has to move.
:::

For Rob it is the other way round: his moves lead to something larger. In $\varepsilon$ his moves lead to $L$, $LR$, $LRR$, and so on. So $\varepsilon$ is smaller than $\frac12$, than $\frac14$, and than all $\frac1{2^n}$.

:::try hundred
Show that a hundred rows $\varepsilon$ together are still worth less than a thousandth of a move. And in which sense is the row $\omega = LLLL\dots$ larger than every whole number? What about $\omega$ beside $R$?
+++ A hint
Which power of two is larger than $100\,000$?
+++ Ours
$\varepsilon < \frac1{2^{17}}$, and sums keep the order. So a hundred of them are less than $\frac{100}{131\,072}$, and that is less than $\frac1{1000}$.

In $\omega$ Lia's moves lead to $0$, to $1$, to $2$ and so on. So by the last task $\omega > n$ for every whole number $n$. For the same reason $\omega - 1 > n$ for all $n$, since $\omega > n + 1$. And $\omega - 1 < \omega$. So "endless" is not one size. One can take a move away from it, and it is a bit less.
:::

So there are numbers between $0$ and all positive fractions, and numbers beyond all whole ones. Nobody has invented them in addition. They come from the rule that made $1$ and $\frac12$, if one does not stop it. It would have needed a law to keep them out.

:::answer 2
The same rule has given the fractions, the real numbers, and then more than one wanted. **How are the numbers made?** Who decides where one stops?
:::

# Minus times minus
@ Where does a product come from?

Two positions can be put beside each other, and that is the sum. There is no such simple picture for the product. But there is a way to *find out* what it must be.

Suppose we look for $x \cdot y$. We know some numbers $a$ on the one side of $x$ and some numbers $b$ on the one side of $y$, and we already know the products of these with everything. If $a < x$ and $b < y$, then $x - a$ and $y - b$ are positive, and so should be their product:
$$(x - a)(y - b) > 0, \quad \text{that is,} \quad xy > ay + xb - ab .$$
So $xy$ must be larger than a number that is known.

:::try foursides
What does one learn about $xy$ if $a > x$ and $b > y$? And if $a < x$, $b > y$?
+++ Ours
If both lie above, both differences are negative. Their product should be positive, and one gets the same as before: $xy > ay + xb - ab$.

If they lie on different sides, the product of the differences should be negative, and $xy < ay + xb - ab$.
:::

Now let the rule do the rest. The product shall be the *simplest* number that is not excluded by what one knows.

Try it with $\frac12 \cdot \frac12$. The number $\frac12$ was made as $\{0 \mid 1\}$. So for $a$ and $b$ we have $0$ below and $1$ above. Twice below gives $xy > 0$. Twice above gives $xy > \frac12 + \frac12 - 1 = 0$, which is the same. On different sides one gets $xy < 0 \cdot \frac12 + \frac12 \cdot 1 - 0 = \frac12$. So $\frac12 \cdot \frac12$ is the simplest number between $0$ and $\frac12$, and this is $\frac14$. Good!

:::try minusminus
Now calculate $(-1) \cdot (-1)$ in this way. Recall how $-1$ was made.
+++ A hint
$-1 = \{\ \mid 0\}$. So there is nothing below, and only $0$ above.
+++ Ours
The only numbers to compare with are $a = 0$ and $b = 0$, and both lie above. So one gets one single condition,
$$xy > 0 \cdot y + x \cdot 0 - 0 \cdot 0 = 0 .$$
The simplest number that is larger than $0$ is $1$. So $(-1) \cdot (-1) = 1$.
:::

There is the rule that so many have had to learn by heart. Nobody has decreed it. What was put in was only that two differences on the same side have a positive product.

:::try mixed
Calculate $2 \cdot 2$ and $(-1) \cdot \frac12$ in the same way.
+++ Ours
$2 = \{1 \mid\ \}$. With $a = b = 1$ one gets $xy > 1 \cdot 2 + 2 \cdot 1 - 1 = 3$, and there is no other condition. The simplest number above $3$ is $4$.

For $x = -1$ there is only $a = 0$, above. For $y = \frac12$ there is $b = 0$ below and $b = 1$ above. With $b = 0$ one gets $xy < 0$. With $b = 1$ one gets $xy > 0 \cdot \frac12 + (-1) \cdot 1 - 0 = -1$. The simplest number between $-1$ and $0$ is $-\frac12$.
:::

Conway proved that this rule makes a product for all numbers that come from the one rule, that all the laws of calculation hold for it, and that one can divide by every number except $0$. For the real numbers it is the product that everybody knows. So one may also calculate with the strange ones.

:::try endlesstiny
How much is $\omega \cdot \varepsilon$? It is made of $\omega = \{0, 1, 2, \dots \mid\ \}$ and $\varepsilon = \{0 \mid 1, \frac12, \frac14, \dots\}$.
+++ A hint
Take $a = n$, and $b = 0$ or $b = \frac1{2^k}$.
+++ Ours
With $a = n$ and $b = 0$, both below, one gets $xy > n\varepsilon$. With $a = n$ and $b = \frac1{2^k}$, on different sides, one gets
$$xy < n\varepsilon + \frac{\omega}{2^k} - \frac n{2^k} .$$
The right side is $n\varepsilon + \frac{\omega - n}{2^k}$, and this is larger than every whole number, since $\omega - n$ is larger than $2^k$ times any of them. So $xy$ is larger than all the tiny numbers $n\varepsilon$, in particular larger than $0$, and smaller than numbers that are beyond all whole ones. The simplest number that fits is $1$.

So $\varepsilon$ is exactly $\frac1\omega$.
:::

One stick of Lia's under endlessly many of Rob's, times a row with only Lia's: together this is one move. It is hard to believe, and there is nothing that one would have to believe.

# Nobody wants to begin
@ Is every position a number?

In all the rows of sticks one thing was so: whoever moves makes it worse for themselves. If Lia could pass, she would always do it. That is strange for a game. In chess one is glad to be on move.

Here is another game. On a board with squares Lia puts dominoes that stand upright, and Rob puts dominoes that lie. Each covers two free squares. Whoever has no place left loses.

:::piece dominoes
:::

*Press a free square.* Lia's domino covers it and the one below it, and Rob's covers it and the one to its right.

On the board with two times two squares Lia's move leaves a column into which she can put another one, and Rob cannot put any. So she has made a position that is worth $1$. If Rob begins, he makes one that is worth $-1$. So this board is $\{1 \mid -1\}$.

:::try hot
Show that $G = \{1 \mid -1\}$ is not equal to any number. With which numbers can one compare it? What is $G + G$?
+++ A hint
Who wins $G$? Who wins $G - x$ if $x$ is a number?
+++ Ours
Whoever begins wins $G$: Lia makes $1$ of it, and Rob $-1$. So it is neither $\ge 0$ nor $\le 0$.

Take a number $x$ and look at $G - x$. If Lia begins, she moves to $1 - x$, and then Rob has to move, and she wins exactly if $1 - x \ge 0$. (A move in $-x$ is worse for her: then Rob makes $-1$ of $G$, and if $x \ge -1$, she is behind.) In the same way Rob, if he begins, wins exactly if $-1 - x \le 0$. So for $-1 \le x \le 1$ whoever begins wins $G - x$, and $G$ cannot be compared with $x$. If $x > 1$, then $G < x$, and if $x < -1$, then $G > x$. So $G$ is not any number, but it is like a cloud that covers the line from $-1$ to $1$.

Turning the roles round gives $-G = G$. So $G + G = G - G = 0$. Two such boards are worth nothing.
:::

In such a position it is hot: everyone wants to be first. Where it is cold, there are the numbers.

:::law Where nobody wants to begin
Consider a position with finitely many moves in all. Suppose that in it, and in every position that can come from it, each move of Lia leads to something smaller and each move of Rob to something larger. Then it is equal to a number.
:::

*Proof.* By induction all positions to which a move leads are equal to numbers. Each of Lia's is smaller than the position itself, and each of Rob's is larger. So each of hers is smaller than each of his. The law on the simplest number says the rest. $\square$

This answers a question that one does not usually ask. *What are numbers for?* They measure a lead, where nobody gains anything by being first. Where speed counts, a number does not say enough.

## The smallest thing that is not a number

Let a stick belong to both: each of the two may pull it. Put it alone on the ground. Whoever begins takes it and wins. This position is called a *star*, and is written $*$.

:::try star
Show that $* + * = 0$, and that $*$ is smaller than every positive number that we know, also smaller than $\varepsilon$. Is it smaller than $0$?
+++ A hint
To show that $\varepsilon + *$ is good for Lia, let Rob begin. He has two kinds of moves.
+++ Ours
In $* + *$ the first takes one and the second the other.

The star is its own mirror image, so we look at $\varepsilon + *$. Let Rob begin. If he takes the star, $\varepsilon$ is left, and Lia wins. If he pulls a stick in $\varepsilon$, some $\frac1{2^k}$ is left, and the star. She takes the star, and $\frac1{2^k}$ is left with him on move. So she wins. Let Lia begin. She takes the star, and $\varepsilon > 0$ is left. So she wins in any case, and $* < \varepsilon$. In the same way $-\varepsilon < *$. All other positive numbers that we have met are larger than $\varepsilon$ or equal to it.

Smaller than $0$ it is not, nor larger, nor equal to it: whoever begins wins.
:::

So the star sits at $0$ and is not $0$. There is no place on the line for it.

## More numbers, more holes

The real numbers were made to fill the holes between the fractions. Every set of real numbers that is not empty and has an upper bound has a smallest one. With so many new numbers in all the gaps, this should hold all the more. It does not.

:::try hole
Call a number $t$ *tiny* if $t, 2t, 3t, \dots$ are all smaller than $1$. The tiny numbers have an upper bound, for example $1$. Show that they have no smallest upper bound.
+++ A hint
Suppose $b$ were the smallest. Is $b$ tiny?
+++ Ours
$\varepsilon$ is tiny, so $b \ge \varepsilon > 0$. If $b$ is tiny, then so is $2b$, since the multiples of $2b$ are multiples of $b$. But $2b > b$, and $b$ was an upper bound.

If $b$ is not tiny, look at $b - \varepsilon$. If $t$ is tiny, then $t + \varepsilon$ is tiny too: $n(t + \varepsilon)$ is at most $2nt$ or at most $2n\varepsilon$, according to which of the two is larger. So $t + \varepsilon \le b$, and $t \le b - \varepsilon$. So $b - \varepsilon$ is a smaller upper bound.
:::

So one cannot have everything. The real numbers have no holes, but they also have no number beyond all whole ones. The large world has numbers of every size, and holes everywhere. There are [fields between the two](A:logic.nonstandard.hyperreals) in which one can calculate with the infinitely small, and they have holes too.

:::read R:dev.set.numbers.reals.three-dots | What is missing between the fractions, and how is it added?
There one finds the filling of the holes in the usual way, and at the end a remark on the little that is left over.
:::

# Your turn
@ What is a cake worth?

## Four problems

:::try cake
**Cutting a cake.** A cake consists of $2$ rows with $n$ squares each. Lia cuts a piece into two along a line between two columns, straight through. Rob cuts a piece into two along a line between two rows, straight through. All pieces stay on the table, and whoever cannot cut loses. How much is the cake worth?
+++ A hint
A strip with one row and $n$ columns is worth $n - 1$. Begin with $n = 1, 2, 3, 4$.
+++ Another hint
Use the simplest number. What is the best cut for Lia, if $n$ is even?
+++ Ours
Let $c_n$ be the value. For $n = 1$ there is only one cut, for Rob. So $c_1 = -1$. If Rob cuts, two strips are left, worth $2(n - 1)$ together. If Lia cuts, $c_a + c_b$ is left, with $a + b = n$.

For $n = 2$ she gets $-2$ and he $2$, and the simplest number in between is $c_2 = 0$. For $n = 3$ she gets $-1$ and he $4$, so $c_3 = 0$. For $n = 4$ her best cut gives $0 + 0$, and his gives $6$. So $c_4 = 1$.

In general $c_n = \lfloor \frac n2 \rfloor - 1$. Suppose this is true for smaller numbers. Then she gets $\lfloor \frac a2 \rfloor + \lfloor \frac b2 \rfloor - 2$, and this is at most $\lfloor \frac n2 \rfloor - 2$. For $n \ge 4$ she reaches it with $a = 2$. So $c_n$ is the simplest number between $\lfloor \frac n2 \rfloor - 2$ and $2n - 2$, and as the first is a whole number $\ge 0$, this is the next whole number.

So although Lia has many more lines than Rob, a cake with two rows and three columns is worth nothing. Every cut of hers doubles his cuts.
:::

:::try rhythm
**Rhythm.** How much is $LRLRLR\dots$ worth? Show that an endless row in which neither player has a last stick is worth a fraction of whole numbers exactly if from some height on a group of sticks repeats for ever.
+++ A hint
For one direction use that $1 + q + q^2 + \dots = \frac1{1-q}$ for $|q| < 1$.
+++ Another hint
For the other direction walk towards $\frac pq$, and look at the distance divided by the length of the last step. How many values can it have?
+++ Ours
$1 - \frac12 + \frac14 - \dots = \frac1{1 + 1/2} = \frac23$.

Let a group of $k$ sticks repeat from some height on, and let the first of these groups be worth $w$. Each further one is worth $2^{-k}$ times the one before. So they are together worth $\frac w{1 - 2^{-k}}$, a fraction. Below there are finitely many sticks, and they too are worth a fraction.

Now let the row be worth $\frac pq$. After the step of length $2^{-n}$ one is at a number with denominator $2^n$. So the distance that is left, with its sign, is $\frac{c}{q 2^n}$ with a whole number $c$, and it is less than $2^{-n}$. So $|c| < q$. There are only finitely many such $c$, so some $c$ comes twice. What comes next depends only on $c$: the sign says which stick, and the new $c$ is $2c - q$ or $2c + q$. So from the first time to the second the row repeats itself for ever.
:::

:::try root
**A row for $\sqrt2$.** Find the first nine sticks of the row of $\sqrt2$. Use only whole numbers, and no decimals.
+++ A hint
To decide whether $\frac ab < \sqrt2$, compare $a^2$ with $2b^2$.
+++ Ours
The walk goes $1, 2$, and then
$$\tfrac32, \ \tfrac54, \ \tfrac{11}8, \ \tfrac{23}{16}, \ \tfrac{45}{32}, \ \tfrac{91}{64}, \ \tfrac{181}{128} .$$
For $1^2 < 2 < 2^2$, and then $9 > 8$, $25 < 32$, $121 < 128$, $529 > 512$, $2025 < 2048$, $8281 > 8192$. So the row begins with $LLRRLLRLR$. As $\sqrt2$ is not a fraction, no group of sticks will ever repeat for ever.
:::

:::try halfomega
**Half of endless.** In a position $h$ Lia can move to each of the numbers $0, 1, 2, \dots$, and Rob can move to each of the numbers $\omega, \omega - 1, \omega - 2, \dots$ Show that $h + h = \omega$.
+++ A hint
Look at $h + h - \omega$. In $-\omega$ only Rob has moves. What does he answer if Lia moves to $n$ in one $h$?
+++ Ours
We show that in $h + h - \omega$ whoever begins loses.

If Lia begins, she moves in one of the $h$ to some $n$. Rob moves in the other to $\omega - n$. Then $n + (\omega - n) - \omega = 0$ is left, and Lia has to move. She loses.

If Rob begins in an $h$ with $\omega - n$, Lia moves in the other to $n$, and again $0$ is left. If he begins in $-\omega$, he makes some $-m$ of it. She moves in one $h$ to $m$, and $h$ is left, with him to move. He moves to some $\omega - n$. This is larger than $0$, so she wins.

So $h = \frac\omega2$. It is larger than each whole number, and $\omega$ minus it is so too.
:::

## Still open

On square boards the game with the dominoes has been calculated by computers. Whoever begins wins on the boards with $2$, $3$, $4$, $6$, $7$, $8$, $9$, $10$ and $11$ squares on each side, and loses on those with $1$ and $5$. For $11$ Jos Uiterwijk's program needed almost half a year, and was ready in 2016. Nobody has found a rule that says for every $n$ who wins on the board with $n$ times $n$ squares.

:::answer 3
**How are the numbers made?** Answer once more. What has become of your first answer?
:::

:::ours
**Our answer.** One can make them from nothing, with one rule. Take two sets of numbers that are there already, the first wholly below the second, and there is a number in between, the simplest that fits. On the first day this gives $0$, on the second $1$ and $-1$, and then the halves, the quarters and so on. If one never stops, the real numbers come, and also numbers beyond all whole ones, and tiny ones between $0$ and all fractions.

The rule is not a whim. A number tells how far one is ahead in a game in which nobody gains by moving. That two such leads can be compared and added is a matter of strategies. One copies the other, one answers in the same half, and one takes a position that is worth nothing off the table. In this way half a move has a meaning before there are fractions: two of them balance one.

The product is not seen on the table. It follows from one demand, that two differences on the same side have a positive product, and then minus times minus must be plus.

What one cannot have is everything at once. The real numbers have no holes, and nothing beyond the whole numbers. The larger world has both, the infinite and the holes. And where it pays to be first, a position is worth something, but no number says what.
:::

:::found
- A game with sticks in which one can be ahead by half a move
- Comparing and adding as ways of playing
- A rule for the value of a row, and a perfect way to play
- The simplest number in between, and one rule for all numbers
- Real numbers as rows of sticks without end
- Numbers smaller than every fraction, and larger than every whole number
- Minus times minus, from one demand about signs
- Positions that are no numbers, and a set that has no smallest upper bound
:::
