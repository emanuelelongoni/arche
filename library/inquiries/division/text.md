title: Two ropes
question: What does division with remainder decide?
design: division
needs: whole numbers and fractions, the greatest common divisor, remainders on division, induction, rounding down and up; the readings dev.nt.division.linear-equation.reached-from-two and dev.nt.division.linear-congruence.what-remainders-keep help
colour: #35507a
form: chapters

# The last move
@ Who wins?

Two numbers are written on a sheet, for example $25$ and $7$. Two players take turns. Whoever is to move takes the smaller number away from the larger one, once or several times, as often as they like, but not so often that the result would be below zero. The new number replaces the larger one. From $25$ and $7$ one can go to $18, 7$, to $11, 7$ or to $4, 7$. *Whoever writes a $0$ has won.*

:::piece game
:::

*Play a few rounds.* The machine makes no mistakes. So if you win, the pair was good for you, and you made no mistake either.

[Cole and Davie](https://www.fq.math.ca/Papers/62-1/jones05082023.pdf) invented the game in 1969 and called it Euclid. For Euclid did the same thing without an opponent: he took the smaller number from the larger one until nothing was left.

:::try last
When somebody writes a $0$, there is another number beside it. Play the same pair twice, in different ways. What do you notice about this number? Can one know it before the game?
+++ A hint
Which numbers divide both numbers on the sheet? What happens to them in a move?
+++ Ours
It is always the same, however one plays. For $30$ and $18$ it is $6$. A move replaces the pair $a, b$ by $a - kb, b$. Whatever divides $a$ and $b$ divides $a - kb$, and whatever divides $a - kb$ and $b$ divides $a = (a - kb) + kb$. So the common divisors of the two numbers never change. At the end there are $0$ and $g$. Every number divides $0$, so the common divisors are the divisors of $g$. So $g$ is the greatest common divisor of the first two numbers.
:::

So the players have no influence on the last number. But they do influence who writes the $0$. As long as the larger number is less than twice the smaller one, there is no choice at all. Things become interesting when one may choose.

:::try twice
Suppose that the larger number is at least twice the smaller one, and it is your turn. Show that you can win. It is not necessary to say which move is the right one.
+++ A hint
Divide the larger number by the smaller one, $a = qb + r$ with $0 \le r < b$ and $q \ge 2$. You can leave $r, b$ to the other player. What if that is a good pair for them?
+++ Another hint
Then you want to be the one who moves from $r, b$. Can you force the other player to give you this pair?
+++ Ours
If $r = 0$, write the $0$ at once. Otherwise look at the pair $r, b$. Either the player who has to move from it can win, or the other one can. For the game ends after finitely many moves, and one of the two wins it if both make no mistake.

If the player to move from $r, b$ loses, take $b$ away $q$ times and hand over this pair. If the player to move from $r, b$ wins, take $b$ away only $q - 1$ times, and hand over $b + r, b$. This is a move, since $q \ge 2$. As $b + r < 2b$, the other player has no choice and must give you $r, b$. Now you are the one who moves from it.

So you win in any case. The proof does not say how, because it does not know which of the two cases holds.
:::

So the winner is whoever is the first to find a pair in which the larger number is at least twice the smaller one. (Or the two numbers are equal, and one writes the $0$ at once.) Before that, everything is forced. So one can say who wins, and nobody needs to play.

:::try golden
Let the ratio of the larger to the smaller number be $x$, with $1 < x < 2$. What is the ratio after the forced move? Find the number $\varphi$ such that the player to move wins for all $x > \varphi$ and loses for $1 < x < \varphi$.
+++ A hint
After the move the larger number is the old smaller one.
+++ Another hint
If there is such a border, a forced move must lead from one side of it to the other. What about $\varphi$ itself?
+++ Ours
From $a, b$ one comes to $b, a - b$. The new ratio is $\frac{b}{a - b} = \frac1{x - 1}$. The border should be mapped to itself: $\varphi = \frac1{\varphi - 1}$, so $\varphi^2 = \varphi + 1$ and $\varphi = \frac{1 + \sqrt5}2 = 1.618\dots$

Now we prove it, by induction on the larger number. If $x \ge 2$, the player to move wins, and $x > \varphi$. Let $1 < x < 2$. The move is forced, and the other player finds the ratio $y = \frac1{x - 1} > 1$, with smaller numbers. (It is never $1$, since $x \ne 2$.) So we win exactly when the other player loses, and that is when $y < \varphi$. This means $x - 1 > \frac1\varphi = \varphi - 1$, so $x > \varphi$. As $\varphi$ is not a fraction, $x$ is never exactly on the border.
:::

:::law Who wins
Let $a \ge b \ge 1$ be whole numbers. In the game with the pair $a, b$ the player who begins can win if and only if $a = b$ or $\frac ab > \frac{1 + \sqrt5}2$.
:::

With $47$ and $29$ one should begin, since $\frac{47}{29} = 1.6207$. With $8$ and $5$ one should be polite.

What has decided here? One divides, keeps the remainder, divides again. The last remainder that is not $0$ is the common divisor. The first quotient that is not $1$ says who wins (there is one, unless the two numbers are equal): count the divisions up to it, and if their number is odd, it is the one who begins. The two know nothing of each other.

:::read R:dev.nt.division.linear-equation.reached-from-two | Which numbers can be reached from two?
Read the divisions backwards, and they give whole numbers $x$ and $y$ with $ax + by = \gcd(a, b)$. The whole arithmetic of divisors rests on this line.
:::

:::answer 0
A first answer, however rough. **What does division with remainder decide?**
:::

# Two ropes
@ Can one untie a knot without looking at it?

Four people stand at the corners of a square. Two ropes are stretched between them, side by side: one from corner to corner at the back, one at the front. They may do only two things.

*Twist:* the two on the right change places. The one at the front goes to the back and lifts their rope over the other one.

*Turn:* all four move on by one corner, clockwise.

:::piece ropes
:::

*Do a few moves, then untie the ropes again, with the same two moves only.* One cannot twist backwards. The picture always shows the ropes pulled tight.

John Conway [used to do this with ropes and people](https://arxiv.org/abs/math/0311499). After a dozen moves there is a terrible mess in the middle, and somebody puts a bag over it. Conway asked only for a number that the four had kept in their heads, and then he told them what to do. After the last move the bag was taken off, and the ropes lay side by side.

What was the number? Let us say that the ropes at the beginning have the number $0$, and that each twist adds $1$. That is natural. After three twists the ropes are wound round each other three times. But what does a turn do?

:::try turn
Find out what a turn must do to the number. Use the following facts, which you can test with the piece. After two turns everything looks as before. At the beginning a turn gives two ropes that stand upright, and now a twist changes nothing at all: it only turns a rope about itself. And *twist, turn, twist, turn, twist, turn* leads back to the beginning.
+++ A hint
The upright ropes must have a "number" $u$ with $u + 1 = u$.
+++ Another hint
Let the turn send $x$ to $t(x)$. Then $t(0) = u$, $t(u) = 0$ and $t(t(x)) = x$. Which formula do you know that does this, with $u = \infty$? Try it on the six moves, and mind the sign.
+++ Ours
No ordinary number has $u + 1 = u$, but $\infty$ has. The formulas $\frac1x$ and $-\frac1x$ both exchange $0$ and $\infty$, and both do nothing if used twice. The six moves decide. With $\frac1x$ one gets $0 \to 1 \to 1 \to 2 \to \frac12 \to \frac32 \to \frac23$, and this is not $0$. With $-\frac1x$ one gets
$$0 \to 1 \to -1 \to 0 \to \infty \to \infty \to 0 .$$
So *twist: $x \mapsto x + 1$, and turn: $x \mapsto -\frac1x$*. It is a guess up to now. That it is always right has to be proved.
:::

If the number tells the truth, the problem with the ropes is one of arithmetic. From a fraction one wants to come to $0$, and one may only add $1$ or take $-\frac1x$.

:::try back
The ropes have the number $\frac53$. Bring them back to $0$. Then find a method for every fraction, and prove that it always comes to an end.
+++ A hint
As long as the number is negative, twist. When is a turn a good idea?
+++ Another hint
Write down the numerators and the denominators. Which of them get smaller?
+++ Ours
$$\begin{aligned} &\tfrac53 \to -\tfrac35 \to \tfrac25 \to -\tfrac52 \to -\tfrac32 \to -\tfrac12 \\ &\to \tfrac12 \to -2 \to -1 \to 0 . \end{aligned}$$

The method: *if the number is negative, twist. If it is positive, turn. If it is $0$, stop.* (If it is $\infty$, turn.)

From a positive $\frac pq$ a turn leads to $-\frac qp$. Now one twists until the number is no longer negative. This gives $\frac{kp - q}p$ with the smallest $k$ for which $kp \ge q$. So $0 \le kp - q < p$. In place of $\frac pq$ there is now a fraction $\frac rp$ with $r < p$. The numerators get smaller in each round, and they are never negative. So after finitely many rounds the numerator is $0$.
:::

This is division with remainder. One divides $q$ by $p$, but one rounds the quotient up, so that the remainder is what is *too much*: $q = kp - r$. And that the ropes come apart is proved by the same words as that Euclid's game ends: the remainders are whole numbers, they become smaller, and they never fall below $0$.

:::try slow
How many twists does the method need for $\frac45$, and for $\frac{n - 1}n$? Suppose that you may also twist backwards, which takes $1$ away. How many moves do you need then?
+++ Ours
From $\frac{n-1}n$ one comes to $-\frac n{n-1}$ and with two twists to $\frac{n - 2}{n - 1}$. So each round makes the numbers smaller by only $1$. There are $n - 1$ rounds with two twists each: $2(n - 1)$ twists and $n - 1$ turns. For $\frac45$ these are eight twists and four turns.

If one may twist backwards, $\frac{n - 1}n \to -\frac1n \to n$, and then $n$ times backwards. These are $n + 2$ moves. For large $n$ it is about a third.

In this kind of division one is free to choose which remainder one leaves. All choices with $|r| < p$ come to an end, but not equally fast. If one always takes the nearest multiple, then $|r| \le \frac p2$, and even numbers with a hundred digits need only a few hundred rounds.
:::

:::found
- A game that is decided by its first quotient that is not $1$
- Two ropes that can be untied by arithmetic, if their number tells the truth
:::

# Does the number tell the truth?
@ What does a number know about a rope?

There are two things to prove. If the number is $0$ again, the ropes must really be untied, and in general the same number must mean the same knot. And different numbers should mean different knots, or else the number would say more than there is.

We say that two pictures of the ropes are *the same* if the ropes can be moved from the one into the other while the four ends are held. The ropes may be stretched and pushed about, but not cut. We speak only of ropes that arose from the two ropes at the beginning by twists and turns.

## Three ways to turn a box

Think of the ropes as lying in a flat box from which four ends come out. One can turn the box over: about its long middle line, so that front and back are exchanged, or about its short middle line, so that left and right are exchanged. Or one can turn it by half a turn on the table. In each case new corners stand at the four ends.

:::try over
Show that the ropes look the same after each of these three half turns of the box.
+++ A hint
At the beginning it is clear. Now suppose that it holds for some picture $K$. Then it holds for $K$ after a turn, since a quarter turn only exchanges two of the three axes. What about $K$ with a twist?
+++ Another hint
For "about the long middle line" look at the crossing alone. For "about the short middle line" the twist is on the left afterwards. How can one bring it to the right?
+++ Ours
Let $K$ have the property, and add a twist on the right.

*About the long middle line.* $K$ stays the same. In the crossing, front and back are exchanged, and the upper rope becomes the lower one. The upper rope went from the front to the back. Now it lies below and goes from the back to the front. That is the same crossing.

*About the short middle line.* $K$ stays the same, but the twist is now on the left of $K$. Hold the ends, take the box with $K$ in the hand and turn it about its long middle line by half a turn. The crossing on the left comes undone, and a crossing on the right arises, of the same kind. $K$ itself looks as before. So a twist on the left is as good as a twist on the right.

*On the table.* This half turn is the other two, one after the other.
:::

In particular, *two turns change nothing*. That was one of the facts we had only seen.

## Three ends crossing

:::try six
Show that for all our ropes a turn does the same as three twists: first the pair on the right, then the pair at the front, then the pair on the right again. In each of them the crossing looks as in the first twist, if one turns the sheet so that the pair is on the right.
+++ A hint
Check it at the beginning, with two ropes side by side. Then suppose that it holds for $K$, and look at $K$ with a twist and at $K$ with a turn.
+++ Another hint
Write $r$ and $f$ for the twists of the pair on the right and at the front. Read products from right to left. Then $rfr = frf$. It is what one sees when three ropes cross and the middle crossing is pushed under or over the third rope. And if $T$ is the turn, $Tr = fT$: twist on the right and turn, or turn and twist at the front.
+++ Ours
We claim $TK = rfrK$ for all our ropes.

*At the beginning.* After $r$ and $f$ one rope lies above the other at both crossings. So one can pull them apart, and they stand upright. The last twist turns the right rope about itself. That is what a turn gives.

*After a twist.* Let $TK = rfrK$. Then $T(rK) = f\,TK = f\,rfr\,K$. As $frf = rfr$, we have $f \cdot rfr = frf \cdot r = rfr \cdot r$. So $T(rK) = rfr(rK)$.

*After a turn.* Let $TK = rfrK$ and $K' = TK$. Under a turn the pair on the right becomes the pair at the front, and the pair at the front becomes the pair on the left. So $TK' = T(rfrK) = f\,l\,f\,(TK)$ with a twist $l$ on the left. By the last task a twist on the left is as good as one on the right, applied to $f\,TK$, which is one of our ropes too, because $f\,TK = T(rK)$. So this is $f\,r\,f\,K' = rfr\,K'$.
:::

Now the six moves are no miracle any more. *Twist, turn* is $Tr = fT$. So the first four moves are $Tr\,Tr = fT\,Tr = f\,T T\,r = fr$, as two turns do nothing. The fifth, a twist, gives $rfr$, and this is $T$. The sixth, a turn, makes $TT$ out of it. So for all our ropes *twist, turn, twist, turn, twist, turn* changes nothing. We shall need it in this form:
$$\text{turn, twist, turn} \;=\; \text{untwist, turn, untwist.}$$

:::law The same number, the same ropes
If two pictures that arose from the two ropes at the beginning by twists and turns have the same number, they are the same.
:::

:::try same
Prove it. For each fraction $x$ and for $\infty$ choose *one* picture $C(x)$ with this number, and show that every picture with the number $x$ is $C(x)$. Choose it by the method for untying, read backwards.
+++ A hint
Let $C(0)$ be the beginning and $C(\infty)$ its turn. Let $C(n)$ for a whole number $n$ have $n$ twists, or $-n$ backwards. If $x$ is not whole, let $n$ be the next whole number *above* it. Then $y = -\frac1{x - n}$ is larger than $1$ and has a smaller denominator. Let $C(x)$ be: $C(y)$, a turn, $n$ twists.
+++ Another hint
It is enough to show that a twist leads from $C(x)$ to $C(x + 1)$ and a turn from $C(x)$ to $C(-\frac1x)$. The only difficult case is the turn for $0 < x < 1$. Use the last formula, and induction on the denominator.
+++ Ours
If the two claims in the second hint hold, every picture that arises from $C(0)$ is some $C(x)$, and $x$ is its number. So we prove them.

*A twist* leads from $C(x)$ to $C(x + 1)$ by the definition, and from $C(\infty)$ to itself. So an untwist leads from $C(x)$ to $C(x - 1)$.

*A turn* exchanges $C(0)$ and $C(\infty)$. If $x > 1$, then $-\frac1x$ lies between $-1$ and $0$, so its next whole number is $0$, and $C(-\frac1x)$ is by definition the turn of $C(x)$. If $-1 < x < 0$, then $C(x)$ is the turn of $C(-\frac1x)$, and a second turn leads back. The turn of $C(1)$ is "turn, twist, turn" from $C(\infty)$, and so it is "untwist, turn, untwist" from $C(\infty)$. That is one untwist from $C(0)$, or $C(-1)$. A second turn leads back.

Now let $0 < x < 1$ with the denominator $q$, and suppose that the claim holds for smaller denominators. Here $n = 1$ and $y = \frac1{1 - x}$, and the denominator of $y$ is smaller than $q$. The picture $C(x)$ is $C(y)$, a turn, a twist. Another turn makes "turn, twist, turn" out of $C(y)$, and that is "untwist, turn, untwist". The untwist gives $C(y - 1)$, and $y - 1 = \frac x{1 - x}$ has the same denominator as $y$. By assumption the turn leads to $C(-\frac{1 - x}x)$, and the last untwist to $C(-\frac{1 - x}x - 1) = C(-\frac1x)$.

At last let $x < -1$. Then $z = -\frac1x$ lies between $0$ and $1$, and the turn of $C(z)$ is $C(x)$, as we have just seen. A second turn leads back to $C(z)$.
:::

So whoever arrives at the number $0$ has two ropes that lie side by side, whatever happened in between. The bag can be taken off.

## Numbers on the ropes

And the other way round? Could it be that the ropes come apart although the number is not $0$? Here one needs something that one can read off from the picture itself, without knowing how it arose.

Write a number on each rope. Where a rope passes *below* another one, its number may change there, by this rule: *the number of the upper rope is the mean of the two numbers of the lower rope before and behind the crossing.*

:::piece ends
:::

*At the beginning the rope at the back has the number $0$, the one at the front $1$.* The numbers at the four ends are written beside them. Twist and turn, and look for a relation between them.

:::try colours
Let the numbers at the four corners be $a$ (back left), $b$ (back right), $c$ (front left), $d$ (front right). Show that always $a + d = b + c$, and that the number of the ropes is
$$\frac{b - a}{c - a} .$$
+++ A hint
In a twist the front rope goes to the back over the other one. So the new number at the back right is $d$. What is the new number at the front right?
+++ Ours
At the beginning $a = b = 0$ and $c = d = 1$. So the relation holds, and the quotient is $0$.

*Twist.* The new $b$ is $d$. The other rope had the number $b$ and passes below $d$, so behind the crossing it has $2d - b$. Now $a + (2d - b) = c + d$ says the same as $a + d = b + c$. And as $d = b + c - a$, the new quotient is $\frac{d - a}{c - a} = \frac{b - a}{c - a} + 1$.

*Turn.* Clockwise, the corner at the front left comes to the back left. So the new numbers $a, b, c, d$ are the old $c, a, d, b$. The relation remains. The new quotient is $\frac{a - c}{d - c}$, and since $d - c = b - a$, this is $-\frac{c - a}{b - a}$.

The numbers at the ends are never all equal, so that the quotient always has a sense, $\infty$ included. For from the four new ones one can calculate the old ones, and if the new ones were all equal, the old ones would be too.
:::

If one writes other numbers at the beginning, $s$ on the one rope and $t$ on the other, with $s \ne t$, then all numbers are changed by the same rule $x \mapsto s + (t - s)x$, and the quotient stays the same. And there is no other way to number a picture that arose by twists and turns: the numbers $s$ and $t$ on the two ropes in the middle determine all others. So every way to number it, other than with one number everywhere, shows the same fraction at the ends.

:::try moves
On paper ropes can be moved in three ways that change the crossings. A rope gets a loop, or loses one. One rope is pushed over or under another one, so that two crossings arise or vanish. And a rope is pushed over, under or between two others across their crossing. Show that in each of the three cases the numbers can be carried over, and that outside of the place where something happens they do not change.
+++ A hint
In a loop a rope crosses itself. What does the rule say if the upper number and one of the lower ones are the same?
+++ Another hint
For the third case let the numbers of the three ropes on one side be $u, v, w$, from the lowest rope to the highest. Follow the lowest rope on its two ways.
+++ Ours
*Loop.* The upper number is $u$, and so is one of the lower ones. So the other one is $2u - u = u$. The loop has the same number as the rope, and one can take it away or add it.

*Two crossings.* The lower rope $u$ goes below $v$ and becomes $2v - u$. Then it goes below $v$ once more and becomes $2v - (2v - u) = u$. Outside nothing has changed.

*Three ropes.* The highest has the number $w$ everywhere. The middle one goes below it and changes from $v$ to $2w - v$. The lowest one crosses both. In one picture it meets first the middle rope, where this has the number $v$, and then the highest: $u \to 2v - u \to 2w - 2v + u$. In the other picture it meets the highest first, and then the middle rope behind the crossing, where it has the number $2w - v$: $u \to 2w - u \to 2(2w - v) - (2w - u) = 2w - 2v + u$. It is the same.
:::

:::law Different numbers, different ropes
Let two pictures arise from the two ropes at the beginning by twists and turns. If they have different numbers, no sequence of the three moves on paper leads from one to the other while the ends are held.
:::

*Proof.* Take numbers on the first picture, as above. By the last task one can carry them through all moves, and the numbers at the ends do not change. At the end one has numbers on the second picture that are not all equal, with the same numbers at the ends. So both pictures have the same quotient. $\square$

In 1927 Kurt Reidemeister [showed](https://en.wikipedia.org/wiki/Reidemeister_move) that these three moves are enough: whatever one does with ropes in space appears on paper as a sequence of them. Conway found the theorem on the ropes and published it in 1970, and the proof with numbers on the ropes is due to Louis Kauffman and Sofia Lambropoulou.

So a mess of ropes, once it has been made by twists and turns, knows nothing but one fraction. And whether they come apart, and how, is decided by dividing the denominator by the numerator, then the numerator by the remainder.

:::answer 1
What can one read off from the quotients, and what from the remainders? Why does the method always come to an end? **What does division with remainder decide?**
:::

# Seven in nineteen
@ How does one share out what does not divide?

Twelve months of the moon are about eleven days shorter than a year of the sun. So the Jewish calendar has a thirteenth month in some years, and there are [seven such years in each nineteen](https://en.wikipedia.org/wiki/Hebrew_calendar). They are the years
$$3, \; 6, \; 8, \; 11, \; 14, \; 17, \; 19$$
of the cycle. One wants to spread the seven as evenly as possible, so that the calendar is never far from the sun. But $19$ is not divisible by $7$. What does "as evenly as possible" mean, if evenly is not possible?

The same question is asked by everybody who has to place three beats in eight places. The drums of Cuba play $\times \cdot \cdot \times \cdot \cdot \times \cdot$, the *tresillo*.

:::piece rhythm
:::

*Place the beats as evenly as you can, and listen.* The circle goes round and round. The piece compares any two stretches of the same length. If the one contains two beats more than the other, it shows them.

We call a pattern on a circle *even* if any two stretches of the same length contain the same number of beats, or numbers that differ by $1$.

:::try rule
Go round a clock with $8$ hours in steps of $3$, starting at $0$, and write down when you pass the $0$ or stand on it. Compare with the tresillo. Then explain: for $k$ beats in $n$ places, put a beat on the place $j$ if $jk$ leaves a remainder less than $k$ on division by $n$. Why is the pattern even?
+++ A hint
A step of $k$ lands on a remainder less than $k$ exactly when it has just completed a round. How many rounds are complete after $j$ steps?
+++ Another hint
Write $\lfloor x \rfloor$ for the whole part of $x$. What values can $\lfloor x + y \rfloor - \lfloor x \rfloor$ have if $y$ is fixed?
+++ Ours
For the steps $0, 1, 2, \dots$ one stands at $0, 3, 6, 1, 4, 7, 2, 5$, and then at $0$ again. The remainders $0, 1, 2$ are at the places $0, 3$ and $6$. That is the tresillo.

After $j$ steps one has completed $\left\lfloor \frac{jk}n \right\rfloor$ rounds. In the stretch of the places $i + 1, \dots, i + m$ there are as many beats as rounds are completed on these steps, and that is $\left\lfloor \frac{(i + m)k}n \right\rfloor - \left\lfloor \frac{ik}n \right\rfloor$. In general $\lfloor x + y \rfloor - \lfloor x \rfloor$ is $\lfloor y \rfloor$ or $\lfloor y \rfloor + 1$, whatever $x$ is. Here $y = \frac{mk}n$ depends only on the length $m$. So the pattern is even.
:::

The Jewish calendar has exactly this rule. The year $y$ of the cycle has a thirteenth month if $7y + 1$ leaves a remainder less than $7$ on division by $19$. The $1$ only says where one begins.

Is that the only even pattern, or are there others?

:::law Only one even pattern
Let $n \ge 1$ and $0 \le k \le n$. All even patterns of $k$ beats on a circle with $n$ places arise from one another by turning the circle. So each of them is the pattern of the remainders, up to a turn.
:::

:::try only
Prove it. Take an even pattern and let $S(j)$ be the number of beats on the first $j$ places from some beginning. Compare $S(j)$ with $\frac{jk}n$, the number that would be fair.
+++ A hint
How many beats does a stretch of $m$ places have on the average, over all $n$ beginnings? By how much can a single stretch differ from that?
+++ Another hint
Let $D(j) = S(j) - \frac{jk}n$. Show that two values of $D$ always differ by less than $1$. Then begin at a place where $D$ is as large as possible.
+++ Ours
Add up the beats of all $n$ stretches of length $m$. Each beat is counted $m$ times, so the sum is $mk$, and the average is $\frac{mk}n$. In an even pattern the numbers of beats have at most two values, $v$ and $v + 1$. So the average lies strictly between them, or all numbers are equal to it. In both cases each single stretch differs from $\frac{mk}n$ by less than $1$.

The number of beats between the places $i$ and $i + m$ is $S(i + m) - S(i)$. So $D(i + m) - D(i)$ is less than $1$ in size. And $D$ comes back after a round, since $S$ grows by $k$ and $\frac{jk}n$ does too.

Now let $D$ be largest at $i$, and count from there. Then for all $m$ from $0$ to $n$
$$-1 < S(i + m) - S(i) - \frac{mk}n \le 0 .$$
So $S(i + m) - S(i)$ is a whole number that is at most $\frac{mk}n$ and larger than $\frac{mk}n - 1$. There is only one such number, $\left\lfloor \frac{mk}n \right\rfloor$. So after $i$ the beats are where the remainder pattern has them.
:::

The remainder has left no choice. One may only choose where to begin.

## The remainder has to be shared out too

Look at the distances from one beat to the next. In the tresillo they are $3, 3, 2$. For the seven years in nineteen, beginning with the third year, they are $3, 2, 3, 3, 3, 2, 3$.

:::try gaps
Let $n = qk + r$ with $0 \le r < k$. Show that in an even pattern of $k \ge 1$ beats every distance is $q$ or $q + 1$. How many long distances are there? And how are they distributed?
+++ A hint
Where is the $i$-th beat? It is the first place $j$ with $\frac{jk}n \ge i$.
+++ Ours
The sum of the $k$ distances is $n$. In the pattern of the remainders the $i$-th beat is at the first $j$ with $j \ge \frac{in}k$. So it is $\frac{in}k$, rounded up. The sum of $m$ distances, one after the other, is a difference of two such numbers, $\frac{(i + m)n}k$ and $\frac{in}k$, each rounded up. This has only two neighbouring values, whatever $i$ is, as with rounding down.

For $m = 1$ these are $q$ and $q + 1$, or only $q$ if $r = 0$. If $s$ of the distances are long, then $n = qk + s$, so $s = r$. And in general, among $m$ distances in a row the number of long ones has only two neighbouring values. *So the long distances are themselves an even pattern: $r$ among $k$.*
:::

So sharing out seven beats in nineteen places leads to the question how one shares out $5$ long distances among $7$, since $19 = 2 \cdot 7 + 5$. This leads to $2$ among $5$, and then to $1$ among $2$. It is Euclid's algorithm again, and each time the remainder is the new number of beats.

E. Bjorklund had to [distribute pulses over the time slots](https://cgm.cs.mcgill.ca/~godfried/publications/banff.pdf) of an accelerator for neutrons as evenly as possible, and built the patterns in this way, by distributing the remainder again and again. Godfried Toussaint noticed in 2005 that the results are rhythms which people play in many parts of the world.

:::try calendar
Our own calendar has $97$ leap years in $400$ years: every fourth year, but not $1700$, $1800$, $1900$, $2100$ and so on. Is this an even pattern? What would the distances have to be?
+++ Ours
No. As $400 = 4 \cdot 97 + 12$, the distances would have to be $4$ and $5$, twelve of them long. In our calendar the distance is $4$ or $8$, for instance from $1896$ to $1904$. The rule was made so that one can keep it in mind, and not so that it is even.
:::

# Pieces of bread
@ What if one always takes the largest piece?

Fibonacci wrote in 1202 how one can write a fraction as people did in ancient Egypt: as a sum of *different* pieces $\frac12, \frac13, \frac14, \dots$, each of them the $m$-th part of a loaf. So $\frac25$ is not $\frac15 + \frac15$, but $\frac13 + \frac1{15}$.

:::piece bread
:::

*Cut the rest away.* "Largest" takes the largest piece that fits. Or choose the piece yourself.

:::try greedy
Let $0 < \frac pq < 1$. Always take the largest piece that fits into the rest. Show that this comes to an end after at most $p$ pieces, and that they are all different.
+++ A hint
The largest $\frac1m$ that is not larger than $\frac pq$ has $m \ge \frac qp$. What is the numerator of the rest?
+++ Ours
Let $m$ be the smallest whole number with $mp \ge q$. Then
$$\frac pq - \frac1m = \frac{mp - q}{mq}, \qquad 0 \le mp - q < p .$$
The numerator becomes smaller in each step, also if one can cancel. After at most $p$ steps it is $0$.

The rest is less than $\frac1{m - 1} - \frac1m = \frac1{m(m - 1)}$, because $\frac1{m - 1}$ did not fit. As $m \ge 2$, this is at most $\frac1m$. So the next piece is smaller than $\frac1m$.
:::

It is the same line as with the ropes: $q = mp - r$, rounded up. There the numerators led to $0$, and here they do too. The remainder decides that the method ends, and that is a proof that every fraction between $0$ and $1$ is a sum of different pieces.

But it does not decide more than that. Look at what happens to $\frac5{121}$:
$$\frac5{121} = \frac1{25} + \frac1{757} + \frac1{763309} + \cdots$$
The fourth denominator has $12$ digits and the fifth, which is the last, has $25$. And yet it is also
$$\frac5{121} = \frac1{33} + \frac1{121} + \frac1{363} .$$

*Taking the most at each step is a way that ends. It need not be a good way.* If one wants a short sum, one must look at the divisors.

:::try twopieces
Let $\frac pq$ be in lowest terms, with $p, q \ge 1$. Show that $\frac pq$ is a sum of two pieces $\frac1a + \frac1b$ (they may be equal here) if and only if $q$ has two divisors $d$ and $e$ whose sum is divisible by $p$. Then show that $\frac5{121}$ needs three pieces.
+++ A hint
If $d + e = pk$, divide by $kq$.
+++ Another hint
Conversely let $g$ be the greatest common divisor of $a$ and $b$, and $a = ga'$, $b = gb'$. Then $\frac1a + \frac1b = \frac{a' + b'}{ga'b'}$. What can be cancelled here?
+++ Ours
If $d + e = pk$, then $\frac pq = \frac{pk}{kq} = \frac d{kq} + \frac e{kq}$. As $d$ and $e$ divide $q$, these are the pieces with the denominators $k \cdot \frac qd$ and $k \cdot \frac qe$.

Conversely let $\frac pq = \frac{a' + b'}{ga'b'}$, where $a'$ and $b'$ have no common divisor but $1$. A prime that divides $a'b'$ divides exactly one of the two numbers, so it does not divide $a' + b'$. So whatever one can cancel is a divisor $s$ of $g$, and $p = \frac{a' + b'}s$, $q = \frac gs \cdot a'b'$. So $a'$ and $b'$ are divisors of $q$, and their sum is divisible by $p$.

The divisors of $121$ are $1$, $11$ and $121$. The sums of two are $2, 12, 22, 122, 132, 242$, and none is divisible by $5$. So two pieces are not enough. One piece is not enough either, because $\frac{121}5$ is not whole.
:::

:::try more
Can one also share out more than one loaf in different pieces? Write $3$ as a sum of different pieces of the form $\frac1m$, with $\frac11$ allowed. Show that it is possible for every positive fraction. You may use that $1 + \frac12 + \frac13 + \cdots$ grows beyond every bound.
+++ A hint
Begin with $1 + \frac12 + \frac13 + \cdots$ and stop in time.
+++ Ours
Let $x$ be the fraction. Take $1 + \frac12 + \dots + \frac1n$, as long as it is not larger than $x$. As the sum grows beyond every bound, there is a last $n$ for which this is so. (If $x < 1$, it is $n = 0$, and we know what to do.) The rest is less than $\frac1{n + 1}$. If it is $0$, we are ready. If not, take the largest pieces from now on. They are smaller than $\frac1{n + 1}$, so they have not been used yet, and we know that this ends.

For $3$ one comes to $1 + \frac12 + \dots + \frac1{10} = 2.928\dots$, and the rest $\frac{179}{2520}$ is divided into $\frac1{15} + \frac1{230} + \frac1{57960}$.
:::

:::answer 2
In the ropes, the rhythm and the bread there was the same line. **What does division with remainder decide,** and what does it leave open?
:::

# Three coins
@ Is one remainder enough for three?

In a shop there are boxes with $6$, $9$ and $20$ pieces. Which numbers of pieces can one buy? Not $7$ and not $19$, but $15$, $18$, $26$. Somewhere there is a last number that one cannot buy.

For two sizes $a$ and $b$ without a common divisor the answer is known: [the last one is $ab - a - b$](A:nt.division.coins). For three we need an idea.

:::try clock
Divide by $6$. If one can buy $n$ pieces, one can buy $n + 6$. So for each of the six remainders one needs to know only one number: which?
+++ A hint
Make a table with the remainders $0$ to $5$, and write under each of them the smallest number that one can buy and that leaves this remainder. Boxes of $6$ are no use for this.
+++ Ours
$$\begin{array}{c|cccccc} \text{remainder} & 0 & 1 & 2 & 3 & 4 & 5 \\ \hline \text{smallest} & 0 & 49 & 20 & 9 & 40 & 29 \end{array}$$
For example, $49 = 9 + 20 + 20$. All larger numbers with the same remainder can be bought, by adding sixes, and no smaller one can. So the last number that cannot be bought is $49 - 6 = 43$.
:::

So the division has turned a question about infinitely many numbers into one about a clock with six hours. Each box of $9$ moves the hand on by $3$ hours and costs $9$, each box of $20$ moves it by $2$ hours and costs $20$. *One wants to reach every hour as cheaply as possible.*

:::piece coins
:::

*Start at $0$ and buy boxes.* For each hour the piece keeps the cheapest way that you have found. When all of them are the cheapest possible, it says so.

:::law The clock of the coins
Let $a, b, c \ge 1$ be whole numbers with no common divisor of all three except $1$. For each remainder $i$ on division by $a$ let $w_i$ be the smallest number $by + cz$ with whole $y, z \ge 0$ that leaves the remainder $i$. Then all $w_i$ exist. A number $n \ge 0$ with the remainder $i$ can be paid with $a$, $b$ and $c$ if and only if $n \ge w_i$. So the largest number that cannot be paid is $\max w_i - a$ (and if this is negative, all can be paid), and exactly
$$\sum_i \left\lfloor \frac{w_i}a \right\rfloor$$
numbers cannot be paid.
:::

:::try prove
Prove the law. Then use it for two coins $a$ and $b$ without a common divisor, and find the largest number that cannot be paid, and how many such numbers there are.
+++ A hint
Why can every hour be reached? One would like to go backwards too, and one can, on a clock.
+++ Another hint
For two coins the hand goes round in steps of $b$. When does it reach each hour for the first time?
+++ Ours
The greatest common divisor of the three is $1$, so there are whole numbers with $1 = ax + by + cz$, some of them perhaps negative. On the clock $a$ does not count, and in place of $-1$ steps one can make $a - 1$. So with $y, z \ge 0$ one can move the hand on by exactly one hour, and so reach every hour.

If $n = ax + by + cz$ with $x, y, z \ge 0$, then $by + cz$ has the same remainder as $n$. So $n \ge by + cz \ge w_i$. Conversely, if $n \ge w_i$, then $n - w_i$ is a multiple of $a$ that is not negative. So $n$ can be paid. The numbers with the remainder $i$ that cannot be paid are those below $w_i$, that is, $w_i - a, w_i - 2a, \dots$ down to the first one that is not negative. There are $\left\lfloor \frac{w_i}a \right\rfloor$ of them. The largest of all is $\max w_i - a$.

With two coins one reaches the hours in the order $0, b, 2b, \dots, (a - 1)b$. These are $a$ different hours, since $a$ divides $jb$ only if it divides $j$. So these are the $w_i$. The largest gives $(a - 1)b - a = ab - a - b$. The number of those that cannot be paid is the sum of all $\frac{w_i - i}a$, and this is
$$\frac1a\left(b \cdot \frac{a(a - 1)}2 - \frac{a(a - 1)}2\right) = \frac{(a - 1)(b - 1)}2 .$$
:::

With two coins there is only one way round the clock. That is why there is a formula. With three there are junctions, and one has to look for the shortest way.

:::try steps
On the clock with $a$ hours, how many coins $b$ and $c$ does one need at most for the cheapest way to an hour? Why is this enough for a computer, if $a$ is small? What if $a$ has a hundred digits?
+++ Ours
At most $a - 1$. If one used more, one would have been at some hour twice, or at $0$ again. Leaving out what lies between would give a cheaper way to the same hour. So one has to try only finitely many ways, and there are quick methods for the shortest ways in a net with $a$ places.

But if $a$ has a hundred digits, the clock has too many hours to write them down. Then the division has made something finite out of something infinite, but not something small.
:::

In 1990 Frank Curtis [proved](https://en.wikipedia.org/wiki/Coin_problem) that for three coins there cannot be a formula of the kind $ab - a - b$, not even finitely many polynomials from which one chooses the right one in each case. Still there are methods that also work for large numbers. In 1992 Ravi Kannan [found one](https://en.wikipedia.org/wiki/Coin_problem) for each fixed number of coins. If the number of coins may grow too, the problem is as hard as the hard problems for which nobody knows a quick way.

So this is the limit. With two numbers, one remainder leads to the next, there is only one way, and at its end stands the answer. With three numbers one can still divide by one of them. But then there are two remainders left, and *which of them one should use next is not decided by the division*.

# Your turn
@ Where does a remainder hide?

## Four problems

There is no recipe on the page for these. In each of them one has to find what is divided by what.

:::try resistors
**Unit resistors.** You have as many resistors of $1$ ohm as you like. If something with $x$ ohm is put in series with one resistor, it has $x + 1$ ohm. If it is put in parallel with one, it has $\frac x{x + 1}$ ohm. Build $\frac{22}7$ ohm. Show that one can build every positive fraction, and say how many resistors your method needs.
+++ A hint
Go backwards, from $\frac pq$ to something simpler. When is it $x + 1$ with a positive $x$, and when $\frac x{x + 1}$?
+++ Ours
From $\frac pq > 1$ go back to $\frac{p - q}q$, and from $\frac pq < 1$ go back to $\frac p{q - p}$, for with $x = \frac p{q-p}$ it is $\frac x{x+1} = \frac pq$. In both cases the smaller number is taken from the larger one. That is Euclid's game with the smallest moves, and in lowest terms it leads to $\frac11$, a single resistor.

For $\frac{22}7$ one has $\frac{22}7 \to \frac{15}7 \to \frac87 \to \frac17 \to \frac16 \to \dots \to \frac11$. So one takes seven resistors in parallel, and puts three in series with them: ten resistors. In general the number is the sum of the quotients in Euclid's algorithm. For $22$ and $7$ they are $3$ and $7$. (Often there are cleverer circuits with fewer resistors.)
:::

:::try keys
**The black keys.** On a piano the white and the black keys repeat every twelve keys, and seven of the twelve are white. Show that the seven white ones are an even pattern. Then show without a calculation that the five black ones are one too.
+++ A hint
Look at the distances between white keys, or find a key from which on the rule with the remainders holds.
+++ Ours
From C on, the white keys are on the places $0, 2, 4, 5, 7, 9, 11$. The remainders of $7j$ on division by $12$ are $0, 7, 2, 9, 4, 11, 6, 1, 8, 3, 10, 5$ for $j = 0, 1, \dots, 11$. They are less than $7$ for $j = 0, 2, 4, 6, 7, 9, 11$. These are the distances $2, 2, 2, 1, 2, 2, 1$. For the white keys they are $2, 2, 1, 2, 2, 2, 1$, and if one begins with F, $2, 2, 2, 1, 2, 2, 1$. So the white keys from F on are the pattern of the remainders.

If a stretch of $m$ keys has $w$ white ones, it has $m - w$ black ones. Two stretches of the same length differ in the white keys by at most $1$, so also in the black keys. In general, *what an even pattern leaves out is an even pattern*.
:::

:::try mirror
**In the mirror.** Somebody has made a mess of two ropes by twists and turns. In a mirror that lies on the table one sees the ropes from below, so that at each crossing the other rope is on top. For which numbers are the ropes and their mirror image the same, while the ends are held?
+++ A hint
What does a twist look like in the mirror? What becomes of the number?
+++ Ours
In the mirror each corner stays where it is, a twist becomes a backward twist, and a turn stays a turn. So $x + 1$ becomes $x - 1$, and since $-\frac1{-x} = -\left(-\frac1x\right)$, the mirror image of the ropes with the number $x$ has the number $-x$. It arises from the beginning by twists and turns too, because a backward twist is "turn, twist, turn, twist, turn".

So they are the same only if $x = -x$. That is $0$ or $\infty$. *Two ropes that are really tangled are never their own mirror image*, as long as the ends are held. (Here "the same" means that one can be moved into the other on paper by the three moves.)
:::

:::try neighbours
**Neighbouring coins.** There are coins with the values $a, a + 1, a + 2, \dots, a + k$, where $a \ge 2$ and $k \ge 1$. Which is the largest amount that cannot be paid?
+++ A hint
Which remainders on division by $a$ can one reach with $m$ coins?
+++ Ours
With $m$ coins one reaches the amounts $ma, ma + 1, \dots, ma + mk$, all of them. So for the remainder $i$ with $1 \le i \le a - 1$ one needs at least $m \ge \frac ik$ coins, and with the smallest such $m$ the cheapest amount is $ma + i$. It is largest for $i = a - 1$. Subtract $a$: the largest amount that cannot be paid is
$$\left\lceil \frac{a - 1}k \right\rceil a - 1,$$
where $\lceil x \rceil$ means $x$ rounded up. For $k = 1$ this is $a^2 - a - 1$, as it should be, and for $k \ge a - 1$ it is $a - 1$.
:::

## Still open

**Four over $n$.** In 1948 Paul Erdős and Ernst Straus asked whether $\frac4n$ is always a sum of three pieces, that is,
$$\frac4n = \frac1x + \frac1y + \frac1z$$
with positive whole numbers for each $n \ge 2$. The largest piece that fits leaves the numerator $3$ at most, so four pieces are always enough. If $n$ leaves $3$ on division by $4$, the first remainder is $1$ and two are enough. The question has been [checked for all $n$ up to $10^{17}$](https://en.wikipedia.org/wiki/Erd%C5%91s%E2%80%93Straus_conjecture). In general nobody has found a proof that others accept.

**Only odd pieces.** Take a fraction with an odd denominator, and cut off the largest piece $\frac1m$ with *odd* $m$, again and again. Now $m$ can be larger by one than one would like, and the numerator of the rest need not become smaller. Does it end all the same? It did in every case that anybody has tried, and [nobody knows why](https://en.wikipedia.org/wiki/Odd_greedy_expansion). The argument that carried everything so far, "the remainder is smaller", is missing. And nothing has been found to replace it.

:::answer 3
**What does division with remainder decide?** Answer for the last time. Say what the quotients decide, what the remainders decide, and what they do not decide.
:::

:::ours
**Our answer.** Division with remainder replaces a pair of numbers by a smaller one, and loses nothing that the two have in common. Because the remainder is a whole number, smaller than the divisor and never negative, one can do this only finitely often. So it decides, first of all, that something ends: a game, the untying of two ropes, the cutting of a loaf.

The last remainder other than $0$ is what the two numbers have in common. The quotients are the way there, and they know more. They say who wins, how one must twist and turn, and where the beats of an even rhythm lie. For ropes that were made by twists and turns, and for patterns that are even, there is nothing else to know: a fraction in the one case, two numbers and a beginning in the other.

And division makes infinitely many cases into finitely many, one for each remainder. With two coins this already is the answer. But the remainder says that a way ends, not that it is short. The largest piece can lead to monstrous numbers. And with three coins the remainders leave a choice, and one has to search.
:::

:::found
- Who wins Euclid's game, and why the players cannot change its last number
- How two ropes are untied with two moves, and why a fraction knows all about them
- Numbers on a rope that no movement can change
- What "as evenly as possible" means, and why there is only one such pattern
- Every positive fraction is a sum of different pieces, and which ones are a sum of two
- The clock of three coins
:::
