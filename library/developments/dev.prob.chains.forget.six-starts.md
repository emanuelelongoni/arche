---
id: dev.prob.chains.forget.six-starts
title: When does a random walk forget where it began?
status: draft
commission: the reading "what-chain" of the inquiry "chains" in docs/proposals/levels (issue 3234)
mathematics: dev.prob.chains.forget.six-starts/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
---

Throw a hundred dice and lay them in a row, just as they fell. Now choose one of the first six in secret, without looking at the numbers, and read it. If it shows $4$, go on by four dice and read that one. Go on by as many dice as it shows, and so on, until the next step would lead out of the row. Then you stop on some die.

The dice were thrown only once, and they lie still. Six people can choose six different beginnings.

*On how many different dice will they end?*

:::write guess line | Write your guess
How likely is it that all six end on the same die? Write down a chance in percent, and say whether it would become larger or smaller with a longer row.
:::

::live prob-chains/own-row

## The one who is behind

The dice are fair and independent of each other. The starts are chosen without looking at the dice, and we uncover each number only when it is read. First let the row go on for ever, so that nobody has to stop. Take two of the six walkers. They stand at different places, at most five dice apart. The dice lie still, so the path of each walker through the row is fixed, whichever of them we follow first. Only the number of moves until they are together depends on the order. So we make a rule that helps us: *as long as they are apart, the one who is behind moves.*

:::pause
The walker who is behind is $g$ places behind the other one, with $1 \le g \le 5$. What is the chance that they are together after this one move?
+++
Exactly $\frac16$. The die must show $g$, and each of the numbers $1, \ldots, 5$ is on the die once. *The chance is the same for every distance.*
:::

If it shows another number, the two are again at most five places apart. For a number smaller than $g$ the walker stays behind. For a larger one they jump ahead, by at most five places. So the same thing begins again.

And the next die is a new one. The walker who is behind reads a die that lies further on than all those from which somebody has moved before. So nobody has used it yet. *Each move brings the two together with the chance $\frac16$, whatever has happened before.*

:::figure row
Two walkers in one row of dice. The one who is behind moves, until the other one is hit. From then on there is only one path.
:::

:::atom prob.mixing.dice-row | Six walkers on a row of dice
The chance that two walkers are still apart after $j$ such moves is $\left(\frac56\right)^j$. With a chance of more than $98$ percent all six paths have run into one within the first $98$ dice.
:::

:::pause
Why $98$ dice? The places of two walkers have at most the sum $11$ at the beginning, and each move makes the sum larger by at most $6$. How many moves can we allow, if a meeting within these moves must surely lie among the first $98$ dice?
+++
After at most $31$ moves the sum is at most $11 + 186 = 197$. So if the two meet by then, twice their place is at most $197$, and their place is at most $98$. The chance to be still apart after $31$ moves is $\left(\frac56\right)^{31} < 0.0036$. Now compare one walker with each of the other five. The chance that at least one of these five meetings fails is at most five times as large, and this is less than $0.018$. If all five succeed, all six paths are the same from the last of these five meeting places on. A row that ends after $98$ dice or later contains this place, so there all six stop on the same die.
:::

The estimate is generous. One can calculate the chance exactly, if one builds the row from its end. For each of the first six dice remember only which of the others leads to the same end. If one puts a new die in front and it shows $d$, it leads to the same end as the die that was at the place $d$ before, or it is an end itself if there was none. So only the finitely many ways to divide six places into groups have to be followed, with six equally likely numbers in each step. This gives a chance of more than $99.9$ percent that all six agree in a row of a hundred dice, and already $52$ dice give more than $98$ percent.

So the end knows almost nothing of the choice, although no die was thrown after the choice. *What makes one forget is not that something new happens. Two pasts have led to the same present, and only the present decides how one goes on.*

Magicians use this. Somebody counts secretly through a deck of cards in this way. The magician counts secretly, too, from a beginning of their own, and names the last card of their own count. If the two paths have met, it is the right card. The trick is known as *Kruskal's count*, after Martin Kruskal.

::drills row

## Only the present counts

A walk of this kind has a name. (In a finite row think of one more state, "finished". One goes there when the next step would lead out of the row, and stays there for ever. Each die is read at most once, so for a single walker the chances of the next step depend only on the place.)

:::atom prob.chains.chain | Markov chains
Let $S$ be a finite set of places, at least one, also called *states*. For each state $x$ let $p_{xy} \ge 0$ be the chance to go from $x$ to $y$ in the next step, with $\sum_y p_{xy} = 1$. A walk that follows these chances, whatever happened before it came to $x$, is a *Markov chain*.
:::

Write the chances as a square $P$, with a row for each state. Its rows have the sum $1$. If one wants the chances after two steps, one adds up over the place in the middle: $\sum_z p_{xz}p_{zy}$. This is the entry of $P^2$. In the same way [the chances after $t$ steps are the entries of $P^t$](/atom/prob.chains.steps).

Here is a chain with two rooms. From the first room one stays or changes, each with the chance $\frac12$. From the second room one always changes. As a square this is
$$P = \begin{pmatrix}\frac12 & \frac12\\ 1 & 0\end{pmatrix} .$$

:::pause
Find the chance to be in the first room after $0$, $1$, $2$ and $3$ steps, once for a beginning in the first room and once for one in the second. How does the difference go on?
+++
From the first room: $1, \frac12, \frac34, \frac58$. From the second: $0, 1, \frac12, \frac34$. The differences are $1, -\frac12, \frac14, -\frac18$. In each step the difference is multiplied by $-\frac12$. *So after ten steps the start changes the chance by less than one thousandth.* The first column of $P^t$ holds these two chances. So the two rows of $P^t$ become more and more equal.
:::

We say that a chain *forgets its start* if for every place $z$ and any two starts $x$ and $y$ the difference between the chances to be at $z$ after $t$ steps tends to $0$.

## Two knights

Must a chain forget? If there are two parts, and one can never get out of either of them, then surely not. But suppose that one can get from every place to every place. Such a chain is called *irreducible*. It seems that nothing can prevent this walk from forgetting.

:::pause no
A knight jumps about on an empty chessboard, each possible move with the same chance. A knight can reach every square from every square: two squares with a common side are joined by three moves, for example $(0, 0) \to (1, 2) \to (3, 1) \to (1, 0)$. This needs a piece of four by three squares. On the board there is always room for it, if one turns or mirrors the way and perhaps runs through it from the other end. Does this walk forget its start?
+++
No. A knight changes the colour of its square in every move. If it stands on a white square after $1000$ moves, it began on a white one. Two knights that begin on squares of different colours are never on the same square *at the same time*, however long they jump.
:::

So [it is not enough that one can get everywhere](/atom/prob.mixing.false-periodic). The word that is missing is "when". If two starts never lead to one place at the same time, then somebody who knows the time can tell them apart for ever.

:::note
*Even and odd.* This is the usual way in which a walk fails to forget. We shall meet it again with fleas and on a ring.
:::

:::pause no
Is it necessary that one can get from every place to every place?
+++
No. Think of a single trap that can be reached from everywhere and that nobody leaves. With finitely many states the chance to be still outside after $t$ steps tends to $0$: from every place one gets into the trap within some fixed number of steps with at least a fixed positive chance. So for every start the chance to be in the trap tends to $1$, and the start is forgotten. (After a finite time a walker may well be still outside.)
:::

::drills knights

## Two walkers

Now let any chain with finitely many states be given, and suppose that from any two starts *two walkers can be at one place at the same time*. We copy the proof with the dice.

Send two walkers off, from $x$ and from $y$. As long as they are at different places, they move independently of each other. As soon as they are at one place, they go on together, hand in hand.

Each of them, seen alone, follows the rule of the chain. So the first one is at $z$ after $t$ steps with the chance $(P^t)_{xz}$ and the second one with the chance $(P^t)_{yz}$.

:::pause
Let $T$ be the time at which they meet. Compare the two chances. In which cases can one walker be at $z$ after $t$ steps and the other one not?
+++
Only if they have not met yet, so only if $T > t$. Therefore
$$\bigl|(P^t)_{xz} - (P^t)_{yz}\bigr| \le P(T > t) .$$
The same holds with any set of places instead of $z$.
:::

*A statement about the powers of a matrix has become a question about a meeting.* And it is easy to see that they meet.

By assumption two paths of the same length lead from $x$ and from $y$ to one place. As long as the walkers are apart they move independently. So there is a positive chance that each of them follows exactly its path, unless they meet even earlier. There are only finitely many pairs of starts. So some number $n$ of steps and some chance $\varepsilon > 0$ are good for all pairs: *in each block of $n$ steps they meet with a chance of at least $\varepsilon$, wherever they are.* The chance that this fails in $j$ blocks one after the other is at most $(1 - \varepsilon)^j$.

:::atom prob.mixing.forgets | When a walk forgets where it began
A chain on finitely many states forgets its start exactly if from any two starts two walkers can be at one place at the same time. Then there are $c > 0$ and $\theta < 1$ such that the chance of any event at the time $t$ depends on the start by at most $c\,\theta^t$. (An event is any set of places where the walker can be.)
:::

:::pause
And why is the condition necessary?
+++
Suppose that the chain forgets, and take two starts $x$ and $y$. After $t$ steps the chances for the start $y$ have the sum $1$. So some place $z$ has at least the chance $\frac1{|S|}$. If $t$ is large, the chance of $z$ for the start $x$ differs from it by less than $\frac1{|S|}$, so it is not $0$ either. *From both starts one can be at $z$ at the same time.*
:::

This way to prove something is called *coupling*: one lets two random things run together, so that their meeting says what one wants to know.

If one can get from every place to every place, the usual question is [whether the lengths of the round trips have a common divisor greater than $1$](/read/dev.lin.positive.zeros.three-year-beetles). Two walkers decide the question without divisors, and also for chains in which one cannot get everywhere, for example with a trap.

::live prob-chains/own-pair

::drills meeting

:::write whole-proof proof | A room that everybody visits
Let $a$ be a state and $0 < \varepsilon < 1$, and suppose that $p_{xa} \ge \varepsilon$ for every state $x$. So from everywhere one goes to $a$ in the next step with a chance of at least $\varepsilon$. Prove that the chance of any event at the time $t$ depends on the start by at most $(1 - \varepsilon)^t$.
+++ hint
Let the two walkers toss one common coin that shows heads with the chance $\varepsilon$.
+++
In each step first toss a coin that shows heads with the chance $\varepsilon$. For heads the walker goes to $a$. For tails the walker goes from $x$ to $y$ with the chance
$$\frac{p_{xy} - \varepsilon\,[y = a]}{1 - \varepsilon} ,$$
where $[y = a]$ is $1$ for $y = a$ and $0$ otherwise. These numbers are not negative, because $p_{xa} \ge \varepsilon$, and their sum over $y$ is $1$. In all, the chance to go from $x$ to $y$ is $\varepsilon\,[y = a] + \bigl(p_{xy} - \varepsilon\,[y = a]\bigr) = p_{xy}$. So the walker follows the chain.

Now let two walkers use *the same* coin. After tails they move independently as long as they are apart, and once they are together they stay together. At the first heads both go to $a$ and have met. So they can be apart after $t$ steps only if all $t$ tosses were tails, and this has the chance $(1 - \varepsilon)^t$. If an event at the time $t$ happens for one walker and not for the other, they are apart. So its two chances differ by at most $(1 - \varepsilon)^t$.
:::

## What is left?

In the example with the two rooms the chances tend to $\frac23$ for the first room and $\frac13$ for the second, from both starts. Such a row of chances with the sum $1$ is called a *distribution*. It is always like this: if a chain forgets, [the chances tend to one distribution](/atom/prob.mixing.forgets), and this is the only one that does not change in the next step.

Why do they settle at all, and do not only become equal? The chances after $s + t$ steps are an average of the rows of $P^t$, with the chances after $s$ steps as weights. If the rows of $P^t$ are nearly equal, every later row is nearly the same as they are.

What does this distribution say about the walk? [Where the walker is in the long run](/read/dev.prob.chains.share.knight-in-the-corner) is the next question, and it has an answer for the knight, too.

:::recall guess
With a hundred dice all six end on the same die in more than $99.9$ percent of all rows, and a longer row makes it still more certain: paths that have met stay together, and a further die at the end can make all six agree that did not agree before. (Let a row of $n \ge 6$ dice show $n - 1$ twos and then a one. Some of the six end on the die $n - 1$ and the others on the die $n$. One more die, whatever it shows, brings all of them to the die $n + 1$.) Whoever thought of six different ends has looked at the choice, which stays different, and not at the paths, which run into one. From a common place nobody can see where they came from. With other positive numbers on the dice it is still true that paths stay together once they have met. But how likely a meeting is depends on the numbers. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To compare two chances, let two walkers run and ask when they meet.
- The two may do together whatever they like, as long as each one alone follows the rule. Then the chances at the time $t$ differ at most by the chance that the two are apart at this time.
- If they also stay together after they have met, this is the chance that they have not yet met.
- "One can get everywhere" is not enough. Two walkers must be able to be at one place at the same time.
- If in each block of steps something succeeds with a chance of at least $\varepsilon$, whatever happened before, and $\varepsilon > 0$ is the same for all blocks, then the chance that it has not succeeded in the first $j$ blocks is at most $(1 - \varepsilon)^j$. So the chance that it never succeeds is $0$.
:::

## Problems

:::write odd proof | Which cities make one forget?
A city has at least two and only finitely many squares, and one can walk from every square to every other. Each street joins two different squares. In each step a walker takes one of the streets of the square where they are, each with the same chance. Show that this walk forgets its start exactly if the city has a round trip with an odd number of streets.
+++ hint
To and fro on one street takes two steps. So a walk can always be made longer by two.
+++
Suppose first that there is a round trip of odd length through the square $z$. From $x$ and from $y$ there are walks to $z$. If one of their lengths is even and the other one odd, add the round trip to one of them. Now both are even or both are odd. Make the shorter one longer by going to and fro, until they are equally long. So two walkers from $x$ and $y$ can be at $z$ at the same time, and the walk forgets.

Suppose now that all round trips are even. Let $x$ and $y$ be the two ends of a street. If two walks of the same length $t$ led from $x$ and from $y$ to one square, then the first walk, the second one backwards and the street would form a round trip with $2t + 1$ streets. This does not exist. So from these two starts one is never at one place at the same time, and the walk does not forget.

*This is the same condition as for [a graph that needs more than two colours](/read/dev.comb.graphs.colouring.how-few-colours).* Without odd round trips [the side is the only thing that is remembered](/atom/x.prob.mixing.odd-circle).
:::

:::write cards proof | The trick with cards
Kruskal's count is done with $52$ cards in random order. An ace counts $1$, a jack, a queen or a king counts $5$, and every other card counts its number. You begin at one of the first ten cards.

(a) Why might it help the trick that a king counts $5$ and not $10$?

(b) Now consider an endless row of cards whose values are drawn independently and in the same way, each of the numbers $1, \ldots, 10$ with a positive chance, and let $\varepsilon$ be the least of these ten chances. Two walkers are at different places, at most $9$ apart. Show that the walker who is behind hits the other one in each move with a chance of at least $\varepsilon$, as long as they are apart.

(c) Why does this proof not hold word for word for a real deck?
+++ hint
For (b), how far apart can the two be after a move?
+++
(a) Let the walker behind move. Then the two are always at most $9$ apart, as (b) shows, so a card that counts $10$ never leads to a meeting in this move. A king that counts $5$ does so if the distance is $5$. Also more cards are read on average before the row ends. For follow one walker. Each card that is read is a random one of those not yet read. So we may use the same sequence of cards for both rules. With kings that count $5$ the walker is after each number of cards at most as far as with kings that count $10$, and sometimes one card more fits into the row.

This makes it plausible that the trick succeeds more often, but it is no proof. There are single decks in which it works with $10$ and fails with $5$. Let two people begin at the places $1$ and $2$. Put a king at $1$, nines at $2$, $43$ and $46$, tens at $6$, $16$, $26$ and $36$, and eights at $11$, $19$, $27$ and $35$. If the king counts $10$, both come to $11$. If it counts $5$, the first one ends at $46$ and the second one at $52$.

(b) The one who is behind moves by at least $1$ and at most $10$ places. So if they were at most $9$ apart before, they are at most $9$ apart after the move. If the distance is $g$, with $1 \le g \le 9$, the card must have the value $g$, and this has a chance of at least $\varepsilon$. As in the row of dice nobody has moved from this card before, so it is independent of the past.

(c) In a real deck the values are not independent. If many small cards have been seen, fewer are left. So the chance in each move depends on the past. How often the trick works with a real deck has to be found in another way.
:::

:::write lost proof | Nothing in between
Suppose that a chain on finitely many states does not forget its start. Show that there are two starts $x$ and $y$ such that somebody who knows $t$ and sees the walker at the time $t$ can always tell which of the two starts it was, without any mistake.
+++ hint
Use the theorem, in the direction that has the longer proof.
+++
If from any two starts two walkers could be at one place at the same time, the chain would forget, by the theorem. So there are starts $x$ and $y$ for which this fails, for every $t$. Let $A_t$ be the set of the places that one can reach from $x$ in exactly $t$ steps, and $B_t$ the same for $y$. They have no common place. The walker is in $A_t$ for the start $x$ and in $B_t$ for the start $y$.

*So there is nothing in between: either all starts are forgotten, and at least at a geometric rate, or some two can be told apart for ever with certainty.*
:::
