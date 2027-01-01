---
id: dev.prob.chance.symmetry.nine-or-ten
title: When are cases equally likely?
status: draft
commission: the reading "when-equally-likely" of the inquiry "chance-means" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.chance.symmetry.nine-or-ten/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.set.maps.composite.the-way-back]
---

Three dice are thrown. You win if the sum is $9$, I win if it is $10$, and otherwise we throw again. Each new throw has the same chances, whatever has come before. Is this a fair game? You write down all the ways to make each sum.

| the sum $9$ | the sum $10$ |
|---|---|
| $1 + 2 + 6$ | $1 + 3 + 6$ |
| $1 + 3 + 5$ | $1 + 4 + 5$ |
| $1 + 4 + 4$ | $2 + 2 + 6$ |
| $2 + 2 + 5$ | $2 + 3 + 5$ |
| $2 + 3 + 4$ | $2 + 4 + 4$ |
| $3 + 3 + 3$ | $3 + 3 + 4$ |

Six ways for you and six ways for me. Both lists are complete. And yet I am more likely to win than you. Players noticed this four hundred years ago. It puzzled them so much that Galileo was asked to explain it.

:::write guess line | Your guess
Are all twelve lines of the table worth the same? If not, which one is worth least?
:::

## Paint the dice

The three dice look alike. So paint one red, one green and one blue. The paint does not change how they fall, but now we can say more about a throw: red shows $r$, green shows $g$, blue shows $b$. Such a complete report $(r, g, b)$ is called an *outcome*. There are $6 \cdot 6 \cdot 6 = 216$ of them.

Now take the red die between two fingers, just before the throw, and turn it so that another side is on top. Would you pay more for your bet after this turn, or less? *We assume that the turn changes no chance.* This says something about the die and also about the throw. The die is a good cube, and it is thrown so wildly that it does not matter how it lay in the hand. (If you let it drop from a small height without a spin, it does matter.) Now imagine the same movement of the hand once without the turn and once with it. Where red would have shown $1$, it now shows $3$, say, and the other dice show what they showed before. *So two outcomes have the same chance if a turn of the red die carries one to the other.*

:::pause
A turn can bring any side of a cube to the place of any other side. Which outcomes can you reach from $(1, 4, 4)$ if you may turn the red die, the green die and the blue die, one after the other?
+++
All of them. To reach $(3, 3, 3)$, turn the red die so that the $3$ comes to the place of the $1$. Then turn the green die, and then the blue one, so that a $3$ comes to the place of the $4$. In the same way one reaches every triple. By our assumption no turn changes a chance, so all $216$ triples have the same one. Together they have the chance $1$, so each has $\frac1{216}$.
:::

Think of the whole chance as one unit of sand. It lies on $216$ places in $216$ equal grains. That is all we know, and it is enough to count.

What happens to the grains if we wash the paint off? The outcomes $(1, 4, 4)$, $(4, 1, 4)$ and $(4, 4, 1)$ now look the same, and on the line $1 + 4 + 4$ of the table lie three grains.

:::pause
How many grains lie on $1 + 2 + 6$, and how many on $3 + 3 + 3$? Count the grains for the sum $9$, and then for the sum $10$.
+++
Three different numbers can be given to the three dice in $6$ ways, two equal ones and another one in $3$ ways, and three equal ones in $1$ way. So

$$\begin{aligned} 9 &: \quad 6 + 6 + 3 + 3 + 6 + 1 = 25, \\ 10 &: \quad 6 + 6 + 3 + 6 + 3 + 3 = 27 . \end{aligned}$$
:::

[The heaps on the lines are not equally high.][^sand] The chances are $\frac{25}{216} \approx 0.116$ and $\frac{27}{216} = 0.125$. Out of a thousand throws, that is about nine more for me on average. And the game? That $n$ throws in a row decide nothing has the chance $\left(\frac{164}{216}\right)^n$, and this goes to $0$. So the game comes to an end with the chance $1$. Of the $52$ outcomes that end it $27$ are good for me, and so I win with the chance $\frac{27}{52}$.

[^sand]: ![heaps]
  Three lines of the table, with the outcomes that belong to them. Without colours the outcomes over one line look alike. So their grains fall on one heap.

:::recall guess
The line worth least is $3 + 3 + 3$. It has a single grain. No line for the sum $10$ has only one, for $10$ is not three times a whole number. You wrote:
:::

:::pause no
Real dice are not painted. If nobody can tell the three dice apart, does it become right to give all lines of the table the same chance?
+++
No. The dice are three things, whether we can tell them apart or not, and each of them can be turned. A throw does not know who is watching, or how well they see.

But this is a fact about dice, and one has to look at the world to know it. [For light it is not so.][^bose]
:::

[^bose]: *Other dice.* Let light be in equilibrium with the walls of a warm box, and suppose that exactly three photons are in six states of equal energy. There physics does find that the lists without order are equally likely, and not the $216$ outcomes with colours. A list says how many photons are in each state. Write three marks in a row, with five strokes that separate the six states. Of the $8$ places one chooses $3$ for the marks, and so there are $\frac{8\cdot7\cdot6}{3\cdot2\cdot1}=56$ lists. All have the same energy, and in equilibrium all have the same weight. Bose saw this in 1924. If two photons change places, this is no new state of the light. So there is nothing that a colour could tell us.

Why did the table mislead us? Try to turn one die in it. What does a turn of the red die do to the line $1 + 4 + 4$? One cannot say, because the line does not tell which number is on the red die. The turn is a map on the outcomes, but not on the lines. *Six lines are six names. The turns of one die do not act on them, and no symmetry carries a line with six grains to a line with three or with one.*

::drills grains

## What a symmetry says, and what it leaves open

For the dice the symmetries told us everything. Must it be so? Take a thick coin that might come to stand on its edge. It has three outcomes: heads, tails, edge. You trust one symmetry, to turn the coin over before the throw, and you know nothing else.

:::pause
Which chances for heads, tails and edge are still possible?
+++
Heads and tails have the same chance $p$, because the turn exchanges them. The edge keeps what is left, $1 - 2p$. Here $p$ can be any number from $0$ to $\frac12$. (Whoever has seen the coin stand on its edge will exclude $\frac12$. But this comes from looking, and not from the symmetry.) About the edge the symmetry says nothing at all, and thin coins and thick ones do have different chances.
:::

So the outcomes fall into [families][^coin], here $\{\text{heads}, \text{tails}\}$ and $\{\text{edge}\}$. *Inside a family everything is shared equally. How much a family gets is open.* Let us say this in general, for it is always so.

[^coin]: ![coin]
  Turning the coin over exchanges heads and tails, and leaves the edge where it is.

Let $\Omega$ be a finite set that is not empty, the set of outcomes. A *probability* $P$ gives each outcome $\omega$ a weight $P(\omega) \ge 0$, and the weights have the sum $1$. An *event* is a set $A$ of outcomes, and its chance $P(A)$ is the sum of the weights of the outcomes in $A$.

A symmetry is [a map of $\Omega$ to itself that can be undone](/read/dev.set.maps.composite.the-way-back). If two maps change no chance, the one after the other doesn't change any either, and neither does the way back. So we may take all of them together. They form [a group][^group] $G$. The family of $\omega$, all outcomes $g\omega$ to which the group can carry it, is called its *orbit*. Two orbits are equal or have no outcome in common.

[^group]: *A group of symmetries* is a set of such maps. The map that moves nothing is in it, with two maps also the one after the other, and with each map its inverse. So if $\omega'$ can be reached from $\omega$, one can also go back. That is why different orbits never overlap.

Now turn this round. Let $G$ be any group of symmetries of $\Omega$, the changes that we trust. We call $P$ *invariant* if none of them changes the chance of an event: $P(gA) = P(A)$ for all $g$ in $G$ and all events $A$.

:::pause
Show that $P$ is invariant exactly if any two outcomes of the same orbit have the same weight.
+++
If $P$ is invariant and $\omega' = g\omega$, take the event $A = \{\omega\}$. It gives $P(\omega') = P(\omega)$.

Now let the weights be equal within each orbit. The map $g$ carries the outcomes in $A$ one by one to those in $gA$, and each keeps its weight, because it stays in its orbit. So the two sums $P(A)$ and $P(gA)$ are equal.
:::

This turns a question about chances into a question about orbits. Let $\Omega_1, \dots, \Omega_k$ be the orbits, with $n_1, \dots, n_k$ outcomes. If the orbit $\Omega_i$ has the chance $w_i$, its $n_i$ outcomes share it equally, and each gets $\frac{w_i}{n_i}$. And conversely, choose any numbers $w_i \ge 0$ with the sum $1$ and share them out like this. The weights are equal within each orbit, so the probability is invariant.

:::atom prob.chance.symmetry | What symmetries say about chances
Let a group of symmetries act on a finite set $\Omega$ that is not empty. Let the orbits have $n_1, \dots, n_k$ elements.

For any numbers $w_1, \dots, w_k \ge 0$ with the sum $1$ there is exactly one invariant probability that gives the orbit number $i$ the chance $w_i$. Each outcome in this orbit has the weight $\frac{w_i}{n_i}$. There are no other invariant probabilities.

So there is only one invariant probability if and only if there is only one orbit. Then all outcomes are equally likely.
:::

With two orbits or more there are infinitely many, because one can move weight from one orbit to another as one likes. *Equally likely is what remains when symmetries leave no choice.* If a group carries each outcome to every other, one says that it acts *transitively*, and the probability with equal weights is called *uniform*.

::drills orbits

## Trust less

Now somebody tells you that the green one of two dice may be loaded, and nobody knows how. You trust only the red one: whatever green shows, a turn of the red die changes no chance.

:::pause
How likely is the sum $7$ now? And what about the sum $6$?
+++
The sum $7$ still has the chance $\frac16$. There are six orbits, one for each number on the green die. Whichever number green shows, exactly one of the six red numbers makes it a $7$. So the event takes one sixth of each orbit, and it doesn't matter how much each orbit weighs.

For the sum $6$ this holds as long as green shows at most $5$. If green shows $6$, no red number helps, and the share is $0$. So the chance is somewhere between $0$ and $\frac16$, and it depends on how green is loaded.
:::

*One honest die is enough to make the sum $7$ honest.* So one can know the chance of an event without knowing all the weights. In general an event $A$ takes some share of each orbit, and it gets the same share of the orbit's chance:

$$P(A) = w_1 \cdot \frac{|A \cap \Omega_1|}{n_1} + \dots + w_k \cdot \frac{|A \cap \Omega_k|}{n_k} .$$

This is a mean of the shares, weighted with the chances of the orbits, and these chances are free. *So the chance of $A$ lies between the smallest and the largest share, and every number between them is possible. For if the smallest share is $a$ and the largest is $b$, give all the weight to one orbit with the share $a$ and one with the share $b$. Moving weight from the first to the second, one passes through all numbers from $a$ to $b$. The symmetries fix the chance of $A$ exactly if $A$ takes the same share of each orbit.*

Choose for yourself what you trust. One of the four changes turns both dice as if they were glued together, with equal numbers to the same side. You can also add round a clock with six hours, where $1$ comes after $6$. Which symmetries are enough, each by itself, to know the chance of every hour?

::live prob-chance/own-symmetries

On the clock, turning both dice glued together is not enough. Two equal numbers [stay equal][^glued], and they lead only to the hours $2$, $4$ and $6$. Exchanging the dice is not enough either, for it leaves $(1, 1)$ where it is. But one trusted die settles everything. Whatever green shows, the six red numbers lead to the six hours, [each of them once][^clock]. And this settles more than a game.

[^glued]: The glued dice have three orbits. Turn them until red shows a given number. If green shows the same number as red, it always will, and if it shows the opposite one, this stays so too. That makes $6$ and $6$ outcomes. Otherwise green shows one of the four sides beside red's, and quarter turns that leave red's number on top bring each of these four to every other. That is one orbit with $24$ outcomes. But if one may exchange the dice as well as turn red alone, one can also turn green alone: exchange, turn red, exchange again. Then every outcome leads to every other.

[^clock]: ![clock]
  The other dice have brought the hand to $4$. The six numbers of my die, on the arrows, lead from there to six different hours.

:::pause
Six people want to choose one of them by lot. Each has brought a die, and nobody trusts any die except their own. How can they choose so that all six are content?
+++
They take the numbers from $1$ to $6$ as names. Each throws for themselves under a cup, so that no throw has an influence on another one, and nobody can choose a number after seeing another. Then all cups are lifted, and the six numbers are added round the clock. The hour is the name of the one who is chosen.

Ask me why I am content. I trust my die, and I know that my throw was independent of the others. Whatever the other five show, its six numbers lead to six different people. So each of us is chosen with the chance $\frac16$, even if the other five dice are loaded and their owners have made a plot against me. Ask the next one, and you hear the same reason about another die.
:::

*Six people who do not agree about a single die agree about the result.* One honest die is enough if it is thrown independently of all others, and nobody has to know [which one it is][^pad]. (That each die alone is fair would not be enough. If six fair dice always showed the same number, the hour would always be $6$.)

[^pad]: *The same idea hides a secret.* Add a fair die, thrown in secret and independently of everything else, to a secret number from $1$ to $6$, round the clock. Whatever the number was, all six results are equally likely. So whoever sees the result learns nothing. This cipher is called the *one-time pad*, because each throw may be used only once.

## Which symmetry do you mean?

Toss a coin twice. How likely is it that heads comes at least once? D'Alembert answered in the great French Encyclopédie, in 1754. If the first toss is heads, one can stop. So there are three cases: heads; tails, then heads; tails, then tails. In two of them heads has come. So the chance is $\frac23$.

:::pause
Say what is wrong, without calculating the right number first. Which symmetry would d'Alembert need?
+++
Symmetries that carry each of his three cases to every other. But there is not even one that carries "heads" to "tails, then heads". The symmetries that we trust turn the coin over before the first toss, or before the second one. They act on the four outcomes $HH$, $HT$, $TH$, $TT$ and carry each to every other. The case "heads" consists of two of them, and each of the other two cases is a single one. So the chance is $\frac34$.
:::

:::atom prob.chance.false-equal-cases | Three results are not three thirds
*It is false* that a quantity which takes $n$ values, each with a positive chance, takes each of them with the chance $\frac1n$. The number of heads in two independent tosses of a fair coin takes the values $0$, $1$, $2$ with the chances $\frac14$, $\frac12$, $\frac14$.
:::

So a list of cases is never an argument, however complete it is. If two people quarrel about a chance, ask each of them: *which change do you believe to make no difference?* Often the quarrel ends there, because one of them has no answer. If both have one, and both have counted correctly, they disagree about the world, not about mathematics. That a turn of a die doesn't matter is no theorem. It is false for a loaded die, and one has to look and try. The theorem only says what follows if it is true.

[Chances can also be equal where nobody sees a symmetry.][^fair] The theorem does not exclude this. Perhaps a crooked stone falls on each of its six sides equally often. Then this is a fact about how stones fall, and nobody will read it off its shape.

[^fair]: If all weights are equal, then every exchange of outcomes leaves them equal. So there always is a symmetry of the chances. But one finds it after the weights, and it cannot serve as a reason for them.

::drills quarrel

:::write whole-proof proof | From symmetries to chances
A group acts on a finite set $\Omega$ that is not empty. Show without looking back: there is only one invariant probability on $\Omega$ if and only if there is only one orbit.
+++ hint
First show that two outcomes in the same orbit have the same weight.
+++ hint
If there are two orbits, find two different invariant probabilities.
+++
Let $P$ be invariant and $\omega' = g\omega$. Then $P(\omega') = P(g\{\omega\}) = P(\omega)$. So the weights are equal within each orbit.

*One orbit.* All $|\Omega|$ weights are equal and have the sum $1$. So each is $\frac1{|\Omega|}$, and there is at most one invariant probability. These weights do give one, because $gA$ has as many outcomes as $A$.

*Two orbits or more.* Let $\Omega_1$ and $\Omega_2$ be two different orbits. Let $P_1$ give the weight $\frac1{|\Omega_1|}$ to each outcome of $\Omega_1$ and $0$ to all others, and define $P_2$ in the same way for $\Omega_2$. Each $g$ carries $A \cap \Omega_1$ one to one onto $gA \cap \Omega_1$. So $P_1(gA) = P_1(A)$, and in the same way for $P_2$. The two are different, because $P_1(\Omega_1) = 1$ and $P_2(\Omega_1) = 0$.
:::

Two questions remain. [What is left of a chance if one sees only a number that was calculated from the outcome](/read/dev.prob.chance.transport.two-pages), such as the sum of three dice? And the theorem speaks of finitely many outcomes. The proof divides $1$ by their number. [Shifts carry every whole number to every other one, so should one not be able to draw a whole number, all with the same chance?](/read/dev.prob.chance.no-equal-weights.mine-or-yours)

There is a surprise in the other direction, too. If one chooses the *symmetry* at random, all elements of a finite group being equally likely, then the places to which it carries a point are equally likely among those that can be reached. [This is a theorem about groups and their cosets.](/read/dev.grp.actions.orbit-map.fibres-are-cosets)

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Before counting cases, look for the outcomes behind them: reports so complete that a symmetry acts on them.
- Symmetries that change no chance make the weights equal within each orbit. How much each orbit gets, they leave open.
- To know the chance of one event, it is enough that it takes the same share of each orbit. So one honest die among many, thrown independently of the others, makes a whole lottery honest.
- "Equally likely" needs a reason. The best one is a change of which one knows that it makes no difference, and whether it makes none is a question about the world. Sometimes one finds the weights first, by looking, and the symmetry only afterwards.
:::

## Problems

::problem x.prob.chance.box

:::write after-the-first-ace proof | The card after the first ace
A pack of $52$ cards is shuffled, so that all $52!$ orders are equally likely. Turn the cards over one by one until the first ace appears. Now look at the next card.

(a) There always is a next card. Why?

(b) What is more likely to come next, the ace of spades or the two of hearts? Guess first. Then calculate both chances.

(c) Find a group of symmetries that explains the answer.
+++ hint
(b) Take the ace of spades out of the pack. In how many places can you put it back so that it is the card after the first ace?
+++ hint
(c) For one fixed card $c$, move $c$ to another place and leave the order of the other $51$ cards as it is.
+++
(a) There are four aces, so the first one is not the last card.

(b) Both have the chance $\frac1{52}$. Let $c$ be any card, the ace of spades or the two of hearts or another one. Take $c$ out. There are $51!$ orders of the other cards. Each of them contains at least three aces. Now put $c$ back so that it is the card directly after the first ace of the whole pack. If $c$ lies before all other aces and is an ace itself, then it is the first ace and not the card after it. So there is exactly one right place, directly behind the first ace of the other $51$ cards. This gives $51!$ orders of the $52!$, and $\frac{51!}{52!} = \frac1{52}$.

It is tempting to say that the ace of spades is less likely, since it may be the first ace itself. But if it is not the first ace, then it lies behind it, and this makes up for the loss.

(c) For one card $c$, number the places from $0$ to $51$. Let the symmetry $s$ take $c$ from the place $i$ to the place $i + 1$, and from the last place to the first one, and leave the order of the other cards as it is. The maps $1, s, s^2, \dots, s^{51}$ are a group. Each orbit has $52$ orders of the pack, one for each place of $c$. By (b) the event "$c$ comes directly after the first ace" takes exactly one of the $52$ in each orbit. *So even if one trusts nobody's shuffling, but knows that $c$ was put into the pack at a place chosen uniformly, whatever the order of the others, the chance is $\frac1{52}$.*
:::
