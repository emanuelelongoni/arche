---
id: dev.grp.permutations.best-plan.open-boxes
title: Can another plan for the boxes be better?
status: draft
commission: the reading "can-another-plan-be-better" of the inquiry "cycles" in docs/proposals/levels (docs/commissions/trust/boxes-and-nails.md)
mathematics: dev.grp.permutations.best-plan.open-boxes/mathematics.yaml
raised: 2026-12-28
mathematics-changed: yes
assumes: []
---

The names of a hundred people lie in a hundred closed boxes, one in each, placed at random. One after another the people go in. Each may open fifty boxes, one at a time, and must leave the room as they found it, without a word to the others. They win if *every one* of them finds their own name.

If each of them opens fifty boxes at random, independently of the others, they have practically no chance. But they may agree on a plan before the game, and [there is one][^loops] with which they win in more than three games out of ten. Give everybody a number, open the box with your own number, then the box whose number you have found in it, and go on like this.

[^loops]: ![loop]
  Each box leads to the box whose number lies in it. So the boxes fall into loops, the cycles of a permutation. All find their numbers exactly when no loop is longer than fifty. The chance of this is $0.3118\ldots$ See [How many cycles has a permutation on average?](/read/dev.grp.permutations.average-number-of-cycles.hundred-boxes)

The plan is clever. Is it the best there is? A plan may be much more complicated. What somebody opens next may depend on who they are and on everything they have found so far.

One could try all of them. Take four people and four boxes, and let each open two. A person can choose the first box in four ways. If it holds their own name, they are done. If it holds the name of one of the three others, there are three boxes left to choose from, and the choice may be different for each of the three names. This makes $4 \cdot 3 \cdot 3 \cdot 3 = 108$ plans for one person, and $108^4 = 136\,048\,896$ for the team. We have left out the plans that give up after one box or look into the same box twice, since these cannot win more often. With a hundred people nobody will ever go through the list.

:::write guess line
Could another plan win more often than the loops? What is the most that you would believe? Guess in one line, and say why.
:::

## One person alone

:::pause
Look at one person only. Can a clever plan give this person a better chance than one half?
+++
No. As long as their own name has not appeared, it is equally likely to lie in each of the boxes that they have not opened. They do best if after each miss they go on to a new box, until they have opened fifty. Then they miss it in the first box with the chance $\tfrac{99}{100}$. If they do, they miss it in the second with the chance $\tfrac{98}{99}$, and so on. They miss it in all fifty with the chance
$$\frac{99}{100}\cdot\frac{98}{99}\cdots\frac{50}{51} = \frac{50}{100} .$$
:::

So the team cannot win more often than in half of the games, for with every plan the first person alone fails in at least the other half. Between $0.3118$ and $0.5$ there is a lot of room, and looking at single persons will not make it smaller. With *every* plan each of them has the chance one half, as long as they go on to a new box until they find their name or have opened fifty. What a plan can change is only which people fail in the same games.

## An easier game

If a question is too hard, one can change the game. We look for a game that is easier for the team and easier for us: the team should win it at least as often, and we should be able to find its best chance. Then the old game cannot be won more often than that.

What makes the game hard is that nobody learns what the others have found. So let the boxes stay open. Whoever comes later sees all names that have been found before.

:::pause
Four people, two boxes each, and opened boxes stay open. How should they play? How often do they win?
+++
The first person opens box $1$ and box $2$, the second one even if their name was in the first. With the chance $\tfrac12$ they have found their name. Then two boxes are closed. The next person who does not see their name yet opens these two, and all four names are visible. So they win with [the chance $\tfrac12$][^helper], and they cannot do better, since with every plan the first person alone fails in at least half of the games.
:::

[^helper]: ![helper]
  Two boxes are open. Whoever is still looking for a name needs only the other two.

This is a disappointment. With closed boxes and the loops, four people win with the chance $1 - \tfrac13 - \tfrac14 = \tfrac5{12}$. The new game is easier, but it is *too* easy. It gives the bound one half, and this we had already.

Still, the attempt was useful. It shows where the extra chance comes from: a person who has found their own name opens another box *for the others*. In the old game nobody profits from that. So let us forbid it.

This is the *open game*. The boxes stay open. It is always the turn of the person with the smallest number among those who do not see their own name. They open boxes until they see it, and then they must stop. The next turn begins, and so it goes on until all boxes are open. If a turn needs more than fifty boxes, the game goes on all the same, but the team has lost. Everybody keeps to the plan of the old game. If the plan names a box that is open already, they only look into it, and this does not count. If the plan has come to its end, they go on in some way that has been agreed on before, and open, say, the closed box with the smallest number.

Has the team lost anything by our prohibition, compared with the old game? Take a plan and an arrangement with which they win the old game. What the plan tells a person depends only on the names that this person has found in the boxes of the plan, and there the same names lie in both games. Whoever sees their own name before they begin has nothing to do. Everybody else goes the same way as before, up to the box with their own name. This box is one of the first fifty on the way, and those that are open already cost nothing. So nobody has to open more than fifty.

*Whenever a plan wins the old game, it wins the open game too.*

::drills open

## What the game writes down

Let somebody write down the names, or rather the numbers, in the order in which they become visible. Here are four people whose boxes contain the numbers $3, 1, 2, 4$, in this order. Suppose that everybody opens the boxes from left to right. Person $1$ finds $3$ and then $1$. It is the turn of person $2$, who opens the third box and finds $2$. Person $3$ sees their number already. Person $4$ opens the last box. So [the row][^row] is $3\ 1\ 2\ 4$.

[^row]: ![row]
  The row, cut into turns. Each turn ends with the number of the person who was looking.

If they follow the loops, the same boxes give another row. Person $1$ finds $3$ in box $1$, then $2$ in box $3$, then $1$ in box $2$. The row is $3\ 2\ 1\ 4$, and the first turn was too long for two boxes. So for *this* arrangement it would have been better to open from left to right. We cannot expect that one plan is better than another for each arrangement. We have to count.

:::pause
Somebody shows you the plan and the row, but not the boxes. Can you tell what lies in each box?
+++
Yes. The plan says which box is opened first, and the first number of the row lies in it. Now you know what the first person has seen. So the plan tells you which box was opened next, and the second number lies there. When somebody sees their own number, you know that too, and you know whose turn comes next. In this way you walk through the whole game and fill one box after the other.
:::

So two different arrangements never give the same row. There are $n!$ arrangements of $n$ numbers in the boxes, and just as many rows. Hence, *whatever the plan is, each row appears for exactly one arrangement.*

::live grp-permutations/own-plan-boxes

## Which rows are good

With four people and two boxes each, the row $2\ 1\ 4\ 3$ is good. The first turn is $2\ 1$, for it ends when person $1$ sees their number. The smallest number that is missing now is $3$, so the second turn is $4\ 3$. Nobody has opened more than two boxes. In the row $2\ 4\ 1\ 3$ the first turn is $2\ 4\ 1$, and the game is lost.

To say this we have not asked for the plan! A row can be cut into its turns by somebody who knows nothing but the row: cut after $1$, then after the smallest number that has not appeared, and so on. So it can be read from the row alone whether the team has won.

Now put the two things together. Each plan produces each row exactly once. And whether a row is good has nothing to do with the plan. So with every plan the open game is won for the same number of arrangements, namely as many as there are good rows.

We were looking for a game in which we could find the best plan. We have found one in which *all plans are equally good*.

::drills turns

## The loops lose nothing

How many good rows are there? Any plan will tell us, so let us take the one that we know best. How do people go on in the open game when this plan has come to its end? We agree that they keep following their loop. So person $1$ follows the loop from box $1$ until their number appears, even if this takes more than $m$ boxes and the game is lost. Their number appears where the loop closes. So the boxes of this loop are open, and no others. Now the next person begins at the box with their own number. It is closed, for the open boxes form a whole loop, and this person's number is not among those that can be seen. So they too go once around their own loop. Each turn opens exactly one loop.

So with the loops the open game is won exactly when no loop has more than $m$ boxes, if each person may open $m$. But then the old game is won, too. So for the loops, leaving the boxes open adds no arrangement for which the team wins.

:::figure square
Four numbers of arrangements. Above, the boxes are closed again; below, they stay open. On the left stands any plan, on the right the loops, with everybody going around their loop until it closes.
:::

We go from an arbitrary plan down into the open game, across to the loops, and up again. On the way the number of arrangements that are won can only grow.

:::atom grp.permutations.best-plan | No plan is better than the loops
There are $n$ people and $n$ boxes, all $n!$ arrangements are equally likely, and each person may open $m$ boxes, where $1 \le m \le n$. What somebody opens next may depend on the person and on the names that this person has found. Then no plan wins for more arrangements than the plan of the loops. It wins for those whose permutation has no cycle longer than $m$.
:::

:::note
*Who found it.* Eugene Curtin and Max Warshauer, “The locker puzzle”, *The Mathematical Intelligencer* 28 (2006).
:::

:::recall guess
This was your guess. If you thought of a bound, was it one that comes from single persons, or one that comes from all of them together?
:::

:::pause no
The team tosses a coin before the game and chooses one of two plans by it. Or somebody tosses coins in the room to choose the next box. Can this help?
+++
Let all coins be tossed before the game, one for every decision that might come up, also for those that will never be needed. The boxes do not depend on them. Once the results are written down, a plan without coins is left over. So for each list of results the chance is at most that of the loops. The chance of the whole is an average of such numbers, and so it is not greater either.
:::

::drills helpers

## How good the best plan is

Now the known number gets a new meaning. If each may open at least half of the boxes, at most one loop can be too long. For $m < k \le n$ there is a loop of length $k$ with the chance $\tfrac1k$. So the loops win with the chance $1 - \left(\tfrac1{m+1} + \dots + \tfrac1n\right)$, and this is now a bound for all plans.

:::atom grp.permutations.no-long-cycle | The best chance with half of the boxes
For $2m$ people who may open $m$ boxes each, the best chance is
$$p_m = 1 - \left(\frac1{m+1} + \frac1{m+2} + \dots + \frac1{2m}\right).$$
It becomes smaller when $m$ grows, it stays above $1 - \log 2 = 0.3068\ldots$, and it comes as near to this number as you like.
:::

Two people win with the chance $\tfrac12$, four with $\tfrac5{12}$, six with $\tfrac{23}{60}$, a hundred with $0.3118\ldots$ [The table never falls][^share] below $0.3068$. For a million people the best chance lies between $0.30685$ and $0.30686$. Nobody can do better, and by following the numbers from box to box everybody does as well as that.

[^share]: ![share]
  The best chance for $2, 4, 6, \dots, 24$ people. The line is $1 - \log 2$.

::drills chance

:::note
*Nothing in front of you.* If you get stuck, ask what a clerk would write down who sees only the names, one after another.
:::

:::write whole-proof proof | The best plan, from memory
There are $n$ people and $n$ boxes, and each may open $m$ boxes. Show that no plan wins for more arrangements than the plan of the loops.
+++ hint
Change the game: the boxes stay open, and whoever sees their own number must stop.
+++ hint
Write the numbers in a row, in the order in which they become visible. What does the row tell somebody who knows the plan? What does it tell somebody who does not?
+++
In the open game the boxes stay open. It is the turn of the person with the smallest number that is not visible. This person opens boxes in the order of the plan, and in some fixed way after its end, until their own number is visible. A turn is good if it opens at most $m$ boxes.

*From the old game to the open one.* Suppose that a plan wins the old game for some arrangement. In the open game the same numbers lie in the same boxes. So everybody who has a turn goes the same way as in the old game, up to the box with their own number. Boxes that are open already do not count. So each turn opens at most $m$ boxes, and all turns are good.

*All plans are equal in the open game.* Write the numbers in a row in the order in which they become visible. Who knows the plan can find out the arrangement from the row, box by box. So different arrangements give different rows, and since there are $n!$ of both, each row appears exactly once. The turns can be read from the row alone: each ends with the smallest number that had not appeared when it began. So the number $N$ of arrangements for which all turns are good is the number of rows with good turns, and it is the same for every plan.

*The loops.* With the plan of the loops let everybody go on along their loop until their number appears, also after $m$ boxes. Then each turn opens the boxes of one cycle. For the open boxes form whole cycles when a turn begins, so the cycle of the next person is still closed, and the person goes around it once. So all turns are good exactly when no cycle is longer than $m$, and then the loops win the old game. So they win it for $N$ arrangements, and every other plan wins it for at most $N$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To show that nothing can be better, look for an easier game whose best chance you can find. If it is too easy, find out where the extra chance comes from, and forbid exactly that.
- Sometimes the right change makes all possibilities equal. Then there is nothing to compare any more, and you may compute with the one you know best.
- Write down what happens as a row of signs. If the row and the rules give back the beginning, the rows count the beginnings.
- What holds for each person alone says little about all of them together. With the best plan the people on one loop find their names together or miss them together.
:::

## Problems

::problem x.grp.permutations.other-plans

:::write number-of-turns proof | How long does the open game last?
$n$ people play the open game with some plan, all arrangements being equally likely. How many turns does it have on average?
+++ hint
Does the number of turns depend on the arrangement, or on the row?
+++ hint
You may choose the plan.
+++
The turns can be read from the row alone, and with every plan each row appears for exactly one arrangement. So the average number of turns is the same for all plans. With the plan of the loops, if everybody goes on along their loop until their number appears, each turn opens one cycle, and the number of turns is the number of cycles. [On average a permutation has][^average] $1 + \tfrac12 + \dots + \tfrac1n$ cycles. So this is the answer for every plan. For a hundred people it is a little more than five.
:::

[^average]: Two reasons for this are in [How many cycles has a permutation on average?](/read/dev.grp.permutations.average-number-of-cycles.hundred-boxes)

:::write half-of-them proof | If half of them are enough
A hundred people play the old game, and each may open fifty boxes. This time they win if *at least fifty* of them find their own names. Is there a plan with which they always win?
+++ hint
When the loops lose, at least fifty-one people fail at once, and when they win, nobody fails. Now you want the number of those who succeed to be the same in every game.
+++
Yes. All open the same fifty boxes, say those with the numbers from $1$ to $50$. In them lie the names of exactly fifty people, and exactly these fifty find their names. This is so for every arrangement.

No plan can guarantee fifty-one. Each person finds their own name with a chance of at most $\tfrac12$, so on average at most fifty people find theirs. If it were at least fifty-one in every game, the average would be at least fifty-one.
:::
