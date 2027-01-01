title: Ten cards and a raisin
question: You do the same thing again and again. How does it end?
design: first-orbits
needs: fractions, powers of 2, the number line, limits of sequences, proof by contradiction
colour: #6b4423
form: chapters

# Heaps of cards
@ Why does it always end in the same way?

Take ten cards and make some heaps of them, as you like: one heap, or ten, or anything between. The order of the heaps does not matter, only how many cards are in each. Let us call this list of numbers, for instance $7, 3$, a *position*. Later we shall take other numbers of cards, but always at least one card.

Now do this: *take one card from every heap, and make a new heap of the cards that you took.* A heap of one card disappears in this way. Then do the same again, and again.

:::piece heaps
:::

*Press a heap and then another one, or the empty place if there is one, to move a card, until you like the beginning. Then play.*

:::try observe
Begin with ten cards in several ways. How does it end? Then take eight cards. What is different?
+++ Ours
With ten cards one always arrives at heaps of $4$, $3$, $2$ and $1$, sometimes only after a dozen moves. There the move changes nothing: the four cards that one takes make a new heap of $4$, and the others become $3$, $2$ and $1$.

With eight cards nothing ever comes to rest. After a few moves one goes round. Most beginnings lead into a ring of four positions, $4,3,1$ and $3,3,2$ and $3,2,2,1$ and $4,2,1,1$. From $4,2,2$ one gets to $3,3,1,1$ and back again, a ring of two.
:::

That is odd. Nobody has told the cards where to go. The rule says only what happens next, and yet all beginnings with ten cards that one tries agree about the end.

:::try rest
Which positions stay as they are under this move? Find all of them, for every number of cards.
+++ A hint
Suppose that there are $k$ heaps. Which heap is there after the move for certain? How many heaps of one card can there be?
+++ Another hint
How many heaps of $3$ are there after the move, if you know how many heaps of $4$ there were before it?
+++ Ours
Let there be $k$ heaps, and let $m$ be the size of the largest. After the move there is the new heap of $k$ cards, and all the others have at most $m - 1$. As nothing has changed, the largest heap has $m$ cards. So $k = m$, and there is exactly one heap of $m$ cards.

Let $j$ be smaller than $m$. The heaps of $j$ cards after the move are the ones that had $j + 1$ cards. So there are as many heaps of $j$ as there are heaps of $j + 1$. Going down from $m$, we find exactly one heap of each size $m, m - 1, \dots, 2, 1$.

These heaps do stay. So the number of cards must be $1 + 2 + \dots + m$, that is $1, 3, 6, 10, 15, \dots$ With eight cards there is no rest at all.
:::

So the only position with ten cards that stays is $4, 3, 2, 1$. Such a position is called a *fixed point* of the move, and the numbers $1, 3, 6, 10, 15, \dots$ are the *triangular numbers*.

The move never looks back. What comes next depends only on the heaps that lie on the table now. This has a consequence for every number of cards.

:::try ring
There are $42$ positions with ten cards, and $22$ with eight. Show that for any number of cards one goes round in a ring of positions from some move on. (A ring may consist of one position, as with $4, 3, 2, 1$.)
+++ Ours
The number of positions is finite. So if one goes on for ever, some position comes a second time. What follows it the second time is what followed it the first time, because the rule looks only at the position. So everything from the first time to the second is repeated for ever.
:::

This argument knows nothing about cards. *Wherever there are only finitely many situations, and each one determines the next, one walks for a while and then goes round for ever.* The way to the ring is called the *tail*, and the ring is also called a *cycle*. Together, tail and ring are at most as long as the number of situations.

Here are all positions with eight cards at once. Each dot is a position, and a line leads from it to the next one. Outside the rings it goes downwards.

:::piece map
:::

*Press a dot to see its heaps and its way. In a ring the way goes to the right from dot to dot, and from the last dot along the curved line back to the first.*

:::try before
Some dots at the tips have no line that arrives. Nobody can get there by a move. How can one see from the heaps alone that they are of this kind?
+++ A hint
Which of the heaps would have been the new one? How many heaps were there before the move?
+++ Ours
Suppose that a heap of $k$ cards is the new one. Then there were $k$ heaps before. Give one card back to each of the other heaps. If there are $m$ heaps now, these are $m - 1$ heaps, and the remaining $k - (m - 1)$ heaps must have been single cards. This works if and only if $k$ is at least $m - 1$.

So a position can be reached if and only if its largest heap has at least as many cards as there are *other* heaps. Ten single cards cannot be reached, and $3, 3, 2, 1, 1$ cannot either: five heaps, and no heap of four.

If heaps of several sizes are large enough, there are several positions before. That is how the branches of the picture grow together.
:::

:::answer 0
A first answer, however rough. **You do the same thing again and again. How does it end?**
:::

So we know that every game ends in a ring, and that $4, 3, 2, 1$ is a ring of one. That *all* beginnings with ten cards lead to it can be seen in the picture, if one chooses ten: there are $42$ dots, and one can go through them. This proves it for ten cards, but it does not tell us why it is so. And for $55$ cards there would be more than four hundred thousand dots.

# The slanted board
@ Is there something that can only become less?

Draw each card as a square box. A heap is a column of boxes, and the columns stand side by side, the largest first. Then turn the paper by an eighth of a turn, so that the corner points downwards. The boxes now lie in a trough with two slanted sides, and in the trough there are *levels*: one place at the bottom, two places above it, then three, then four.

Let us do the move here. We take the lowest card of each heap: these are the boxes along one side of the trough. They make a new column, along the other side, and all the other cards have to make room for it. In the new column the card from the first heap lies at the bottom, on it the card from the second heap, and so on. The other columns keep their order. After this the heaps have to be put in order again, the largest first. Watch what this does to the boxes.

:::piece board
:::

*First make the move, then put the heaps in order. The two shades mark the levels, which are counted from the bottom. Press a card to follow it, and see on which levels it lies.*

:::try level
Let a card be the $j$-th from below in the $i$-th heap. Where does it go when the move is made, before one sorts the heaps by size? On which level was it, and on which is it now?
+++ A hint
Write the place as $(i, j)$. The level is $i + j - 1$. There are two cases, $j = 1$ and $j > 1$.
+++ Ours
If $j > 1$, the card is one place lower in its heap now, and the new heap stands before all the others. So $(i, j)$ goes to $(i + 1, j - 1)$. The sum is the same, and so is the level.

If $j = 1$, the card is taken. In the new heap the card from the $i$-th heap lies in the $i$-th place. So $(i, 1)$ goes to $(1, i)$, on the same level again.

On the level $d$ there are the places $(1, d), (2, d - 1), \dots, (d, 1)$, and each card goes to the next of them, the last one to the first. *Each level turns like a wheel*, by one place at every move, the level $d$ with $d$ places.
:::

So a card never leaves its level when the move is made. It goes on by one place, and from the last place back to the first. The level $d$ is a wheel with $d$ places, and the move is nothing but the turning of these wheels! The second wheel is back after two moves, the third after three. If this were all, every beginning would come back at some time, and only what rests from the start would ever rest.

But the new heap can be smaller than the one beside it. Then the heaps have to be sorted, and in the trough boxes seem to fall. What falls? Let a *row* be all cards that are the $j$-th from below in their heaps, for one number $j$. In the trough the rows run slantwise, like the heaps. To put the heaps in order, the picture slides the cards of each row together and keeps their order in the row. This gives the same heaps as sorting, as you will see, and so one can follow a single card.

:::try fall
Add up the levels of all the cards. Show that this sum stays the same if the heaps are sorted already after the wheels have turned, and that it becomes smaller if they have to be sorted.
+++ A hint
Look at one row. How many cards does it have? What happens to it when the heaps are put in order?
+++ Ours
The turning does not change any level. In the row $j$ there is a card for each heap that has at least $j$ cards. If the heaps stand in order, these are the first ones, so the row has no hole. If not, some row has a hole, with a card behind it. Sorting the heaps gives the same position as pushing each row together towards the side of the trough: afterwards the column $i$ consists of the rows that have at least $i$ cards, and these columns become smaller from left to right.

We follow the cards as they are pushed. A card that is pushed keeps its $j$, and its $i$ becomes smaller. So its level becomes lower, and no card gets higher. The sum of the levels depends only on the position, so it has become smaller also if one sorts whole heaps.
:::

The sum of the levels is a whole number, and it is never negative. It cannot become smaller for ever. So *from some move on no box falls any more*, and the wheels turn in peace.

What can be left when nothing falls? A card may well lie on a higher level than an empty place, a *hole*, for a while, if the hole is not in its row. But the wheels turn at different speeds.

:::try meet
Suppose that nothing falls any more. Show that if there is a card on the level $d + 1$, then the level $d$ is full.
+++ A hint
A hole on the level $d$ turns with its wheel, and is back in its place after $d$ moves. Where is the card on the level $d + 1$ then?
+++ Another hint
Look at the moments at which the hole is in the first column. In which column should the card be, so that the heaps are not in order?
+++ Ours
Suppose that there is a hole on the level $d$. Look only at the moments when the hole is in the first column, at the place $(1, d)$. This happens every $d$ moves. In $d$ moves the wheel of the level $d + 1$ makes a whole turn less one place. So from one such moment to the next the card on this level goes back by one column: from the column $5$ to the column $4$, and so on, and from the first to the last. At some such moment it is in the second column, at the place $(2, d)$.

Then the second heap has a $d$-th card and the first one has none. The heaps are not in order, and something falls. But we supposed that nothing falls any more.
:::

So below the highest level on which there is a card all levels are full.

:::try end
Now describe the end of the game for any number of cards. Why do ten cards always end at $4, 3, 2, 1$? Which rings are there for eight cards? And for which numbers of cards is there only one ring?
+++ A hint
Eight is $1 + 2 + 3$, and two more. Where can the two be?
+++ Ours
Write the number of cards as $1 + 2 + \dots + k$ and $r$ more, where $r$ is one of the numbers $0, 1, \dots, k$. In the end the first $k$ levels are full, and $r$ cards lie on the level $k + 1$. A full wheel looks the same when it turns.

If $r = 0$, nothing changes: this is $k, k - 1, \dots, 1$. For ten cards $k = 4$ and $r = 0$, whatever the beginning was.

If $r > 0$, the $r$ cards turn on a wheel with $k + 1$ places. Each choice of $r$ places is possible, for on top of full levels the heaps are always in order. Eight cards leave two on a wheel with four places. There are six ways to choose two places out of four. The two can be neighbours, in four ways, and these form the ring of four. Or they lie opposite each other, in two ways, and these form the ring of two.

For $r = 0$, $r = 1$ and $r = k$ there is one ring: a single card, or a single gap, comes to all places. Now let $2 \le r \le k - 1$. If the $r$ cards lie side by side on the wheel, they still do so after each move. But there are at least two cards and at least two gaps, so one can also lay the cards in two groups with a gap between them on both sides. From there one never comes to the first kind. So there are several rings. Hence there is only one ring exactly when the number of cards is one of $1, 3, 6, 10, 15, \dots$, or one more, or one less.
:::

:::law How the heaps end
From some move on the cards fill the lowest levels completely, except perhaps the highest one that has cards at all. There the cards go round like beads on a necklace, by one place at each move.
:::

How long does it take? For $1 + 2 + \dots + k$ cards [never more than](https://arxiv.org/abs/2607.17194) $k(k - 1)$ moves. Donald Knuth guessed this, and Kiyoshi Igusa proved it in 1985. For ten cards these are twelve moves, and $3, 3, 2, 1, 1$ needs all of them.

The game has a story. Around 1980, it is told, a stranger on a train to Leningrad showed the problem to the mathematician Konstantin Oskolkov, who took it to his colleagues in Moscow. In 1981 solutions were printed in Moscow, in Bulgaria and in Sweden, and in 1983 Martin Gardner made it known all over the world under the name of *Bulgarian solitaire*.

Three thoughts have done the work. *There are finitely many positions*: so there is a ring. *Something falls and cannot fall for ever*: so from some move on nothing falls. *What remains must put up with this for ever*: neighbouring wheels turn at different speeds, and so a hole and a card one level above it come to stand side by side at some time. Then something would fall. This tells us what the rings look like, and for ten cards it tells us the ring itself. For eight cards there are two rings, and the argument does not say which of them a given beginning reaches. For that one follows the way in the picture, forwards from the beginning or backwards from the ring.

:::read R:dev.top.orbits.watched-quantity.kept-and-falling | How can one know the end without following the way?
More quantities that stay or fall, among them one that falls for ever and by less and less. Then the argument needs more care.
:::

# A raisin in the dough
@ What if there are infinitely many places?

A baker has rolled out a strip of dough, one unit long. There is one raisin in it. Now the baker does the same thing again and again: *roll the dough to double its length, and fold the right half back over the left.* Then the strip is as long as before.

We are interested in the raisin, and only in how far it is from the left end. If its place is $x$, then after rolling it is at $2x$. If this is more than $1$, the fold brings it to $2 - 2x$. So the next place is
$$T(x) = \begin{cases} 2x & \text{for } x \le \frac12, \\ 2 - 2x & \text{for } x \ge \frac12. \end{cases}$$
This step is called the *tent map*, after the shape of its graph.

And the raisin keeps a *diary*. Before each fold it writes down one letter: $L$ if it lies in the left half, and $R$ if it lies in the right one. In the exact middle it may choose. (Elsewhere such a diary is called an *itinerary*.)

:::piece dough
:::

*Choose a place for the raisin, and fold.*

:::try walk
Put the raisin at $\frac25$, at $\frac13$, at $\frac17$ and at $\frac38$. What does each of them do? Which places stay where they are?
+++ Ours
- $\frac25$ goes to $\frac45$ and back. Its diary is $LRLRLR\dots$
- $\frac13$ goes to $\frac23$ and stays there: $LRRRR\dots$
- $\frac17$ goes to $\frac27$, $\frac47$, $\frac67$, and then to $\frac27$ again.
- $\frac38$ goes to $\frac34$, $\frac12$, $1$ and $0$, and stays there.

A place stays if $x = 2x$, that is $x = 0$, or if $x = 2 - 2x$, that is $x = \frac23$.
:::

:::try fractions
Show that a raisin that begins at a fraction $\frac pq$, with whole numbers $p$ and $q$, ends in a ring. For which fractions is it on the ring from the beginning, without any tail?
+++ A hint
All places on the way of $\frac pq$ have the same denominator, if one does not cancel.
+++ Another hint
What can you say about the numerators after the first fold? Suppose that $q$ is odd. From how many places with an *even* numerator can one come to a given one?
+++ Ours
From $\frac pq$ one gets to $\frac{2p}q$ or $\frac{2q - 2p}q$. So the raisin is always at one of the places $\frac0q, \frac1q, \dots, \frac qq$. These are finitely many, and as with the cards there is a ring.

Let $\frac pq$ be in lowest terms, and let us go on writing all later places with this denominator $q$, without cancelling. Then after each fold the numerator is even. If $q$ is odd and $p$ is odd, the raisin can never come back to $\frac pq$: there is a tail.

If $q$ is odd and $p$ is even, look only at the places with an even numerator. A place $\frac mq$ with an even $m$ is reached from $\frac{m/2}q$ and from $\frac{q - m/2}q$ and from nowhere else. The two numerators have the odd sum $q$, so exactly one of them is even. So among the places with even numerators each has exactly one before it. If there were a tail, the first place of the ring would be reached from two sides, from the tail and from the ring. So there is no tail.

If $q$ is even, $p$ is odd. After one fold the fraction can be cancelled by $2$, and the denominator in lowest terms has become smaller. It never grows again, so the raisin does not come back.

So exactly the fractions with an even numerator and an odd denominator, in lowest terms, come back to where they began. (This includes $0 = \frac01$.)
:::

And a place that is not a fraction? Let us see what the diary knows.

:::try narrow
Suppose that you read only the first $n$ letters of a diary. How precisely do you know where the raisin was at the beginning? And where it is after $n$ folds?
+++ A hint
Begin with one letter, then two. The fold carries the left half onto the whole strip, and the right half as well.
+++ Ours
One letter leaves a half of the strip. The fold stretches it to the whole strip, by a factor of $2$. So the second letter, which says in which half the raisin lies *then*, leaves one half of this half, and so on. *After $n$ letters one knows the raisin's first place up to a piece of the length $\frac1{2^n}$, and every row of $n$ letters occurs.* In $n$ folds this piece is stretched to the whole strip, evenly, perhaps with its ends exchanged.

So about the place after $n$ folds these $n$ letters say nothing at all.
:::

So the first $n$ letters narrow down the beginning, and say nothing about the place after $n$ folds. Now let the diary go on for ever.

:::law One diary, one raisin
For each endless row of the letters $L$ and $R$ there is exactly one place at which a raisin can keep this diary.
:::

:::try name
Prove the law. Then find the raisin whose diary is $LRR$, repeated for ever.
+++ A hint
The pieces for $1, 2, 3, \dots$ letters lie one inside the other, and each contains its two ends.
+++ Another hint
For the second part go backwards. If the raisin is at $y$ after a fold and the letter was $L$, it was at $\frac y2$. If the letter was $R$, it was at $1 - \frac y2$.
+++ Ours
The pieces lie one inside the other, contain their ends, and have the lengths $\frac12, \frac14, \frac18, \dots$ So their left ends grow and are bounded, and tend to a place $x$ which lies in all the pieces. A second place cannot do so, since the lengths tend to $0$. And a raisin that lies in all these pieces can keep the diary.

Let $x$ be the place that belongs to $LRRLRR\dots$ After three folds the diary is the same as at the beginning. So the raisin is at $x$ again. Go backwards: before the third fold it was at $1 - \frac x2$, before the second at $1 - \frac12\left(1 - \frac x2\right) = \frac12 + \frac x4$, and before the first at $\frac14 + \frac x8$. This is $x$, so $x = \frac27$. Its way is $\frac27, \frac47, \frac67, \frac27$.
:::

:::piece diary
:::

*Write a few letters. The piece in which the raisin can have begun becomes shorter with each of them. The dot is the one place whose diary repeats your letters for ever.*

A raisin with two diaries is easy to find: $\frac12$ may write $LRLLL\dots$ or $RRLLL\dots$ Only raisins that come to the exact middle at some time have a choice, and they have it only once.

:::try back
From how many places does a raisin come back to where it began after $n$ folds, where $n$ is at least $1$, perhaps not for the first time? How many rings are there that consist of exactly three places?
+++ A hint
Take one of the $2^n$ pieces. In $n$ folds it is stretched evenly over the whole strip.
+++ Ours
On each of the $2^n$ pieces the place after $n$ folds goes evenly from $0$ to $1$, or from $1$ to $0$, when the first place goes through the piece from left to right. Such a slope, which is steeper than $1$, meets "the place is the same as at the beginning" exactly once. Could two neighbouring pieces have this raisin in common? It would lie at a common end, and from there one comes to $0$ or to $1$ in $n$ folds. As it is back, it is $0$ or $1$. But $1$ goes to $0$ and stays there, and $0$ belongs to one piece only. So there are exactly $2^n$ raisins.

For $n = 3$ there are $8$. The two that never move, $0$ and $\frac23$, are among them. The other six are in rings of three. So there are two such rings: $\frac27, \frac47, \frac67$ and $\frac29, \frac49, \frac89$.
:::

So after ten folds $1024$ places are back, one in each of the $1024$ pieces that belong to the rows of ten letters. In the same way there are $2^n$ places for every number $n \ge 1$ of folds. There are rings of every length. For let a diary repeat the row of $n - 1$ letters $L$ and one $R$ for ever. After $n$ folds the diary is the same again, so its raisin is back. A raisin in a ring never comes to the middle, since from there it would go to $1$, to $0$, and stay. So it has only this one diary, and after fewer than $n$ folds the diary is a different one. Its ring has exactly $n$ places.

Near to every place there are raisins that lie on rings as long as you like, though not always on the rings just found. For choose a prime number $p$ so large that the neighbourhood of the place contains three whole pieces that belong to rows of $p$ letters. In each of them there is a raisin that is back after $p$ folds, and these three are different. At most two of them rest. The third lies on a ring whose number of places divides $p$ and is not $1$, so it is $p$.

With cards the ring was a necessity. Here it is one possibility among others. For a diary need not repeat itself: write $L$, then $R$ and $L$, then $RR$ and $L$, then $RRR$ and $L$, and so on. By the law there is a raisin that does this. It never comes back to a place where it has been, for from then on its diary would repeat itself.

:::answer 1
**You do the same thing again and again. How does it end?** You know now what must happen with finitely many situations, and what may happen with infinitely many. Compare with your first answer.
:::

# One raisin for everywhere
@ Where does a raisin go that never comes back?

What can happen if nothing is ever repeated? Two things come to mind first, and we have seen neither of them in the dough.

:::try three
Look at three steps on the number line: $x$ goes to $\frac x2$, or to $x + 1$, or to $1 - x$. How does it end each time? Can a raisin in the dough behave like the first one, coming nearer and nearer to a place without ever reaching it? Can it behave like the second?
+++ Ours
Under the first step all numbers come nearer and nearer to $0$, and none but $0$ itself is ever there. Under the second every number runs away beyond all bounds. Under the third all go to and fro between two places, and $\frac12$ rests.

A raisin cannot run away, for the strip is bounded. Can it come nearer and nearer to a place $a$ without reaching it? No. The fold stretches no distance by more than $2$, so one fold later the raisin comes nearer and nearer to $T(a)$. But these are the same places, only without the first. So $T(a) = a$, and $a$ is $0$ or $\frac23$. Neither is the middle. So from some fold on the raisin and $a$ lie in the same half, and then each fold doubles their distance. As the distance stays small for ever, it is $0$: the raisin has reached $a$.
:::

A raisin that does not repeat its way still goes somewhere. We can ask which places it comes near to. With diaries this is easy to play with: two raisins whose diaries agree in the first $m$ letters are at most $\frac1{2^m}$ apart.

:::try everywhere
Find a diary for a raisin that comes as near as you like to *every* place of the strip.
+++ A hint
There are finitely many rows of one letter, of two letters, of three letters.
+++ Ours
Write all finite rows one after another: $L$, $R$, $LL$, $LR$, $RL$, $RR$, $LLL$, and so on. Now let any place be given, and a number $m$. The first $m$ letters of its diary are a row that occurs somewhere in our diary. At the moment when it begins, our raisin and the given place agree in $m$ letters, so they are at most $\frac1{2^m}$ apart.

It even comes back near each place infinitely often. For each row is also the beginning of longer and longer rows on the list.
:::

One raisin for everywhere: it may begin, if you like, within a millimetre of one that comes to rest, and of one that ends in a ring of three. Such raisins are not rare. [Near every place there is one](A:top.orbits.one-orbit-everywhere): write the first letters of the given place, and then all finite rows as before.

:::read R:dev.top.orbits.one-orbit-everywhere.every-word-in-one-number | Can one orbit come near every place?
The same question for doubling a number and forgetting what is before the point, with the reason why such orbits are the rule and not the exception.
:::

Between the rings and the raisin for everywhere there should be room for much else. Let us give a name to what we are asking for. A *late place* of a raisin is a place that it comes as near as you like to, again and again, however late you begin to look. For a raisin in a ring, the late places are the places of the ring. For a raisin that tends to a limit, it would be the limit alone.

:::try some
Show that each raisin has at least one late place. Show also: if $a$ is a late place, then so is $T(a)$. (Both are true [in much greater generality](A:top.orbits.limit-set-basics).)
+++ A hint
Divide the strip into two halves. In one of them the raisin is infinitely often.
+++ Ours
The raisin is infinitely often in the left half or in the right one (both with their ends). Take such a half, and divide it again. Go on like this. The pieces shrink to one place, and in every piece around this place the raisin is infinitely often. So it is a late place.

If the raisin is within $e$ of $a$, then after the next fold it is within $2e$ of $T(a)$, because the fold stretches no distance by more than $2$. So if it comes near to $a$ again and again, then it also comes near to $T(a)$ again and again.
:::

Now let us order something. The places $0$ and $\frac23$ are at rest. Can a raisin wander to and fro between the two, for ever, so that these are its *only* late places? It should stay near $0$ for a long time, then for as long near $\frac23$, then near $0$ for a longer time, and so on. The diary for this is easily written:
$$L\ R\ LL\ RR\ LLL\ RRR\ LLLL\ RRRR\ \dots$$

:::try between
What are the late places of the raisin with this diary?
+++ A hint
Look at a late moment. What are the next letters?
+++ Another hint
Which place has the diary $LLRRRR\dots$? Which has $RRLLLL\dots$?
+++ Ours
At a late moment a few letters of the present block are left, say $j$ of them, and then comes a long block of the other letter. So the raisin is very near to the place with the diary
$$\underbrace{L \dots L}_{j}RRR\dots \ \text{ or }\ \underbrace{R \dots R}_{j}LLL\dots$$
and for each $j$ this happens again and again, nearer and nearer. If $j$ is itself large, it is near $0$ or near $\frac23$.

There are no others. For let the raisin come nearer and nearer to a late place at certain moments. Among these moments there are infinitely many with the same letter for the present block, and among them again infinitely many that have the same $j$, or for which $j$ grows beyond all bounds. In the first case the late place is the one that we have just written down, and in the second it is $0$ or $\frac23$.

The first kind of diary belongs to $\frac23$ halved $j$ times: $\frac23, \frac13, \frac16, \frac1{12}, \dots$ The second kind belongs to $0$, $1$, $\frac12$, $\frac34$, $\frac58, \dots$, which tend to $\frac23$. So there are infinitely many late places. $0$ and $\frac23$ are only two of them.
:::

The raisin has to walk from the one to the other again and again, and this leaves traces. At the beginning of a long block of $L$ it is very near to $0$. It moves away by doubling its distance, and at the last three letters of the block it is near $\frac1{12}, \frac16, \frac13$. The longer the block is, the nearer it comes to these places. Another diary may leave other traces. But could there be one with which $0$ and $\frac23$ are late places and no others are? No, and the reason uses very little about dough.

:::try few
Suppose that a raisin has only finitely many late places. Show that they form a single ring: one can walk through all of them with $T$ and come back to the first.
+++ A hint
From some fold on the raisin is always very near to one of the late places. Why? And if it is near to $a$ now, to which one is it near after the next fold?
+++ Another hint
Two different late places have a distance of more than some $c > 0$. So if two late places are closer to each other than $c$, they are the same one. How near must the raisin be to them, so that you can use this?
+++ Ours
Let $A$ be the set of the late places, and let $c > 0$ be smaller than the distance of any two of them. From some fold on the raisin is always within $\frac c4$ of some member of $A$. For if it were farther away from all of them infinitely often, then we could halve pieces for these moments alone, as before, and find another late place, away from $A$.

Now let the raisin be within $\frac c4$ of $a$. After the next fold it is within $\frac c2$ of $T(a)$, which also belongs to $A$, and within $\frac c4$ of some $b$ in $A$. So $b$ and $T(a)$ are at most $\frac{3c}4$ apart. As different members are farther apart than this, $b = T(a)$.

So from some fold on the raisin has a companion in $A$, and the companion moves by the rule $T$: from $a$ to $T(a)$, to $T(T(a))$, and so on. It moves in a finite set, so it goes round in a ring at last. But every member of $A$ is the companion again and again, since the raisin comes near to it again and again. So all of $A$ lies on the ring.
:::

Hence two resting places can never be all the late places of a raisin. We have used that in the strip one can halve again and again until one place is left, and that near places stay near in one step. [The same is true for every continuous step in a compact metric space](A:top.orbits.finite-limit-set). In dough there is a surprise in addition.

:::try land
Show that a raisin with only finitely many late places does not only come near to the ring. From some fold on it lies *on* the ring. What does this say about its first place?
+++ A hint
How does the distance between the raisin and its companion change with a fold, if both lie in the same half?
+++ Ours
The middle $\frac12$ belongs to no ring, for it goes to $1$, to $0$, and stays there. So each place of the ring has some distance from the middle. From some fold on the raisin is so near to its companion that both always lie in the same half. Then each fold doubles their distance. But the distance stays small for ever. So it is $0$.

The places on a ring are fractions. For the diary repeats, and we have seen how such a place is found: by an equation $x = \frac{s}{2^n} \pm \frac{x}{2^n}$ with whole numbers $s$ and $n$. The place before a place $y$ was $\frac y2$ or $1 - \frac y2$. If $y$ is a fraction, both are fractions. So, if one goes back to the beginning, the first place was a fraction.
:::

:::law Fractions and all others
A raisin that begins at a fraction reaches a ring and stays on it. A raisin that begins anywhere else has infinitely many late places.
:::

There is nothing between. In dough nobody comes to rest little by little, as the numbers do that are halved. A raisin lands exactly on a resting place or a ring after finitely many folds, or it never settles. For each fold doubles the distance of two raisins that lie in the same half.

# A forecast
@ How far ahead can one see?

The rule of the dough is as clear as a rule can be. Nothing is left to chance. If one knows the place of the raisin, all its future is settled. But how does one know a place? One measures it.

:::try digits
The strip is one metre long, and you have measured that the raisin lies in a certain piece of the length of one millimetre. After how many folds do you know nothing at all about where it is? What if the piece is only as long as an atom, $10^{-10}$ metres? And how precisely would you have to measure, to say something about the place after $100$ folds?
+++ A hint
$2^{10} = 1024$.
+++ Ours
Each fold doubles the length of the piece in which the raisin can be, until the piece contains the middle. This must happen, for a piece that is longer than half the strip contains it. In this one fold the piece is laid onto itself, and need not become longer. But then it has an end at the right end of the strip, after the next fold one at the left end, and from then on it doubles until it is the whole strip. So at most one doubling is lost. As $2^{10}$ millimetres are more than a metre, and $2^9$ are not, eleven folds are always enough, and nine never are. After that the raisin may be anywhere. Whether it takes ten or eleven depends on where the piece lies: ten if it begins at the left end of the strip, eleven if its middle is the middle of the strip.

With atoms, $2^{33}$ is about $8.6 \cdot 10^9$, still less than $10^{10}$, and $2^{34}$ is more. So after $33$ folds one still knows something for certain, and all is lost after $34$ or $35$. To know something for certain after $100$ folds, it is enough that the piece is shorter than $\frac1{2^{100}}$ of the strip. This needs about $31$ digits after the point, since $2^{100}$ is about $1.3 \cdot 10^{30}$.
:::

To measure a thousand times better does not make the forecast a thousand times longer. It adds about ten folds. *Each fold uses up one letter of what one knows*, and the letters that are used up are gone.

You might say: let us calculate, then, with a machine. But a calculator has to begin with a number that it can store, and this is nearly never the number that we mean. Suppose that it stores $60$ digits after the point in the binary system. It takes a neighbour in place of $\frac13$, and from then on it doubles and subtracts without rounding, for this needs no further digits. So *each of its steps is correct*, and after some time the result has nothing to do with $\frac13$ any more. It is the true story of the neighbour.

Is a calculation with small errors always the true story of somebody else? Suppose that somebody pushes the raisin a little after each fold, to the left or to the right, never by more than $e$, and never out of the dough. The way of the pushed raisin need not obey the rule. It can be a way that no honest raisin could ever go.

:::piece push
:::

*Fold, and push as you like. Each row shows two raisins at the same time: the pushed one, and an honest one that nobody has pushed. After each step the honest one is chosen anew, from its first place on, so that it ends where the pushed one is now. Try to shake it off.*

:::try shadow
The pushed raisin has made $n$ folds. Show that you have not shaken it off: *there is an honest raisin which was never farther from it than $e$.*
+++ A hint
Forwards small errors can grow. And backwards?
+++ Another hint
Let the honest one end exactly where the pushed one is now. It can have come from a place in the left half and from one in the right half. (For the place $1$ both are the middle.) Take the one in the same half as the pushed raisin. If the pushed raisin was exactly in the middle, take either. Go back like this to the beginning.
+++ Ours
Let $y_0, y_1, \dots, y_n$ be the places of the pushed raisin, so $y_{i+1}$ is at most $e$ from $T(y_i)$. Set $x_n = y_n$. If $x_{i+1}$ is known, let $x_i$ be the place in the same half as $y_i$ with $T(x_i) = x_{i+1}$. There is one, since each half is stretched over the whole strip. (If $y_i = \frac12$, choose one of the halves.) In one half the fold doubles distances exactly. So
$$|x_i - y_i| = \tfrac12\,|x_{i+1} - T(y_i)| \le \tfrac12\bigl(|x_{i+1} - y_{i+1}| + e\bigr).$$
If $|x_{i+1} - y_{i+1}|$ is at most $e$, then so is $|x_i - y_i|$. At the end it is $0$. So it is at most $e$ all the way back.
:::

:::try endless
And if the pushing never ends? Then there is no last place from which one could go back. Find one honest raisin for the whole endless way.
+++ A hint
What tells you a raisin's place, if you know all its future?
+++ Another hint
Let the pushed raisin keep a diary. Compare it with the honest raisin that has the same diary.
+++ Ours
Read off the diary of the pushed raisin. By the law there is an honest raisin with this diary. Let $x_i$ be its places. Both are always in the same half, so the inequality of the last task holds for every $i$:
$$|x_i - y_i| \le \tfrac12\bigl(|x_{i+1} - y_{i+1}| + e\bigr).$$
Use it $k$ times, one after the other: the distance at the time $i$ is at most
$$\tfrac12 e + \tfrac14 e + \dots + \tfrac1{2^k}e + \tfrac1{2^k}\,|x_{i+k} - y_{i+k}|,$$
and this is less than $e + \frac1{2^k}$, since no distance in the strip is greater than $1$. As it is true for every $k$, the distance is at most $e$.
:::

:::law The shadow
If a raisin is pushed by at most $e$ after each fold, for ever, there is a raisin which nobody pushes and which is never farther from it than $e$.
:::

What makes a long forecast impossible keeps the calculation near a true story. Forwards a fold doubles an error, as long as both raisins lie in the same half. Backwards, along the same diary, it always halves it. So an error counts half as much one fold earlier, a quarter as much two folds earlier, and so on. So the sum of a thousand errors, counted in this way, is still at most $e$, and some honest story is nowhere farther away than the bound $e$ for a single one of them.

:::try who
So is a forecast possible after all? You calculate the way of a raisin, with an error of at most $e$ at each fold. There is an honest raisin near by. What have you learned about the raisin that you asked about?
+++ Ours
Hardly anything beyond the first folds. Let your calculation begin exactly where the raisin does. An error of $e$ is doubled at the next fold at most, and a new $e$ is added. So after $n$ folds the calculation is within $(2^n - 1)e$ of the raisin, and as soon as this is more than $1$ it says nothing.

The honest raisin of the last tasks begins within $e$ of the one that you asked about, but in general it is another one. The two may stay together or meet again, but nothing makes them do so. We found it with the help of the whole calculation: for finitely many folds from the last place backwards, for an endless way from its diary. It need not be the only one. Let the calculation begin at $\frac12$, make the error $e$ at the first fold, so that it comes to $1 - e$ and not to $1$, with $0 < e < 1$, and make no error afterwards. The raisins that begin at $\frac{1 - e}2$ and at $\frac{1 + e}2$ both come to $1 - e$ with the first fold, and from then on both are exactly where the calculation is.

What you do learn is of another kind: *that there are such ways*. If the calculation shows a raisin that stays near $0$ for twenty folds and then visits all parts of the strip, then an honest raisin does so too, up to $e$.
:::

So one cannot foretell the way. Can one foretell anything? Put the raisin in at random, so that each piece of dough has a chance equal to its length.

:::try coin
What is the chance that the diary begins with $LRRL$? Compare the diary with independent tosses of a fair coin that has $L$ on one side and $R$ on the other. Can somebody who sees only the letters find out whether they come from the dough or from this coin?
+++ Ours
The raisins whose diary begins with $LRRL$ fill a piece of the length $\frac1{16}$. So the chance is $\frac1{16}$, as for each other row of four letters. For $n$ letters all rows have the same chance $\frac1{2^n}$. This is exactly how independent tosses of a fair coin behave. Nobody can tell the difference, however long they look.
:::

On one side a rule without any chance in it, on the other a fair coin without any rule: and the two rows of letters have the same law. So what is known about coins is known about raisins. With probability $1$ [the share of the letters $L$ tends to one half](A:prob.limits.normal-numbers). The way is hidden, and the share is sure.

:::try planets
Jacques Laskar found by calculation that the inner planets behave a little like raisins. An error of $15$ metres in the place of the Earth today [grows to about $150$ metres in $10$ million years](https://arxiv.org/abs/1209.5996). In $100$ million years the same error becomes $150$ million kilometres, as much as the distance from here to the Sun. Do the two numbers fit together? How much farther could one see if one knew the place of the Earth up to $15$ millimetres?
+++ Ours
In $10$ million years the error becomes ten times as large. If it does so ten times, it becomes $10^{10}$ times as large, and $15$ metres times $10^{10}$ are $150$ million kilometres. It fits.

$15$ millimetres are a thousand times better. This is worth three times a factor of ten, so it gives $30$ million years more.
:::

What does one do then? Laskar and Mickaël Gastineau did not calculate one future but $2501$, all of them from beginnings that agree with what we know today. In about one of a hundred the orbit of Mercury becomes strongly eccentric within five thousand million years, so that the planet is much nearer to the Sun at one end of it than at the other, and in many of these cases Mercury hits Venus or the Sun. This is not a forecast of what will happen. It is a forecast of a share.

:::read R:dev.top.orbits.predict.fifty-five-steps | Can one predict a motion whose rule one knows exactly?
A computer doubles one tenth again and again, forgets what is before the point, and arrives at zero after fifty-five steps. What exactly it means that small errors grow, and whether a step must stretch for this.
:::

:::answer 2
**You do the same thing again and again. How does it end?** The rule is known, and the future is settled. What can one say about it, and what not?
:::

# Will it stop?
@ Is there a method that finds the end of every rule?

With the raisin our trouble was that we did not know its place exactly. With whole numbers there is no such trouble. Each step can be calculated without any error. So let us take a rule for the positive whole numbers $1, 2, 3, \dots$, and as long as we speak of such rules, *number* means one of these: *if the number is even, halve it. If it is odd, multiply it by $3$ and add $1$.* Stop when you come to $1$.

:::try seven
Begin with $7$. Then ask yourself: we have had two ways to find out about the end, that there are finitely many situations, and that something falls. Why does neither of them help here?
+++ Ours
$7$, $22$, $11$, $34$, $17$, $52$, $26$, $13$, $40$, $20$, $10$, $5$, $16$, $8$, $4$, $2$, $1$. It stops after $16$ steps.

There are infinitely many numbers, and nobody tells us beforehand how high the way will climb. [From $27$ it takes $111$ steps and climbs to $9232$.](A:logic.machines.eg-collatz) And the numbers do not fall at each step. Perhaps something else falls, but nobody has found it.
:::

Nobody knows whether every number comes to $1$. This is the *Collatz conjecture*. [It has been checked for all numbers up to $2^{71}$.](https://en.wikipedia.org/wiki/Collatz_conjecture)

Let us look at it with the eyes of the baker. After an odd number the next one is even, so we may halve at once. Let $C(n) = \frac n2$ if $n$ is even, and $C(n) = \frac{3n + 1}2$ if $n$ is odd. And let each number keep a diary: at each step it writes $E$ for even or $O$ for odd. The diary does not stop at $1$: there $C(1) = 2$ and $C(2) = 1$, and so on for ever.

:::try climb
Show that there are numbers that climb a thousand times without a pause.
+++ A hint
What does $C$ do with the numbers $3$, $7$, $15$, $31$?
+++ Ours
Let $n = 2^k m - 1$ with $k \ge 1$. This is odd, and
$$C(n) = \frac{3(2^k m - 1) + 1}2 = 2^{k - 1} \cdot 3m - 1.$$
This has the same form, with $k - 1$ in place of $k$. So from $2^{1000} - 1$ one gets a thousand odd numbers one after another, and each step makes the number about one and a half times as large.
:::

So no patience is enough for all numbers. But diaries that begin with a thousand times $O$ are rare. How rare?

:::try letters
Show that two numbers have the same first $k$ letters in their diaries if and only if their difference is divisible by $2^k$. How often does each row of $k$ letters occur among the numbers from $1$ to $2^k$?
+++ A hint
If both numbers are even, or both odd, how does the difference change with a step?
+++ Ours
For $k = 1$ this is the meaning of even and odd. Let $k > 1$. If the first letters differ, the difference is odd, and not divisible by $2^k$. If they agree, then
$$C(a) - C(b) = \frac{a - b}2 \ \text{ or }\ \frac{3(a - b)}2.$$
The other $k - 1$ letters agree if and only if this is divisible by $2^{k - 1}$, by what we know for $k - 1$. As $3$ is odd, this means in both cases that $a - b$ is divisible by $2^k$.

Among the numbers from $1$ to $2^k$ no difference of two is divisible by $2^k$. So they have $2^k$ different beginnings of diaries. There are only $2^k$ rows of $k$ letters, so each occurs exactly once.
:::

It is the dough again! There each row of $k$ letters belonged to one piece of dough among $2^k$ of the same length. Here it belongs to one number among $2^k$ in a row. So if one takes one of the numbers from $1$ to $2^k$ at random, each with the same chance, its first $k$ letters behave exactly like $k$ tosses of a fair coin. A large odd number is multiplied by about $\frac32$, an even one by $\frac12$. So a stretch with $j$ letters $O$ and $j$ letters $E$ multiplies by about $\bigl(\frac34\bigr)^j$, as long as the numbers stay large. This lets one expect that large numbers drift downwards. It is no proof. For each $k$ we have taken other numbers at random, and nothing shows that the diary of one given number has as many $O$ as $E$, or that the number comes to $1$. But this reason, and the numbers that have been checked, are why most people who have studied the conjecture believe it.

But it is a reason about most numbers, and it says nothing about a given one. Terence Tao [has made such a reason into a theorem](https://en.wikipedia.org/wiki/Collatz_conjecture) in 2019: first choose a bound $f(n)$ for each number $n$, which grows beyond all bounds with $n$, however slowly. Then for almost all numbers $n$, in a sense that he makes exact, the way from $n$ comes below $f(n)$. *Almost all* is not all, and which numbers are left out may depend on the bound. A single number that grows beyond all bounds, with steps down in between, would not contradict it, and neither would a second ring. (The first one is $1, 4, 2$ if one goes on at $1$ with the rule of Collatz, and $1, 2$ for the shorter rule $C$.)

## Lists of fractions

Perhaps nobody has been clever enough yet. Perhaps there is a method for all rules of this kind, and we only have to find it. John Conway looked at the simplest rules that one can think of. *Take a finite list of positive fractions, and a positive whole number. Multiply the number by the first fraction in the list for which the result is a whole number. Do the same with the result, and so on. Stop if no fraction will do.*

:::piece list
:::

*Choose a list and a beginning, and take steps. Look at the prime factors, not at the number.*

:::try read
What does the list with the single fraction $\frac32$ do with the number $2^a 3^b$? And what does the list $\frac56, \frac12, \frac13$ do with it?
+++ Ours
$\frac32$ can be used as long as there is a factor $2$, and turns it into a factor $3$. It stops at $3^{a + b}$. *The list can add.*

$\frac56$ takes away a factor $2$ and a factor $3$ together and writes a $5$. When one of the two kinds is used up, the others are removed by $\frac12$ or $\frac13$. It stops at $5^m$, where $m$ is the smaller one of $a$ and $b$. To see which one was larger, look at the number when $\frac56$ cannot be used for the first time: a factor $2$ is left if $a$ was larger, a factor $3$ if $b$ was, and neither if they were equal. *The list can compare.*
:::

:::try even
Write a list that begins with $2^a$ and stops at $1$ if $a$ is even, and at $3$ if $a$ is odd.
+++ A hint
Take away two factors at a time. Which fraction must come first?
+++ Ours
$\frac14, \frac32$. As long as there are two factors $2$, the first fraction removes them. If one is left, the second turns it into a $3$, and then no fraction will do. In the other order all factors would turn into $3$.
:::

The exponents of the primes are like heaps, and each fraction in lowest terms takes from the heaps of the primes below the line and gives to the heaps of the primes above it. A $1$ below the line means that nothing is taken, and a $1$ above the line that nothing is given. The fraction $\frac11$ does neither. It gives a whole number for every number, so if no fraction before it will do, the list takes it, and the number stays as it is for ever. [With six fractions one can multiply.](A:logic.machines.eg-fractions) Conway found a list of [fourteen fractions](https://en.wikipedia.org/wiki/FRACTRAN) that begins with $2$ and never stops. Now and then it comes to a power of $2$, and apart from the first number these are $2^2$, $2^3$, $2^5$, $2^7$, $2^{11}$, $2^{13}$, and so on. The exponents are the prime numbers, all of them, in their order. The list is the last one in the piece above. After $19$ steps it finds $2$, after $69$ steps $3$, after $281$ steps $5$.

How far does this go?

:::try build
Here is a small machine with two heaps of cards.

- Line 1: put a card on heap $A$, and go to line 2.
- Line 2: if there is a card on heap $B$, take one away and go to line 1. If there is none, stop.

What does it do? Write a list of fractions that does the same. Let the exponent of $2$ be the number of cards on heap $A$, and the exponent of $3$ the number on heap $B$.
+++ A hint
The list must know in which line the machine is. Use a prime number for each line, and let the number always contain exactly one of the two.
+++ Another hint
Take $5$ for line 1 and $7$ for line 2. Line 1 turns a factor $5$ into the factors $2$ and $7$.
+++ Ours
The machine carries the cards of heap $B$ to heap $A$, one at a time, and adds one more. With $a$ and $b$ cards at the beginning, heap $A$ has $a + b + 1$ in the end.

The list is $\frac{14}5, \frac5{21}, \frac17$, and the beginning is $5 \cdot 2^a 3^b$. The first fraction is line 1. The second is the first half of line 2: it needs a factor $7$, which says "we are in line 2", and a factor $3$, which is a card on heap $B$. If there is no factor $3$, the third fraction removes the $7$, and then no fraction will do. The list stops at $2^{a + b + 1}$.
:::

Nothing in this was special. Take any number of heaps and any number of lines, each of which puts a card on a heap or takes one away if it can. Give each heap a prime number and each line another one (or two that take turns, if a line leads back to itself). Then a line that adds becomes one fraction, and a line that takes away becomes two (twice as many, if the line has two primes). [This always works.](A:logic.machines.fractions)

Such machines look poor. But one can add with them, compare, multiply, and step by step build everything that a computer does. *[Whatever a computer program can calculate](A:logic.diagonal.register-machine), a list of fractions can calculate too.* Now there is [one program that runs all programs](A:logic.diagonal.universal): one gives it a program and an input, both written as numbers, and it does what that program does with that input. Take a machine with heaps for this one program, and the list of fractions for this machine. The list is always the same. The program and its input are only two exponents in the beginning, and the run of the list stops if and only if the program stops with this input. So a method that finds the end of every list would find the end of every program.

:::try halt
Suppose that there were a method that says for each program $p$ and each input whether $p$ stops with this input or runs for ever. A program is a text, so it can be its own input. Find a program for which the method is wrong.
+++ A hint
If there were such a method, it could be written as a program itself, and used inside another one. How does one spoil a forecast that one can read?
+++ Ours
Let $q$ be this program. Its input is a program $p$. It asks the method whether $p$ stops with the input $p$. If the answer is yes, $q$ goes round in a circle for ever. If the answer is no, $q$ stops.

Now give $q$ to itself. If the method says that $q$ stops with the input $q$, then $q$ runs for ever. If it says that $q$ runs for ever, then $q$ stops. So the method is wrong about $q$, whatever it says.
:::

:::law No method for every end
There is no method that says for each finite list of positive fractions and each positive whole number as the beginning whether the run stops.
:::

[Alan Turing's theorem](A:logic.diagonal.halting) is behind this. It does not say that some list has an end that nobody can ever find out. It says that no single method is right about all lists. And Conway [showed in 1972](https://en.wikipedia.org/wiki/Collatz_conjecture) that this happens very near to the numbers that we began with: take the rules that look at the remainder $i$ which a number $n$ leaves on division by a fixed whole number, and go on to $a_in + b_i$, where the fractions $a_i$ and $b_i$ belong to the rule and are such that the result is always a whole number. Halving and tripling is such a rule. There is no method that says for each such rule and each beginning whether one ever comes to $1$.

:::try patience
Perhaps we only have to wait long enough. Somebody promises a formula: from the list and the beginning it calculates a number $W$, and if the run has not stopped after $W$ steps, it never will. Why can there be no such formula?
+++ Ours
With it we would have a method. Calculate $W$, take $W$ steps, and look. If the run has stopped, say yes, and if not, say no.

So whatever formula somebody proposes, there is a run that stops, but later than this formula says.
:::

:::try bounded
And if we knew that the numbers in a run never exceed some bound $B$? Then find a method.
+++ Ours
Then there are at most $B$ situations. If the run has not stopped after $B$ steps, some number has come twice, and the run goes round for ever. It is what we knew about ten cards.

So there is no formula, either, that gives for each list and each beginning a bound $B$ for how high the run climbs if it stops. For a run that stops never comes to the same number twice. If its numbers are at most $B$, it stops after fewer than $B$ steps. So $B$ would do what the number $W$ of the last task was to do.
:::

There are two ways, then, of not knowing the end. *The raisin*: the rule is simple, we know all diaries that there can be, and each of them belongs to exactly one raisin. We only do not know exactly enough which raisin we have. *The list*: we know the beginning exactly, and each step is without error. For some lists one sees the end at once. But no method is right about all of them. A method that never says anything false is silent about some list and some beginning. Another method may answer there, but it is silent somewhere else.

# Your turn
@ What stops, what goes round, and what cannot be told?

## Four problems

:::try half
**Half a fold.** Is there a step $S$ of the strip such that doing $S$ twice is the same as one fold, $S(S(x)) = T(x)$ for every $x$? The step $S$ may be as wild as you like. It need not be continuous. (Look for the rings of two places first.)
+++ A hint
$\frac25$ and $\frac45$ are the only ring of two. Where can $S$ send $\frac25$?
+++ Another hint
$S$ and $T$ can be exchanged: $S(T(x))$ and $T(S(x))$ are both $S(S(S(x)))$. So what does $S$ do with a ring?
+++ Ours
There is none. After two folds four raisins are back: $0$ and $\frac23$, which rest, and $a = \frac25$ and $b = \frac45$. So these two form the only ring of two.

Suppose that $S$ exists. As $S(T(x)) = T(S(x))$ for all $x$, we have $T(T(S(a))) = S(T(T(a))) = S(a)$. So $S(a)$ is one of the four. It does not rest. For if $T(S(a)) = S(a)$, then $S(b) = S(T(a)) = T(S(a)) = S(a)$. Do $S$ once more: $T(b) = T(a)$, so $a = b$, which is false.

So $S(a)$ is $a$ or $b$. If $S(a) = a$, then $T(a) = S(S(a)) = a$, which is false. If $S(a) = b$, then $S(b) = S(S(a)) = T(a) = b$, hence $T(b) = S(S(b)) = b$, which is false too.

With eight cards it is the same: there is one ring of two, so no move is half a move.
:::

:::try spread
**Every crumb goes everywhere.** Take any piece of the dough of the length $\frac1{100}$. After how many folds is some of it at every place of the strip, wherever the piece was? Conclude: however near to a raisin $x$ you look, you find a raisin that is at least half the strip away from $x$ after some fold.
+++ A hint
Which pieces does one know that are stretched over the whole strip?
+++ Ours
The $2^n$ pieces that belong to the rows of $n$ letters have the length $\frac1{2^n}$ and are stretched over the whole strip in $n$ folds. A piece of the length $\frac1{100}$ surely contains one of them if $\frac2{2^n} \le \frac1{100}$. For $n = 8$ we have $\frac2{256} < \frac1{100}$. So eight folds are always enough.

Seven are not. The piece from $0.495$ to $0.505$ becomes the piece from $0.99$ to $1$, then the one from $0$ to $0.02$, and after seven folds the one from $0$ to $0.64$.

In the same way a piece round $x$, however short, contains one that is stretched over the whole strip in $n$ folds, for some $n$. So it contains a raisin that is at $0$ then, and one that is at $1$. One of the two is at least $\frac12$ away from the place where $x$ is then.
:::

:::try relatives
**Three relatives.** Change what the rule does with odd numbers, and let even numbers be halved as before. All numbers are positive whole numbers.

1. An odd number $n > 1$ goes to $n + 1$, and $1$ is the end. Does every number come to $1$?
2. An odd number $n$ goes to $3n - 1$. Does every number come to $1$?
3. An odd number $n$ goes to $3n + 3$. Show that if the Collatz conjecture is true, each number comes to $3$.
+++ A hint
In the third rule look at what happens to numbers that are divisible by $3$.
+++ Ours
1. Yes. An odd number $n > 1$ goes to $n + 1$ and then to $\frac{n + 1}2$, which is smaller than $n$. So after at most two steps the number has become smaller, as long as it is not $1$. Here we have found something that falls.
2. No. $5, 14, 7, 20, 10, 5$ is a ring.
3. If one halves again and again, an odd number comes at last. It goes to $3n + 3 = 3(n + 1)$. From then on all numbers are divisible by $3$: half of $3m$ is $3 \cdot \frac m2$, and an odd $3m$ goes to $9m + 3 = 3(3m + 1)$. So the number $m$ in $3m$ follows exactly the rule of Collatz. If $m$ comes to $1$, then $3m$ comes to $3$.
:::

:::try unsort
**Without sorting.** Lay the heaps in a row, and do not sort them. At each move put the new heap at the left end and close the gaps where a heap has disappeared. Do ten cards still end at $4, 3, 2, 1$, now in this order?
+++ A hint
If you forget the order, which game is it?
+++ Another hint
Suppose that the sizes are $4, 3, 2, 1$ in some order. Which heaps are there after four moves, and where do they stand?
+++ Ours
Yes. If one forgets the order, it is the old game, since the move does not look at the order. So after some moves the sizes are $4, 3, 2, 1$ in some order, and they stay so.

From then on each move puts a new heap of $4$ at the left end, and the heap of $1$ disappears. After four moves all the old heaps have disappeared. The four heaps that are there are the new ones, the last one at the left. The last one has $4$ cards, the one before it has lost one card and has $3$, and so on. So the row is $4, 3, 2, 1$.
:::

## Still open

**Halving and tripling.** Nobody knows whether every positive whole number comes to $1$ under the rule of Collatz. If one goes on at $1$, one gets the ring $1, 4, 2$. Nobody knows whether there is a second ring, or whether some number grows beyond all bounds, with steps down in between.

**The digits of one number.** Write a number in binary digits, and if there are two ways, take the one that ends in zeros. Doubling the number, and forgetting what is before the point, then moves the digits behind the point forwards by one place, and the first of them is lost. For almost all numbers half of the digits are ones in the long run. Nobody can prove this [for the number $\sqrt2$](https://mathworld.wolfram.com/NormalNumber.html), although one can calculate its digits as far as one likes.

**The planets.** In most of the calculated futures the planets go on much as they do now, in a few they do not. The places of the planets today are not known well enough to choose among them.

:::answer 3
**You do the same thing again and again. How does it end?** Answer for the last time. Say what one can know without walking, what one can know only about most beginnings, and what nobody can know by one method.
:::

:::ours
**Our answer.** If there are only finitely many situations, it goes round in a ring from some step on, and a rest is a ring of one. Which ring it is, one often learns from a quantity that falls. It cannot fall for ever, and one asks what is left when nothing falls any more. For ten cards this gave the whole answer without playing. For eight it gave the two rings, but not which of them a given beginning reaches.

If there are infinitely many situations, nothing needs to come back. A number may run away, or come nearer and nearer to a rest without reaching it. In the dough neither can happen. But there every diary is kept by exactly one raisin, so every future that one can write down happens to somebody: rest, rings of every length, and a way that comes near to every place. The fractions end in rings, and all others have infinitely many late places. The rule settles the future of each raisin. But each fold uses up one letter of what we know about the beginning. With $n$ letters we know in which half the raisin lies before each of the first $n$ folds, and nothing about its place after them. If it was put in at random, one can still foretell shares, as with a coin. A calculation with small errors need not itself be a true story, but it always stays near one, though perhaps the story of another raisin.

And if we know the beginning exactly and the step exactly, there may still be no short way to the end. One can answer for this rule or for that one, if one finds a reason. But no method answers for all rules, and none calculates how long one would have to wait.
:::

:::found
- Why heaps of cards end as they do, for every number of cards, read off from wheels that turn at different speeds
- Tail and ring, wherever there are finitely many situations
- That each endless diary belongs to exactly one raisin, and how one finds it
- A raisin that comes near to every place, and the proof that finitely many late places form one ring
- Why a forecast needs one more letter for each fold, and why a calculation with small errors stays near the true story of some raisin
- Why the diary of a raisin that is put in at random cannot be told from independent tosses of a fair coin
- How one turns a machine into a list of fractions, and why no method knows the end of all of them
:::
