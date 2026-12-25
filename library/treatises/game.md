---
title: Against the page
question: What can a sentence tell apart?
subject: Logic
treatise: languages
needs: >-
  You need to know [when a sentence is true](R:dev.logic.sentences.truth.square-is-two) and [what changes if "every" and "some" change places](R:dev.logic.sentences.quantifiers.always-awake). Both are said again in a few words. Under "Almost every world" a little is counted.
---

Two rows of points, one with $6$ and one with $7$. You say that they are different, and the page says that nobody will notice.

So play. There are three rounds. In each round *press a point in one of the rows*, whichever you like, and the page answers with a point in the other. In the end three points are chosen in each row. If they stand in the same order, the page has won. If they do not, or if the page has no answer, you have told the rows apart.

[[retry|Begin again]] [[show|Show me how to win]]

You can win, but not in every way. Against rows of $7$ and $8$ you cannot win at all.

What does this game have to do with logic? Everything a sentence can say about a world, it says by such moves. **What the page can defend in the game, no sentence can see.** This page proves it, and uses it to find out what sentences are blind to.

## A sentence is a game
@ What does one do when one says "every" and "some"?

Here is one row, and a sentence about it: *for every point there is a point further to the right.* You doubt it, and the page defends it. "Every" is your move: press a point. "There is" is the move of the page.

[[#one]]The page answers and answers, until you press the last point. So the sentence is false in this row. In the row of all whole numbers $0,1,2,\dots$ it is true, for there the page can always answer.

A sentence is true if whoever defends it can win, however the other plays. The order of the words is the order of the moves. "There is a point such that every point is further to the left or the same" lets the page begin, and it takes the last point and wins.

In this page a sentence may speak of the points and of their order. It may use "and", "or", "not", and "for every point" and "there is a point" as often as it likes, one inside the other. It may not speak of sets of points or count them. The number of moves in the longest such nest is the *depth* of the sentence. "For every $x$ there is a $y$ further to the right" has the depth $2$.

## Two worlds
@ When do two worlds satisfy the same sentences?

Now two worlds, as at the beginning. You choose in either of them, and the page answers in the other.

*If the page can hold $n$ rounds, however you play, then every sentence of depth at most $n$ is true in both worlds or false in both.*

*Proof.* We show a little more. Suppose that some points $a_1,\dots,a_k$ have been chosen in the one world and $b_1,\dots,b_k$ in the other, and that the page can hold $n$ more rounds. Then the two worlds agree on everything of depth at most $n$ that one can say about the chosen points.

With depth $0$ one can only say which of the points are the same and how they stand. As the page has not lost, this agrees. If two statements agree in both worlds, so do their "and", "or" and "not".

What remains is "there is a point $x$ with …", where the rest has a depth of at most $n-1$. Suppose it is true in the first world, for the point $a$. Then play $a$. The page has an answer $b$ and can still hold $n-1$ rounds. So what is said of $a$ in the first world holds for $b$ in the second, because its depth is smaller. So there is such a point there too. And from the second world to the first it goes the same way, because you may choose in either. Finally, "for every" is "there is no point with not …".

So to see that something *cannot be said*, nobody has to go through all sentences. It is enough to play well. (There is another way, with [a map that a sentence cannot notice](R:dev.logic.sentences.symmetry.which-hand).)

## Rows
@ How far can one count with three moves?

How should one play? As at the beginning, you against the page.

[[five|5 and 6]] [[seven|7 and 8]] [[long|7 and 20]] [[fourth|One more round]]

[[#rows]]*Two rows with at least $2^n-1$ points each cannot be told apart in $n$ rounds.*

*Proof.* Think of a wall at both ends of each row. Between two neighbours among the chosen points and the walls there is a gap, and we measure it in steps. The page takes care of this: when $r$ rounds are left, corresponding gaps are *equal, or both at least $2^r$*.

At the beginning the only gap goes from wall to wall. It has at least $2^n$ steps in both rows. Good.

Now you press a point in a gap, and it splits it in two. If the corresponding gap is equal, the page copies you. If both are at least $2^r$, there are two cases. If one of your two parts is shorter than $2^{r-1}$, the page makes the same part just as long. Then the other part has more than $2^{r-1}$ steps left in both rows. If both of your parts have at least $2^{r-1}$, the page goes $2^{r-1}$ steps from the left end of its gap, and what is left is at least as much. In both cases the rule holds for $r-1$.

At the end $r=0$. Each gap has at least $2^0=1$ step in both rows, so the points stand in the same order.

And the number is exact. *If one row has fewer than $2^n-1$ points and the other has more than that row, you can win in $n$ rounds.* Press the middle of the longer row. However the page answers, on one side its part is too short and yours is longer. Go on there. Each round halves what the page can hide behind.

So with $n$ moves one can count up to $2^n-2$, and after that all rows look alike.

**No sentence says "the number of points is even".** For it would have some depth $n$. The rows with $2^n-1$ and with $2^n$ points agree on it, and one of the two numbers is odd.

## Worlds without end
@ Can a sentence see that a point is missing?

Above there are all numbers of a line, and below only the fractions. There are far more points above, and below there is a hole at $\sqrt2$, at $\pi$, and at every number that is not a fraction. Can a sentence see the holes?

[[#dense]]*Press where you like, above or below, as often as you like.* The page always has an answer. Between two fractions there is another one, and beyond each there is one. More is never needed: your point lies between two chosen points, or beyond them all, and the page needs only some point in the corresponding place.

[[clear|Clear the lines]]

So the page can hold any number of rounds. **All sentences about the order that are true for the line are true for the fractions.** That the line has no gaps is something one can say only if one speaks of sets of points, and [there are six ways to say it](R:dev.ana.line.equivalent-forms.six-promises). A sentence that speaks of points alone cannot.

[[#beyond]]And here is a stranger world. Above are the numbers $0,1,2,\dots$. Below are the same, and after all of them comes a whole new line of points without beginning and without end. Each new point is larger than every number.

Play. The rule for rows helps the page here as well, if a gap without end counts as larger than each $2^r$. So no sentence about the order sees that there is something behind the numbers.

{T0: Even if the sentences may use addition and multiplication, there is such a world, in which every sentence that is true for the numbers is true, and in which some number is larger than $0$, than $1$, than $2$ and so on. This follows from the compactness theorem: if each finite part of a list of sentences is true in some world, the whole list is true in one.}

## Almost every world
@ What is true in a world that was made by chance?

Leave the rows, and take points of which any two are joined or not. A sentence may now speak of "joined" instead of the order. For each pair somebody has thrown a coin.

[[#graph]]*Press some points.* Press once, and you wish for a point that is joined to it. Press twice, and you wish for one that is not joined to it. The points that fulfil all your wishes light up. *Up to three wishes, there is nearly always one.*

[[throw|Throw the coins again]] [[wishless|No wishes]]

Let $N$ be the number of points, and take $m$ wishes. A given point fulfils them all with the probability $2^{-m}$. That none of the $N-m$ others does has the probability $(1-2^{-m})^{N-m}$. There are at most $(2N)^m$ ways to make $m$ wishes. So the probability that some wishes remain unfulfilled is at most
$$(2N)^m\,(1-2^{-m})^{N-m},$$
and this tends to $0$ as $N$ grows, for a power is nothing against an exponential.

Now let two worlds be given in which all choices of fewer than $n$ wishes can be fulfilled. Then the page can hold $n$ rounds. For at each move fewer than $n$ points were chosen before. You press a new point, and it is joined to some of them and not to others. The page wishes for the same. (If you press an old point, it takes the old answer.)

*So all these worlds agree on every sentence of depth at most $n$.* And as $N$ grows, almost every world is one of them. Therefore:

**For each sentence, the share of all ways to join $N$ given points in which it is true tends to $0$ or to $1$.**

There is nothing in between. That some three points are joined to one another is true almost always, and that some point is joined to no other, almost never. And "the number of points is even" is true for every second $N$ always and for the others never. So here too no sentence says it.

Glebskii, Kogan, Liogonkii and Talanov proved this in 1969, and Ronald Fagin, independently of them, in 1976.

## What a sentence does see
@ Is everything hidden, then?

Not at all. A single world with finitely many points can be described completely by one sentence. For the row of $5$: there are five points, each to the right of the one before, and every point is one of them. It needs a certain depth, and there it is.

[[#last]]What is hidden from a sentence is hidden *because it has only so many moves*. Take one round more, and you see twice as far. You see it on the rows of $7$ and $8$: three rounds are not enough, and four are.

[[three|Three rounds]] [[four|Four rounds]]

And whoever wins has said something. *If you can win in $n$ rounds, some sentence of depth at most $n$ is true in one of the two worlds and false in the other.* So the game and the sentences see exactly the same.

*Proof.* Take a world in which $k$ points are chosen. We write down a statement about them that holds in another world, for $k$ points there, exactly if the page can hold $n$ rounds between the two. For $n=0$ it says which of the points are the same and how each pair stands. For $n$ rounds it says two things. For each point $x$ of our world, there is a point for which the statement for $n-1$ rounds holds that we wrote down for the chosen points together with $x$. And every point fulfils one of these statements. The first part answers your moves in our world, and the second your moves in the other.

If our world is endless, there seem to be endlessly many $x$. But for $n-1=0$ there are only finitely many different statements about $k+1$ points, and from finitely many of them only finitely many can be put together for the next round. So what we wrote is a sentence. With no point chosen, it is true in our world. If you can win, it is false in the other.

And a list of sentences without end can say what no single one says. "There are at least $2$ points", "there are at least $3$ points", and so on: together they say that there are infinitely many. No sentence does it alone. For take the world that begins like $0,1,2,\dots$ and ends like $\dots,-2,-1$, with nothing in between. By the same rule on gaps the page can hold $n$ rounds between it and every row that is long enough. So whatever a sentence says of this endless world, it says of some finite ones too.

So "are these two worlds alike?" is a question with a number in it: *in how many rounds?*

::inquiries
