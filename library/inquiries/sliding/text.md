title: What the moves keep
question: How can one prove that there is no way?
design: sliding
needs: remainders; groups are not needed; continuous maps and complex numbers in the sixth and seventh chapter
colour: #6b3a5e
form: chapters

# Fourteen and fifteen
@ What have you shown if you have searched for an hour and found nothing?

Fifteen tiles lie in a frame with sixteen places. One place is empty, and a tile beside it may slide into it. All tiles are in order, except that the last two have changed places.

:::piece frame
:::

*Put them in order.* The empty place shall be in its corner again at the end.

In the first months of 1880 this game was a craze in the United States, and nobody could do it. Sam Loyd, who liked to say that the puzzle was his invention, later offered a thousand dollars for a solution. [It was not his invention](https://en.wikipedia.org/wiki/15_puzzle), and his money was safe.

What does an hour of failure prove? Nothing. There are more than ten million million positions, and in an hour you have seen a few thousand. A search ends when you find the way, or when you are tired. If there is no way, it never tells you so.

So to know that there is *no* way one needs something else than a search.

:::answer 0
A first answer, however rough. **How can one prove that there is no way?**
:::

## Sixteen things

Let us call the empty place the *hole*, and let us treat it as a thing too. Then sixteen things lie on sixteen places. One slide does something very simple: *the hole and a tile change places.* So every way, however long and clever, is a sequence of swaps of two things. And what we want is a single swap, of the $14$ and the $15$.

:::try colours
Look only at the hole. At the end it is back in its corner. What can you say about the number of slides?
+++ A hint
Paint the places black and white like a chessboard. What does the hole do at each slide?
+++ Ours
At each slide the hole goes from a white place to a black one or from a black one to a white one. If it is back in its corner, the colour is the same as at the beginning. So it has changed an even number of times, and *the number of slides is even*. It can be $4$ or $1000$, but not $7$.
:::

So a solution would be an even number of swaps with the same result as one swap. Is that possible? For the hole we know where it goes. The other things go anywhere. We need something that belongs to an arrangement of things and that every swap changes in the same way.

## Rings of arrows

Here are eight things on eight places. From each place an arrow leads to the place where the thing lying there belongs. If the thing is where it belongs, the arrow leads back to its own place.

:::piece rings
:::

One arrow leaves each place, and one arrives, because each thing belongs to one place and each place has one thing that belongs there. So if you follow the arrows, you come back to where you began. *All places are divided into rings.* A thing that lies where it belongs is a ring by itself.

:::try rings
Press two places. The things on them are swapped. What happens to the number of rings? Try it with two places in the same ring, and with two in different rings. Then explain it.
+++ A hint
Say that the arrow from $a$ leads to $a^\prime$, and the arrow from $b$ leads to $b^\prime$. Where do they lead after the swap?
+++ Ours
After the swap the thing with the goal $b^\prime$ lies on $a$, and the thing with the goal $a^\prime$ lies on $b$. So the two arrows have exchanged their heads, and all others stay.

*Same ring.* One walks from $a$ to $a^\prime$ and further, at some time over $b$ to $b^\prime$ and further, back to $a$. Now the arrow from $a$ jumps to $b^\prime$, and from there one comes to $a$ directly, without passing $b$. This is a ring. The rest, from $a^\prime$ to $b$ and back to $a^\prime$, is another one. The ring has been cut in two.

*Different rings.* From $a$ one jumps into the other ring at $b^\prime$, goes through all of it to $b$, and from there to $a^\prime$ and through the first ring back to $a$. The two rings have become one.

So *each swap changes the number of rings by exactly one*, up or down.
:::

:::law Even or odd
Finitely many things lie on places, one on each. If one arrangement can be made from another by an even number of swaps of two things, it cannot be made from it by an odd number.
:::

*Proof.* Let the second arrangement say where each thing belongs. In it every place is a ring by itself, so there are as many rings as places. Begin with the first arrangement, which has some number of rings. Each swap changes this number by one. So on every way the number of swaps is even if the two numbers of rings are both even or both odd, and otherwise it is odd. $\square$

:::try fourteen
Finish the matter of the $14$ and the $15$.
+++ Ours
Suppose that somebody has slid the $14$ and the $15$ into each other's places, with all else as before and the hole in its corner. Each slide is a swap of two of the sixteen things. The number of slides is even, because the hole has come home. But the same arrangement is made by one swap, and one is odd. By the law this cannot be.
:::

It is worth looking at what has happened here. We have said nothing about any particular way. We did not find out how many slides a way has. That number is not even determined, since one can always walk a detour. *But its remainder on division by $2$ is determined, and it is determined twice:* once by the hole, and once by the arrangement. If the two disagree, there is no way.

:::try three
Which of these positions of the frame can this argument exclude, if one starts from the ordered one with the hole in the last corner?

1. The tiles in the opposite order, $15, 14, \dots, 2, 1$, with the hole in the last corner.
2. The hole in the *first* corner, and then $1, 2, \dots, 15$ in order.
3. The three tiles $13$, $14$ and $15$ moved round, to $14, 15, 13$, with the hole in the last corner.
+++ A hint
Count rings, or count swaps. For the second one also follow the colour of the hole.
+++ Ours
1. The tiles $15$ and $1$ change places, $14$ and $2$, and so on. The $8$ stays. These are seven swaps, an odd number. The hole is at home, so the number of slides is even. *Excluded.*
2. Each of the sixteen things has moved on by one place, and the last one has gone to the front. So all places form one ring. In the ordered arrangement there are $16$ rings. The number goes from $16$ to $1$, which is a change by $15$, so the number of swaps is odd. The hole goes from corner to corner by three steps along and three up, or by a detour, but always in an even number, since the two corners have the same colour. *Excluded.*
3. Three things in one ring, two swaps, an even number. The hole is at home. *Not excluded.* Is it then possible? The law does not say so. It says "no" or it says nothing.
:::

William Woolsey Johnson and William Story published the explanation in 1879. They also settled the third case.

:::found
- A search that finds nothing proves nothing
- Each swap changes the number of rings by one
- Whether the number of swaps is even or odd depends only on the first and the last arrangement
- Fourteen and fifteen cannot be exchanged
:::

# What the pegs demand
@ How does one find what is kept?

The chessboard fell from the sky. Somebody had the idea to paint the places, and it worked. With another game, will it be a chessboard again? One would like to *look for* what is kept, and not to wait for an idea.

Here is another game. There is a peg on each of the $33$ places except the middle one. A peg may jump over a neighbour, along a row or a column, to the next place if that is empty. The peg that it has jumped over is taken away. At the end one peg shall be left.

:::piece pegs
:::

It is hard. Usually three or four pegs are left, far from each other. If one succeeds, where is the last peg?

## Ask the moves

Let us try to add something up. Give a *value* to each place. The values need not be ordinary numbers, only things that can be added and subtracted according to the usual rules. For each position we add up the values of all places on which there is a peg. *Which values make a sum that no jump changes?*

Let $a, b, c$ be the values of three neighbours in a row or column. If the peg on the first jumps over the second to the third, the sum loses $a$ and $b$ and gains $c$. So we need
$$a + b = c .$$
This must hold for every three neighbours in a line, and in both directions, since one can also jump the other way.

:::try twice
Write down what the two directions demand. What follows for the value $b$ in the middle? And what follows for all places of the board?
+++ A hint
From $a + b = c$ and $c + b = a$ you can get rid of $a$ and $c$.
+++ Another hint
Which places of the board never lie in the middle of three? What can you say about them if you know it for their neighbours?
+++ Ours
Put the first equation into the second one: $a + b + b = a$. So $b + b = 0$. *Twice the value in the middle is nothing.*

Most places lie in the middle of three neighbours. Only the eight outer corners of the arms do not. Such a corner has a value $a$ at the end of a line $a, b, c$ in the arm, pointing to the middle of the board. The places of $b$ and $c$ do lie in the middle of some line. And $a = c + b$, so $a + a = (c + c) + (b + b) = 0$.

So for every value $x$ on the board $x + x = 0$.
:::

This is remarkable. We did not choose to calculate with even and odd. We wanted to add, with any values whatever, and *the moves have told us that twice anything must be nothing*. Nobody had to think of a chessboard.

Now it becomes easy. As $b = -b$, the condition says
$$a + b + c = 0$$
for any three neighbours in a line.

:::try period
Four places in a line have the values $a, b, c, d$. What is $d$? What does this say about the whole board?
+++ Ours
We have $a + b + c = 0$ and $b + c + d = 0$. So $a = d$. *After three steps the values repeat*, in rows and in columns.

From each place of the board one can come to the nine places in the middle by such steps. So these nine values determine all others. And among the nine it is enough that each row and each column adds up to $0$.
:::

If we use only the values $0$ and $1$, with $1 + 1 = 0$, then a choice of values is a set of *marked* places, and the sum says whether the number of pegs on marked places is even or odd. In the middle square every row and every column must have an even number of marks, so none or two. Four marks can be chosen freely, in the corner of two rows and two columns. The others follow. So there are $2^4 = 16$ patterns.

:::piece marks
:::

*Press the four places in the corner of the small square to choose a pattern. Then jump.* The number of pegs on marked places goes down by two or stays the same. It never changes between even and odd.

:::try last
The board begins with all places full except the middle one. Suppose that one peg is left at the end. On which places can it be?
+++ A hint
First count the marked places on the full board. The board can be cut into eleven lines of three neighbours.
+++ Another hint
If the last peg is on the place $P$, then for each pattern $P$ is marked exactly if the middle is. Find a pattern that marks the middle and not some given other place of the small square.
+++ Ours
The arms are cut into eight lines of three, across the arm, and the middle square into three. In each line the number of marks is $0$ or $2$. So on the full board the number of marked places is even, for each pattern. Take away the peg in the middle. Then the number is odd exactly if the middle is marked. This stays so to the end. So for every pattern *the last place $P$ is marked exactly if the middle is*.

Move $P$ by steps of three into the small square, to the place $P^\prime$. If $P^\prime$ is not the middle, it is in another row or in another column. In the first case choose the middle row and the row that is not that of $P^\prime$, and any two columns of which one is the middle one. Mark the four places where they cross. This is a pattern with the middle and without $P^\prime$. If only the column is different, do the same with rows and columns exchanged. So $P^\prime$ must be the middle.

The places from which one comes to the middle by steps of three are the middle itself and the four places in the middle of the outer edges. *One of these five it must be.*
:::

:::law The last peg
If the game begins with the middle empty and ends with one peg, this peg is in the middle or in the middle of one of the four outer edges.
:::

All five do occur. For the middle one has to find a game, and the piece at the top can show you one. And then the other four are easy.

:::try four
Suppose that you know a game that ends in the middle. How do you get one that ends in the middle of an outer edge?
+++ Ours
Look at the last jump. Before it there are two pegs, on two neighbouring places beside the middle, say on the first and the second place to the right of the middle. The outer one jumps over the inner one into the middle. Let the inner one jump over the outer one instead. It lands on the third place to the right, in the middle of the edge. By turning the whole game one gets the other three.
:::

:::read A:comb.games.solitaire | Where the last peg can be
The same theorem with two sums at once, each with four values.
:::

## No sum at all

:::try french
In France there are boards with $37$ places: each corner between two arms has one more place, so that the middle rows and columns have the lengths $3, 5, 7, 7, 7, 5, 3$. All places are full except the middle one. Can one peg be left?
+++ A hint
The four new places are two steps along and two steps up from the middle. To which places of the small square do they correspond?
+++ Another hint
Let the small square have the corners $p, q, r, s$. What is $p + q + r + s$?
+++ Ours
The values repeat as before, and the new places correspond to the four corners of the small square. The two upper corners and the place between them add up to $0$, so the two corners together have the value of the upper middle place. The two lower ones have the value of the lower middle place. Together this is the value of the middle, since the middle column adds up to $0$.

The $33$ old places add up to $0$. So the full board has the value of the middle, and without the peg in the middle the sum is $0$, for each pattern. If one peg were left, its place would be marked in no pattern. But every place is marked in some. *One can never end with a single peg.*
:::

And is it true, on the other hand, that one can go from one position to another whenever all sixteen sums agree? No. Leave three pegs, one in the middle, one in the middle of the left edge and one in the middle of the right edge. All three count the same in every pattern, and two of them cancel. So the sums are the same as for a single peg in the middle. But no two pegs are neighbours, and there is no jump at all.

:::try onlyone
Use the recipe for swaps. We look for all sums of this kind: each swap of the things on the places $p$ and $q$ adds a certain amount $t_{pq}$, which may depend on the two places, and the total shall depend only on the arrangement that one reaches. Show that all amounts are equal, and that twice this amount is nothing.
+++ A hint
A swap done twice is nothing.
+++ Another hint
Swap $p$ and $q$, then $q$ and $r$, then $p$ and $q$ again. Which single swap is this?
+++ Ours
A swap done twice gives back the arrangement, so $t_{pq} + t_{pq} = 0$.

Swap the contents of $p$ and $q$, then of $q$ and $r$, then of $p$ and $q$. The thing from $p$ goes to $q$, then to $r$, and stays. The thing from $r$ goes to $q$, then to $p$. The thing from $q$ goes to $p$, and at the end back to $q$. So this is the swap of $p$ and $r$. Hence $t_{pr} = t_{pq} + t_{qr} + t_{pq} = t_{qr}$. So two swaps with a place in common add the same amount. For two swaps without a common place, $p, q$ and $r, s$, compare both with that of $q$ and $r$. So all amounts are one amount $t$, with $t + t = 0$.

For arrangements there is therefore *only one sum*, and it says whether the number of swaps is even or odd. By adding one cannot find out more.
:::

So the recipe is: let the moves say what they want, and calculate where they are satisfied. The answer comes with its own kind of number. In both games it was even and odd, but nobody has decided this beforehand.

:::found
- To find a sum that is kept, let the values be unknown and ask each move for its equation
- The moves decide modulo what one has to calculate
- For the pegs there are sixteen patterns of marks, for swaps only even and odd
- If the sums agree, there may be no way all the same
:::

# Everything that is not forbidden
@ When is there certainly a way?

With the pegs the sums were not everything. How is it with the tiles? The law of even and odd forbids half of all arrangements. Is the other half possible, or is there something else that we have not seen?

To prove that there is a way, one has to build it. But there are more than ten million million arrangements, and one cannot build a way for each of them.

Begin with something small.

:::piece small
:::

Two things can be tried by hand here. In a frame with *four* places the three tiles can only follow one another round. So with the hole at home there are three orders and not six: the order with which one began, and two others. And in the frame with six places it looks as if one could always reach the goal, unless somebody lifts two tiles and swaps them.

For the four places everything is clear. If the hole goes once round, each tile moves one place on, over the hole's place. The three tiles have made a *round of three*. A round of three is two swaps, and three tiles have exactly three even arrangements: nothing, the round, and the round backwards. *So in the smallest frame everything that is not forbidden is possible.*

A large frame is made of such small squares. Let us forget the hole for a moment and look at rounds of three alone.

## Rounds that hang together

:::law Rounds that hang together
On finitely many places lie different things. Some rounds of three places are allowed, forwards and backwards. Suppose that one can pass from any place to any other one through allowed rounds, going from one round to the next at a place that lies in both. Then every even arrangement can be reached.
:::

The rounds may overlap a lot or a little, and there may be few of them. For $15$ places seven rounds are enough. The proof lets a set of places grow. Call a set $A$ of at least three places *free* if every even arrangement of the things on $A$ can be made while all things outside $A$ stay. The three places of an allowed round are free.

:::try growtwo
Let $A$ be free, and let $(a\,b\,p)$ be an allowed round with $a$ and $b$ in $A$ and $p$ not in $A$. It takes the thing on $a$ to $b$, that on $b$ to $p$ and that on $p$ to $a$. Show that $A$ together with $p$ is free.
+++ A hint
First get all rounds $(a^\prime\,b^\prime\,p)$ with $a^\prime, b^\prime$ in $A$. For this bring the things on $a^\prime$ and $b^\prime$ to $a$ and $b$, do the round, and bring everything back.
+++ Another hint
Bringing them there must be an *even* arrangement of $A$. What do you do if it is odd? And why are all rounds of three enough for all even arrangements?
+++ Ours
Let $a^\prime, b^\prime$ be two places of $A$. There is an arrangement of $A$ that brings the thing on $a^\prime$ to $a$ and the thing on $b^\prime$ to $b$. If it is odd, swap the things on $a$ and $b$ at the end. Then it is even, and the two things have come to $a$ and $b$ in one order or the other. Since $A$ is free, this can be done. Now do the round $(a\,b\,p)$, and then undo the first step. The result is a round of $a^\prime, b^\prime, p$, in one direction. Done twice it is the round in the other direction.

So all rounds of three places in $A$ and $p$ can be done: those without $p$ because $A$ is free, those with $p$ by what we have just seen.

And rounds of three make every even arrangement. For an even arrangement is a sequence of pairs of swaps. If the two swaps of a pair have both places in common, the pair does nothing. If they have one in common, it is a round of three. If they have none, say $a, b$ and $c, d$, put the swap of $b, c$ twice between them. This changes nothing, and now one has two pairs, each with a place in common, so two rounds.
:::

:::try growone
Now let $A$ be free, and let $(a\,p\,q)$ be an allowed round of which only $a$ is in $A$. Show that $A$ together with $p$ and $q$ is free.
+++ A hint
Take another place $a^\prime$ of $A$, and get the round $(a^\prime\,p\,q)$. What do you get if you do one of the two rounds forwards and then the other one backwards?
+++ Ours
Let $a^\prime$ be another place of $A$. As above there is an even arrangement of $A$ that takes the thing on $a^\prime$ to $a$: go round with $a^\prime$, $a$ and a third place of $A$. So one also gets the round $(a^\prime\,p\,q)$.

First do $(a\,p\,q)$ forwards, then $(a^\prime\,p\,q)$ backwards. The thing on $a$ goes to $p$ and then to $a^\prime$. The one on $p$ goes to $q$ and back to $p$. The one on $q$ goes to $a$ and stays. The one on $a^\prime$ stays first, and then goes to $q$. So this is the round $(a\,a^\prime\,q)$. It has two places in $A$. By the last task $A$ with $q$ is free. Now the round $(a\,p\,q)$ has two places in this larger set, so we can add $p$ as well.
:::

*Proof of the law.* Take an allowed round. Its three places are a free set. As long as the free set is not everything, some allowed round has a place in it and a place outside, because one can pass from any place to any other one. This round has one or two places in the free set, and by the two tasks the set can grow. There are only finitely many places. $\square$

A round of three is even, and so is everything that is made of such rounds. So we have found *exactly* the even arrangements.

## The hole comes back into play

:::try grow
Now let a figure be made of small squares, one after the other, each of which shares an edge with one that is already there. Every rectangular frame with at least two rows and two columns is of this kind. Put the hole on a place of the figure. Show that every even arrangement of the tiles on the other places can be reached, with the hole at home.
+++ A hint
It does not matter where in the figure the hole is at home. Why?
+++ Another hint
Suppose that it is true for a figure $R$, and add the square $Q$. Put the hole on one end of the common edge. What does a round in $Q$ do?
+++ Ours
*The home does not matter.* Suppose that it is true for the hole on $u$. If it is at home on $v$, walk with it to $u$, do there what is to be done, and walk back the same way. What the walk has done is undone. An even arrangement for the home $v$ becomes an even one for the home $u$, and every one occurs.

*One square.* This is the frame with four places.

*One more square.* Let it be true for $R$, and let $Q$ share the edge between $u$ and $w$ with $R$. Put the hole on $u$. Then the other places of $R$ are a free set, or $R$ is not larger than a square and they are three places on which the round is allowed, which is free as well. A round of the hole in $Q$ is a round of three on the other corners of $Q$. One of them is $w$, and this place is in $R$. So either all three are in $R$ already, or the free set grows by one of the two tasks.
:::

:::law Frames
In a frame with at least two rows and two columns let the hole begin and end at the same place. Then exactly the even arrangements of the tiles can be reached. These are half of all.
:::

So for the game with fifteen tiles the matter is settled completely. Of $16!$ positions one can reach half, $10\,461\,394\,944\,000$. *If the law of even and odd does not forbid it, there is a way.* The three tiles $13, 14, 15$ can be moved round. This is the third position on the list, about which we could say nothing before.

:::try nothingelse
Somebody says: "I have found a new quantity that no slide changes. It is a complicated sum in which the numbers on the tiles are multiplied by those of their neighbours." You need not look at the formula. What can you say about the quantity, for positions with the hole in its corner?
+++ Ours
It can have at most two values. All even arrangements can be reached from the ordered one, so the quantity is the same for all of them. All odd ones can be reached from one another, since two odd ones differ by an even arrangement, so it is the same for all of these. So the new quantity knows at most whether the arrangement is even or odd, and perhaps not even that.
:::

Here one sees the two halves of the work. *To show that there is no way, find what is kept. To show that nothing else is kept, build ways.* The one half is often a line, the other one a construction. Only both together are an answer.

:::answer 1
You have now seen one game settled completely, and one in which the sums are not enough. **How can one prove that there is no way?** What has to be found, and when may one stop looking?
:::

# Lines between places
@ Which nets let everything through?

The frame is only one arrangement of places. Take any finite net: *places*, some of which are joined by *lines*. On all places but one lies a tile, and a tile may slide along a line into the hole. Every two places shall be connected by a way along lines.

A ring of six places with five tiles is the poorest case. The tiles can only follow one another, like people in a circle. With the hole at home there are $5$ orders, out of $120$.

:::piece ringnet
:::

*Now draw one more line.* Does it matter which one? Press two places to join them.

It does, and in a way that one hardly expects. If the line cuts off a triangle, all $120$ orders can be reached. If it goes straight across, only $60$. And one more line can turn $60$ into $120$ again.

:::try even
Explain the difference between $60$ and $120$, as far as it is a "no". For which nets does the argument with the chessboard work?
+++ Ours
It works if the places can be painted with two colours so that every line joins two different ones. Then the hole changes its colour with each slide, comes home after an even number of slides, and only even arrangements are possible. The ring of six can be painted like this. A line straight across joins a white place and a black one, and so nothing is spoiled. A line that cuts off a triangle joins two places of the same colour.

And if the net cannot be painted in this way, it contains a ring with an odd number of places. (Paint each place by whether the shortest way to it from a fixed place is even or odd. If a line joins two places of the same colour, the line and the two shortest ways contain an odd ring.) Then the hole can walk to that ring, go round it once and walk back. This is an odd number of slides, so an odd arrangement has been reached.
:::

## A gate

There is another obstacle, and it can be seen without any calculation.

:::try gate
Two triangles have one corner in common and are otherwise separate. So there are five places and four tiles. The net has rings with three places. How many of the $24$ orders can be reached, with the hole on the common corner?
+++ A hint
The hole goes into the left triangle. What has to happen before it can go into the right one? Which tile is on the common corner then?
+++ Ours
The hole goes into the left triangle, and a tile from the left moves to the common corner. As long as the hole is on the left, it can come back to the common corner only by exchanging with the tile there, which then goes to the left. So with the hole on the common corner there are always the same two tiles on the left and the same two on the right. A round on the left swaps the two left ones, and a round on the right the two right ones. So one reaches $4$ of the $24$ orders.
:::

A place without which the net falls apart is a *gate*. Whenever the hole stands on the gate, each side has the same tiles as before. So let us look only at nets that have no gate and are not a single ring. *Is even and odd then the only obstacle?*

## Undone in the wrong order

In the frames it was easy to get a round of three, since the small squares have only three tiles when the hole stands in one corner. But let two rings of six places have one line in common. Then each round moves five tiles. How can one move only three?

:::piece rounds
:::

:::try wrong
You have only four buttons: a round on the left, a round on the right, and the same two backwards. Find a way to move only three tiles in all. Then find out why it works.
+++ A hint
A round to the left, then one to the right. How does one undo this correctly? What happens if one does it wrong?
+++ Another hint
The hole is on the upper end of the common line. Which place belongs to both rounds? Which tiles can notice anything at all?
+++ Ours
Do left, right, left backwards, right backwards. If the two rounds had nothing to do with each other, this would undo everything. But both move the tile on the lower end $y$ of the common line.

Take a tile on the left ring that is neither on $y$ nor on the place $l$ from which the left round leads to $y$. The left round moves it, but not to $y$. The right round does not touch it. Left backwards brings it home, and right backwards does not touch it there. In the same way every tile on the right ring comes home if it is neither on $y$ nor on the place $r$ from which the right round leads to $y$.

So only the tiles on $y$, $l$ and $r$ can have moved. Follow them. The one on $l$ goes to $y$, then with the right round further on the right ring, does not notice the left round backwards, and comes to $y$ with the last one. The one on $r$ goes to $y$ with the right round and to $l$ with the left round backwards. The one from $y$ goes on in the left ring, back to $y$, and to $r$. So it is a round of three: from $y$ to $r$, from $r$ to $l$, from $l$ to $y$.
:::

If one repeats this trick in other places, it gives rounds of three that hang together, and then we have a law for this.

:::try tworings
Two rings have exactly one line in common, with its two ends, and the hole is on one of the ends. Show that every even arrangement can be reached.
+++ A hint
Do the left round $i$ times backwards, then the round of three, then the left round $i$ times forwards. Which three places have now been moved round?
+++ Ours
Let the left round take the thing on $l$ to $y$, from there to $y_1$, then to $y_2$ and so on. Do left backwards $i$ times, then the round of $l, y, r$, then left forwards $i$ times. This is a round of three too, on the places to which $l, y, r$ are carried by $i$ left rounds. The place $r$ is not on the left ring and stays. So we get rounds on $r, l, y$, on $r, y, y_1$, on $r, y_1, y_2$, and so on through the whole left ring. In the same way there are rounds on $l, r, y$, on $l$ and any two neighbours on the right ring.

All these rounds hang together: those on the left share $r$, those on the right share $l$, and one round belongs to both. Every place other than that of the hole occurs. By the law on rounds that hang together every even arrangement can be reached.
:::

Now let the net grow. An *ear* is a new way that begins at a place $u$ of the net, ends at another place $u^\prime$ of the net, and has only new places in between, at least one.

:::try ear
Let $H$ be a net without a gate and with at least four places, and suppose that with the hole on $u$ every even arrangement of the tiles on $H$ can be reached. Add an ear from $u$ to $u^\prime$ with the new places $e_1, \dots, e_m$. Show that this is still true for the larger net.
+++ A hint
Let the hole go along the ear to $u^\prime$ and back to $u$ through $H$, so that after $u^\prime$ it visits another place $w$ before it comes to $u$. Where do the tiles on $u^\prime$ and on $w$ go?
+++ Another hint
Take a round of three in $H$ on $u^\prime$, $w$ and a third place, and look at it "seen through" the long round: backwards, round of three, forwards. How many new places does it have?
+++ Ours
In $H$ there are two ways from $u^\prime$ to $u$ without a common place in between, because $H$ has no gate. At most one of them is a mere line. So there is a way that visits another place, and $w$ is the first one after $u^\prime$. Let $\varrho$ be the long round of the hole, along the ear to $u^\prime$ and home by this way. The tiles move against the hole. So $\varrho$ carries the thing on $w$ to $u^\prime$, the one on $u^\prime$ to $e_m$, the one on $e_m$ to $e_{m-1}$, and so on to $e_1$, and the one on $e_1$ to a place of $H$. Every other tile of $H$ stays in $H$.

Let $A$ be the set of all places of $H$ except $u$. It has at least three places and is free. Take a third place $h$ in $A$ besides $u^\prime$ and $w$. The round on $u^\prime, w, h$ is even, so it can be done. Now do $\varrho$ backwards, this round, and $\varrho$ forwards. The result is a round of the three places to which $\varrho$ carries $u^\prime, w, h$. These are $e_m$, $u^\prime$ and a place $h^\prime$ of $A$. Two of them are in $A$. So $A$ with $e_m$ is free.

Do the same with this new round. It becomes a round on $e_{m-1}$, $e_m$ and a place of $A$. So $e_{m-1}$ can be added, and so on to $e_1$.
:::

*So every net that arises from two rings with a common line, by adding ears, lets every even arrangement through.* New lines between old places do no harm, for they only allow more. If the net can be painted with two colours, there is nothing else. If not, everything is possible.

And which nets arise in this way? [Every net without a gate that has at least three places can be built from a ring by ears and lines](A:comb.minors.ears). It may happen, however, that no two rings have just one line in common. Then the first ear makes two places joined by *three* ways, each with a place on it, and the four rounds in the wrong order move four tiles instead of three. [With some more patience](A:comb.nets.theta) one gets a round of three there too. In 1974 Richard Wilson proved the theorem for all nets.

:::law What can be reached by sliding
Take a finite net without a gate that is not a single ring, and let it not be a certain net with seven places. With the hole at home every even arrangement of the tiles can be reached. If two colours are enough for the net, no odd one can be reached, and otherwise every one can. [Proof](A:comb.nets.wilson)
:::

:::read R:dev.comb.nets.wilson.undo-in-the-wrong-order | How can one move only three tiles?
There you see what happens if the rings have more than a line in common.
:::

A certain net with seven places? One would expect that such an exception is an accident, some smallest case for which there is not enough room. It is not.

:::found
- Three obstacles: a single ring, a gate, and two colours
- Two large rounds, undone in the wrong order, move only three tiles
- A net that grows by ears stays as free as it was
- Every net but one is settled by even and odd, if it has no gate and is no ring
:::

# The net that refuses
@ What can be kept that is not a sum?

Seven places. Two of them, $x$ and $y$, are joined by three ways, with one place on the first and two on each of the others. In the drawing $x$ is at the top and $y$ at the bottom, the first way is in the middle, the second on the left and the third on the right. The hole is on $x$.

:::piece seven
:::

*Bring any three tiles to any three places that you like, and the hole home.* It can be done. Now look at the other three.

A search that goes through everything finds $120$ orders with the hole at home, out of $720$. The net has no gate, and it is no ring. The ring on the first and the second way has five places, so odd arrangements are possible, and half of the $120$ are odd. *The only sum that there is says nothing here.* All the same, five sixths of the arrangements are out of reach.

If something is kept, then it is not a sum. What else can it be?

## Names for the places

:::try clock
Let the hole go to $y$ on the third way and home on the second. It goes round a ring of six places, and five tiles move one place on. The tile on the first way stays. Give the six places names so that this *long round* has a formula that is as simple as possible.
+++ A hint
Five tiles in a circle are a clock with five hours. And what is the sixth place, which does not notice when the clock goes on?
+++ Ours
Number the five places $0, 1, 2, 3, 4$ in the order in which the tiles move, and calculate with remainders on division by $5$. Then the long round is $z \mapsto z + 1$. The sixth place needs a name for something to which one can add $1$ without changing it. The usual name for this is $\infty$.

We begin so that $0$ and $1$ are the two places on the second way, with $0$ beside $x$, then $y$ is $2$, and $3$ and $4$ are on the third way, with $4$ beside $x$.
:::

Now the *short round*: the hole goes to $y$ on the first way and home on the second. The tile on $\infty$ comes to $0$, the one on $0$ to $1$, the one on $1$ to $2$ and the one on $2$ to $\infty$. The tiles on $3$ and $4$ stay. Is there a formula for this?

:::try short
The place $2$ goes to $\infty$, and $\infty$ goes to $0$. Which fractions do this? Find one that also takes $0$ to $1$. Then test it on the places that you have not used.
+++ A hint
Try $z \mapsto \frac{k}{z - 2}$. Remember that one can divide by every remainder except $0$: for example $\frac12 = 3$, since $2 \cdot 3 = 6 = 1$.
+++ Ours
From $\frac{k}{0 - 2} = 1$ we get $k = -2 = 3$. So the formula must be $z \mapsto \frac{3}{z - 2}$, and nothing can be adjusted any more. Three places are left:
$$\frac3{1 - 2} = -3 = 2, \qquad \frac3{3 - 2} = 3, \qquad \frac3{4 - 2} = 3 \cdot 3 = 4 .$$
So $1$ goes to $2$, and $3$ and $4$ stay. It fits three times, and three times it could have failed.
:::

Both rounds are fractions $z \mapsto \frac{\alpha z + \beta}{\gamma z + \delta}$ with $\alpha\delta \ne \beta\gamma$. If one puts such a fraction into another, one gets such a fraction again, and one can also go backwards. Each walk of the hole from $x$ to $x$ is made of rounds on two of the three ways, and the round on the first and the third way is a combination of the two others. So *whatever the hole does, when it is home again, the tiles have moved by a fraction.* This is what the net demands, and it is a rule and not a number.

:::try threefix
Show that a fraction that leaves three of the six places where they are leaves all of them. What follows for a swap of two tiles, and for a round of three?
+++ A hint
When is $\frac{\alpha z + \beta}{\gamma z + \delta} = z$? What kind of equation is this?
+++ Ours
*If $\infty$ stays*, then $\gamma = 0$, and the fraction is $z \mapsto \alpha z + \beta$ after dividing by $\delta$. If two different remainders stay, then $(\alpha - 1)z + \beta = 0$ has two solutions. So $\alpha = 1$ and $\beta = 0$.

*If three remainders stay*, they satisfy $\gamma z^2 + (\delta - \alpha)z - \beta = 0$. An equation of degree two or less has at most two solutions among the remainders of a prime, unless all its coefficients are $0$. So $\gamma = 0$, $\beta = 0$ and $\alpha = \delta$, and the fraction is $z$.

A swap of two tiles would leave four places as they are, and a round of three would leave three. So neither can be done. *This net can swap no two tiles, although it can do odd arrangements.*
:::

:::try count
So there are at most as many fractions as there are ways to say where three places go. How many is that? Show that the hole can do all of them.
+++ A hint
With the short round and long rounds one can bring the tile on $\infty$ to each place. What can still be moved while this tile stays?
+++ Ours
Two different fractions cannot agree in three places: going there with one and back with the other would leave three places as they are, so all. So a fraction is determined by the goals of $\infty$, $3$ and $4$, and there are at most $6 \cdot 5 \cdot 4 = 120$.

*All of them.* The short round takes $\infty$ to $0$, and long rounds take it on to any hour. So the thing on $\infty$ can come to any of the six places, and backwards from any place to $\infty$. While it stays there, long rounds take the thing on any hour to any other hour.

So any two things can be brought to $\infty$ and $3$: first the one to $\infty$, then the other one by long rounds to $3$. As every walk can be gone backwards, any two things can be brought to any two places. Now let three things be given. Bring the first two to $3$ and $4$. The third one is then on $\infty$, $0$, $1$ or $2$, and short rounds bring it to $\infty$ and leave the first two where they are. Going backwards from there, one can bring three things from any three places to any other three.
:::

So we know now where the $120$ comes from: $6 \cdot 5 \cdot 4$. Three tiles are free. Then the others have no choice.

## A number for four

What does one say to somebody who shows a position and asks whether it can be reached? "Look for a fraction" is an answer, but a number would be better. For three tiles there is no number that is kept, since three tiles can go anywhere. For *four* there is one:
$$[z_1, z_2, z_3, z_4] = \frac{(z_4 - z_2)(z_3 - z_1)}{(z_4 - z_1)(z_3 - z_2)} .$$
If one of the four is $\infty$, leave out the two factors in which it occurs. It is called the *cross-ratio*, and it says where the fourth place comes to if a fraction takes the first three to $\infty$, $0$ and $1$.

:::try cross
Show that for four tiles the cross-ratio of their places is the same before and after, for every walk that brings the hole home. Then use it: the tiles on $0$ and $1$ are swapped. Which four tiles show that this cannot be reached?
+++ A hint
There is exactly one fraction that takes $z_1, z_2, z_3$ to $\infty, 0, 1$. Suppose the four places are carried on by a fraction $f$. Which fraction does it for the new places?
+++ Ours
As a function of $z_4$, the formula is a fraction that takes $z_1$ to $\infty$, $z_2$ to $0$ and $z_3$ to $1$. Call it $c$. It is the only one, since a fraction is determined by three places. If a walk moves the tiles by $f$, then going back with $f$ and then using $c$ takes $f(z_1), f(z_2), f(z_3)$ to $\infty, 0, 1$. So it is the fraction that belongs to the new places. It takes $f(z_4)$ to $c(z_4)$, the same number as before.

Take the tiles on $\infty, 0, 1, 2$. Their cross-ratio is $\frac{2 - 0}{1 - 0} = 2$. After the swap they lie on $\infty, 1, 0, 2$, and it is $\frac{2 - 1}{0 - 1} = -1 = 4$. So the position is out of reach.
:::

On a photograph of a straight road the distances are wrong, and so are the ratios of distances. But [the cross-ratio of four points is right](A:geo.infinity.cross-ratio). It is strange to meet it here, on seven places with six tiles.

:::law The net with seven places
Name the places as above. With the hole on $x$ at the beginning and at the end, exactly those arrangements can be reached that come from a fraction $z \mapsto \frac{\alpha z + \beta}{\gamma z + \delta}$ with $\alpha\delta \ne \beta\gamma$, calculated modulo $5$. There are $120$ of them. The cross-ratio of any four tiles is kept.
:::

## What there always is

Let us step back. Whatever the game, one can put all positions that can be reached from each other into one *class*, as long as every move can be undone. For the net with seven places the $720$ orders fall into six classes with $120$ each. Then "in which class is this position?" is a quantity that no move changes, and it is complete. Two positions have the same class exactly if there is a way.

So there is *always* something that is kept and that answers every question. But it is worth nothing if one can find the class only by searching. *What we look for is a kept quantity that can be computed from the position alone, without a walk.* The rings of arrows are one, the sixteen patterns are, and so is the cross-ratio. How strong it is one learns by building ways.

:::try sixclasses
Lift the tiles on two places of this net and swap them, in any position with the hole on $x$. This moves the position to another class. Show that this swap of two places carries each class as a whole to one class, if the swap is said in terms of the *tiles* ("the tiles $A$ and $B$ change places"). Why does no class stay where it is?
+++ A hint
A walk does not read what is written on the tiles.
+++ Ours
Let two positions be in one class, so that a walk leads from one to the other. Now exchange the names of $A$ and $B$ on the tiles. The same walk leads from the changed first position to the changed second one, because walks do not read names. So all positions of a class come to one class.

If a class stayed where it is, then from a position in it one could reach the position in which only $A$ and $B$ are swapped. That is impossible.
:::

So a swap of two of the *six tiles* moves all of the *six classes*. It puts them into three pairs. In this way every rearrangement of the six tiles becomes a rearrangement of the six classes, and it turns out that [different ones give different ones](A:grp.linear.s6-outer-automorphism-from-pgl2-f5). So six things have a second set of six things attached to them, on which they act in quite another way. [For no other number is there anything like this](A:grp.permutations.outer-automorphism-of-s6). The exception in the theorem on nets is the shadow of an exception in the world of permutations.

:::answer 2
A sum, a rule, a number for four tiles. **How can one prove that there is no way?** What does your answer say now about what may be kept, and about what a kept quantity is good for?
:::

# Fifths
@ What if the moves cannot be counted?

So far there was a list of moves. One could take each of them in turn and ask what it does. But many ways in mathematics have no steps. A thread is pulled over a table, a surface is bent, a map is changed little by little. What can one ask of a move if there is no smallest move?

Here a point runs once round the circle on the left. For each place $z$ of the point there is a place $F(z)$ of a second point on the right, which depends continuously on $z$. You draw the way of the second point, but only for the first fifth. The rest is prescribed by a rule: *if $z$ is turned by a fifth of a full turn, then $F(z)$ is turned by a fifth too.*

:::piece fifths
:::

*Make the second point go round exactly twice in all.* It may hesitate, turn back and hurry. Try also zero times, and minus once.

We write points of the plane as complex numbers. Let $\zeta$ be the number of length $1$ whose angle is a fifth of a full turn. To multiply by $\zeta$ is to turn by a fifth. So the rule is
$$F(\zeta z) = \zeta F(z) .$$
The number of rounds of $F$, counted negatively if they go backwards, is called its *degree*. For $F(z) = z$ it is $1$. For $F(z) = z^6$ it is $6$, and the rule holds, since $\zeta^6 = \zeta$.

:::try fifth
Show that the degree leaves the remainder $1$ on division by $5$, whatever one draws.
+++ A hint
In the first fifth of the time the second point comes from $F(z)$ to $\zeta F(z)$. How much can its angle have grown?
+++ Another hint
Let $f(t)$ be the angle of the second point at the time $t$, counted in full turns and followed without jumps. Compare $f(t + \frac15)$ with $f(t) + \frac15$.
+++ Ours
Let $t$ run from $0$ to $1$ while $z$ runs once round, and let $f(t)$ be the angle of $F(z)$ in full turns, [followed without jumps](A:top.loops.path-lifting). By the rule, $f(t + \frac15)$ and $f(t) + \frac15$ are angles of the same direction. So their difference is a whole number. It depends continuously on $t$, so it does not change. Call it $m$. In each fifth of the time the angle grows by $\frac15 + m$, and in the whole time by $1 + 5m$.
:::

Compare this with the tiles. There the number of slides was not determined, only its remainder modulo $2$. Here the number of rounds is not determined, only its remainder modulo $5$. *The symmetry has decided modulo what one has to calculate*, as the jumps of the pegs did.

And again the remainder says no, without knowing anything about the way. There is no map that follows the rule and goes round twice.

:::law Symmetric maps of the circle
Let $p$ be a positive whole number, $\zeta$ a $p$-th of a full turn and $k$ a whole number. If $F$ is a continuous map of the circle to itself with $F(\zeta z) = \zeta^k F(z)$ for all $z$, then its degree leaves the same remainder as $k$ on division by $p$.
:::

The proof is the same: in each $p$-th part of the time the angle grows by $\frac kp + m$, with the same whole number $m$, and in all by $k + pm$.

## A reason that needs no angle

This was easy, because on a circle one can follow an angle. On a sphere one cannot. So let us look for a second reason. Take two maps with the same rule, for example $z$ with the degree $1$ and $z^6$ with the degree $6$, and go slowly from the one to the other:
$$H_s(z) = (1 - s)\,z + s\,z^6, \qquad 0 \le s \le 1 .$$
As long as $H_s(z)$ is not $0$ for any $z$ on the circle, it has a direction, and the number of rounds about the point $0$ cannot jump. But it must come from $1$ to $6$.

:::piece zeros
:::

:::try zeros
At which $s$ does the number of rounds change? Find all zeros of $H_s$ in the plane, and explain the difference between $1$ and $6$ without following an angle.
+++ A hint
Take out the factor $z$.
+++ Ours
We have $H_s(z) = z\,((1 - s) + s z^5)$. So $0$ is a zero, and for $s > 0$ the others are the solutions of $z^5 = -\frac{1 - s}s$. These are five points at equal distances on a circle about $0$. For small $s$ this circle is large, and it shrinks when $s$ grows. For $s = \frac12$ it is the circle on which $z$ runs, and there all five zeros pass at the same moment. Each zero that comes in adds one round. So the number jumps from $1$ to $6$.

That there are five of them is no accident of the formula. All $H_s$ follow the rule $H_s(\zeta z) = \zeta H_s(z)$. *If $z$ is a zero, then so is $\zeta z$.* The zeros come in fives.
:::

This reason can be used where there is no angle. Let $F_0$ and $F_1$ be any two maps with the same rule. Take a ring with $F_0$ on its inner border and $F_1$ on its outer one. In between let $H$ take any values in the plane, zeros included, if only it is continuous and follows the rule. The difference of the two degrees is the number of zeros between them, each counted with its sign and as often as it should be.

:::try walls
Divide the ring by five straight walls from the inner to the outer border into five rooms, so that a turn by a fifth takes each room to the next. We should like to say: the zeros in the five rooms are the same, so their number is a multiple of $5$. But a zero could lie on a wall. How can $H$ be chosen from the start so that this does not happen?
+++ A hint
Only the values on the two borders are given. Begin with one wall.
+++ Ours
Choose one wall. At its two ends the values are given, and they are not $0$. In the plane without the point $0$ any two points can be joined by a way. Let $H$ run along such a way on this wall. On the other four walls the rule now prescribes $H$, and there are no zeros there either. Then fill one room, in any continuous way that fits its border. Zeros in the inside are allowed. Copy it into the four others by the rule.

So all zeros lie inside the rooms, and in each room there are equally many, with the same signs. The difference of the degrees is five times the number for one room.
:::

First the walls, without zeros. Then one room, as it comes. Then copy. This plan works in every dimension in which a wall can go out of the way of a point.

## On a sphere in four dimensions

Take all pairs $(z, w)$ of complex numbers with $|z|^2 + |w|^2 = 1$. These are four real coordinates with one condition, so the pairs form a sphere of three dimensions, $S^3$. Let $p$ be a positive whole number and $\zeta$ a $p$-th of a full turn, and let $q$ have no common divisor with $p$ greater than $1$. Turn both numbers at once, the second one $q$ times as fast:
$$g(z, w) = (\zeta z, \zeta^q w) .$$

A continuous map $F$ of $S^3$ to itself has a degree as well. For a map with enough smoothness it is the number of points that are sent to a given one, counted with signs. We need [four facts about it](A:top.degree.sphere). It does not change if the map is deformed. If one map is done after another, the degrees are multiplied. If the map can be undone by a continuous map, the degree is $1$ or $-1$. And a turn such as $g$ has the degree $1$.

:::law Symmetric maps of the sphere
Let $F_0$ and $F_1$ be continuous maps of $S^3$ to itself with $F_0 g = h F_0$ and $F_1 g = h F_1$, with the same turn $h(z, w) = (\zeta^a z, \zeta^b w)$ for some whole numbers $a, b$. Then their degrees leave the same remainder on division by $p$.
:::

[The proof](A:top.lens.equivariant) follows the plan. The ring becomes a thick shell in four dimensions, and it is divided into $p$ rooms by the angle of $z$. A wall has three dimensions now. To fill it without a zero, one begins with segments, goes on to discs and ends with the wall itself. Each time the border is given, and one has to fill the inside without touching the point $0$. In four dimensions there is room for this, as long as what one fills has at most three. The rooms themselves have four, and there the zeros remain, in packets of $p$.

:::try powers
The law compares two maps. So a single example with a known degree is worth a lot. Let $k$ and $m$ be positive whole numbers. Send $(z, w)$ to $(z^k, w^m)$, divided by its length. What does this map $E$ do with the turn $g$? What is its degree?
+++ A hint
For the degree count the solutions of $z^k = \varepsilon$, $w^m = \varepsilon$ with a small positive $\varepsilon$.
+++ Ours
We have $(\zeta z)^k = \zeta^k z^k$ and $(\zeta^q w)^m = \zeta^{qm} w^m$. So $E(g(z, w))$ is $E(z, w)$ after the turn $(\zeta^k, \zeta^{qm})$.

The first equation has $k$ solutions and the second one $m$. This gives $km$ pairs. All count with the same sign, since taking a power keeps the sense of rotation near each point other than $0$. So the degree is $km$. (Instead of a point on the sphere we have taken one near the centre of the ball. This is allowed, because the map with powers has no zero on the sphere.)
:::

:::try odd
Let $F$ be a continuous map of $S^3$ to itself that sends opposite points to opposite points, $F(-x) = -F(x)$. Show that every point of the sphere is a value of $F$.
+++ A hint
Which $p$ and $q$ is this? You know a very simple map with this symmetry.
+++ Ours
Take $p = 2$ and $q = 1$. Then $\zeta = -1$ and $g(x) = -x$, and $h$ is the same turn. The map $x \mapsto x$ has this symmetry too, and its degree is $1$. So the degree of $F$ is odd. If $F$ missed a point, no point would be sent there, and the degree would be $0$. But $0$ is not odd.
:::

Here the "no" has become a "yes": because a number cannot be $0$, something must be there. But the source is the same, a number of which one knows only the remainder.

:::found
- A symmetric map of the circle has a degree that is known modulo $p$
- Between two symmetric maps the zeros come in packets of $p$
- First the walls, then one room, then copy
- The same is true on the sphere $S^3$, and the map with powers $k$ and $m$ is an example with the degree $km$
:::

# The same loops
@ How can one refute a map that one has never seen?

Take the sphere $S^3$ with the turn $g(z, w) = (\zeta z, \zeta^q w)$. After $p$ steps each point is back, and not before. So the points form groups of $p$, the *orbits*. Now let each orbit count as a single point. What one gets is a new space, the *lens space* $L(p, q)$. Heinrich Tietze described these spaces in 1908.

Near each of its points $L(p, q)$ looks like ordinary space, because the points of an orbit are far apart. It is finite and has no edge. And it depends on two numbers. Take $p = 5$. With $q = 1$ both coordinates turn equally fast. With $q = 2$ the second one turns twice as fast. *Is $L(5, 1)$ the same space as $L(5, 2)$?*

"The same" means that there is a map from the one to the other that is continuous and can be undone by a continuous map. Now the question has the form that we know. The first space is given, the second is given, and somebody claims that there is a way from one to the other. If we find none, that proves nothing.

## What one can do

:::try same
Show that $L(p, q)$ is the same space as $L(p, -q)$, and the same as $L(p, r)$ if $qr$ leaves the remainder $1$ on division by $p$.
+++ A hint
It is enough to find a map of the sphere that carries the orbits of one turn to the orbits of the other.
+++ Another hint
For the second one exchange $z$ and $w$. The orbits of $g$ are also the orbits of $g^r$.
+++ Ours
A map of the sphere that is continuous, can be undone continuously, and carries orbits exactly to orbits gives such a map of the spaces.

*Minus.* Send $(z, w)$ to $(z, \overline w)$. Then $(\zeta z, \zeta^q w)$ goes to $(\zeta z, \zeta^{-q}\overline w)$. So the orbits for $q$ become the orbits for $-q$.

*Exchange.* As $r$ has no common divisor with $p$, the powers of $g^r$ are the same maps as the powers of $g$. So $g$ and $g^r$ have the same orbits, and $g^r(z, w) = (\zeta^r z, \zeta^{qr} w) = (\zeta^r z, \zeta w)$. Send $(z, w)$ to $(w, z)$. The turn becomes $(\zeta z, \zeta^r w)$, which belongs to $L(p, r)$.
:::

For $p = 5$ this joins $2$ with $-2 = 3$ and $1$ with $-1 = 4$. It does not join $1$ with $2$.

What could be kept by every map? The best known thing is what loops do. Follow a loop in $L(p, q)$ on the sphere above it. It begins at a point $x$ and ends at a point of the same orbit, so at $g^j x$. Loops with the same $j$ modulo $p$ can be deformed into each other, since on $S^3$ every loop can be drawn together to a point. So there are [$p$ kinds of loops](A:top.lens.group), and one after another they are added like remainders modulo $p$. This is kept, and it shows that $p$ must be the same. *But of $q$ the loops know nothing.* In $L(5, 1)$ and in $L(5, 2)$ there are five kinds of loops, with the same addition.

So the kept quantity that everybody tries first is silent. What now?

## Up to the sphere

Suppose that somebody has a map $f$ from $L(p, q)$ to $L(p, q^\prime)$ that is continuous and can be undone. We do not know it. But on the sphere we can calculate, and [the map can be carried up](A:top.coverings.criterion): there is a continuous map $F$ of $S^3$ to itself that sends each point over $x$ to a point over $f(x)$. One chooses the value at one point and lets it move along. One can never come back with a different value, because every loop on $S^3$ can be drawn together.

Let $g$ be the turn for $q$ and $g^\prime$ the turn for $q^\prime$.

:::try lift
What do we know about $F$? Compare $F(gx)$ with $F(x)$. And what is the degree of $F$?
+++ A hint
The points $x$ and $gx$ lie over the same point. So $F(x)$ and $F(gx)$ do as well.
+++ Another hint
Carry up the map that undoes $f$ too. What lies over the map that moves nothing?
+++ Ours
Since $gx$ and $x$ lie over the same point, $F(gx)$ and $F(x)$ lie in one orbit of $g^\prime$. So $F(gx) = g^{\prime k}F(x)$ for some $k$. If $x$ moves a little, $k$ cannot jump, because the points of an orbit keep their distance. So the same $k$ is right everywhere: $Fg = g^{\prime k}F$. We may take $k$ positive, as $g^\prime$ done $p$ times is nothing.

Let $F^\prime$ lie over the map that undoes $f$. Then $F^\prime$ after $F$ sends each point to a point of its own orbit, and it is continuous, so by the same argument it is a power of $g$. This has the degree $1$. So the degrees of $F$ and $F^\prime$ are whole numbers with the product $1$. *The degree of $F$ is $1$ or $-1$.*
:::

So of a map that nobody has shown us we know its degree, and we know its symmetry, except for the number $k$. And we have a law that connects the two.

:::try square
Find a map with powers, $(z, w) \mapsto (z^k, w^m)$ divided by its length, that has the same symmetry as $F$. What does the law on symmetric maps say?
+++ A hint
The second coordinate must be turned by $\zeta^{q^\prime k}$ if $w$ is turned by $\zeta^q$. What is the condition on $m$?
+++ Ours
We need $\zeta^{qm} = \zeta^{q^\prime k}$, so $qm \equiv q^\prime k$ modulo $p$. There is such a positive $m$, because $q$ has no common divisor with $p$. The map $E$ with the powers $k$ and $m$ then satisfies $Eg = g^{\prime k}E$, like $F$. Its degree is $km$. By the law
$$km \equiv \pm 1 \pmod p .$$
Multiply by $q$ and replace $qm$ by $q^\prime k$:
$$\pm q \equiv k \cdot qm \equiv k^2 q^\prime \pmod p .$$
:::

The unknown $k$ comes in twice, once for each coordinate. So it has become a *square*, and squares are rare.

:::law Squares
If there is a continuous map from $L(p, q)$ to $L(p, q^\prime)$ that can be undone continuously, then $q \equiv \pm k^2 q^\prime$ modulo $p$ for some whole number $k$.
:::

:::try five
Decide the question about $L(5, 1)$ and $L(5, 2)$.
+++ Ours
We should need $2 \equiv \pm k^2$ modulo $5$. The squares modulo $5$ are $0$, $1$ and $4$, and with both signs one gets $0, 1, 4$ again. So $2$ is missing. *The two spaces are different.*
:::

This was a question about spaces, and the answer hangs on the fact that $2$ is not a square modulo $5$, and neither is $-2$. James Alexander found in 1919 that these two spaces differ.

:::read R:dev.top.lens.square.same-threads | Can two spaces have the same loops and still be different?
There the same argument is used for maps that may even fold and crush.
:::

## Silence, and what is behind it

:::piece hours
:::

Each number $q$ stands for a space $L(p, q)$. The lines join numbers that we know to give the same space, by minus and by exchange. Choose a number $q$. The filled numbers are then those of the form $\pm k^2 q$. All others are excluded by the squares.

:::try seven
What do we know about $L(7, 1)$ and $L(7, 2)$? Go through both sides, the maps and the squares.
+++ Ours
*Maps.* From $1$ one comes by minus to $6$, and by exchange nowhere new, since $1 \cdot 1 = 1$ and $6 \cdot 6 = 36 \equiv 1$. So we have no map from $L(7, 1)$ to $L(7, 2)$.

*Squares.* $3^2 = 9 \equiv 2$. So the condition is satisfied with $k = 3$, and it excludes nothing. All six remainders are of the form $\pm k^2$, so for $p = 7$ it never excludes anything.

We know neither a way nor a reason against one.
:::

:::try thirteen
For $p = 13$ divide the numbers $1$ to $12$ into families by minus and exchange. Which families do the squares separate? How many different spaces are there at least, and at most?
+++ A hint
There are four families. The squares modulo $13$ are $1, 4, 9, 3, 12, 10$.
+++ Ours
From $1$ one comes only to $12$. The reciprocal of $2$ is $7$, since $14 \equiv 1$, so there is the family $2, 11, 7, 6$. The reciprocal of $3$ is $9$, which gives $3, 10, 9, 4$. And $5 \cdot 5 = 25 \equiv -1$, so the reciprocal of $5$ is $-5 = 8$, and the family is $5, 8$.

As $12 = -1$ is itself a square, the numbers $\pm k^2$ are the six squares $1, 3, 4, 9, 10, 12$. The first and the third family consist of squares, the second and the fourth do not. If $q^\prime$ is a square, so is $\pm k^2 q^\prime$, and then $q$ must be one too. So the spaces of a family of squares are different from those of the other kind. There are at least two different spaces, and at most four.
:::

We have been here before. With the pegs all sixteen sums agreed, and still there was no jump. On the net with seven places even and odd said nothing, and yet most was forbidden. *A kept quantity that agrees is no way.* One must build a way or find a finer quantity.

For the lens spaces both were done. [The answer was given in 1935 by Kurt Reidemeister](https://arxiv.org/abs/1406.3705), first for maps that are put together from linear pieces. [In 1960 E. J. Brody showed that it holds for all continuous maps](https://en.wikipedia.org/wiki/Lens_space). Minus and exchange are all there is. So $L(7, 1)$ and $L(7, 2)$ are different, and for $13$ there are four spaces. The quantity that shows it is finer than any that we have used.

And why was the square silent for $7$? Not from weakness. It asks for less than we thought. The argument with the degree does not need that $f$ can be undone exactly. It would do if going there and back could be *deformed* into the map that moves nothing. Such pairs of maps may fold and crush. And between $L(7, 1)$ and $L(7, 2)$ there is such a pair. So a quantity that deformations keep cannot tell these two apart. *It was silent because, for the moves that it really watches, there is a way.*

This is the best that can happen to a silent quantity. It tells one which moves it belongs to.

:::found
- $L(p, q)$, $L(p, -q)$ and $L(p, r)$ with $qr \equiv 1$ are the same space
- A map that nobody has seen can be carried up to the sphere, and there its degree and its symmetry are known
- $L(5, 1)$ and $L(5, 2)$ have the same loops and are different
- If a kept quantity is silent, ask for which moves there is a way after all
:::

# Your turn
@ What is kept here?

Four problems in which you have to find the quantity yourself, or to build the way.

:::try cube
**Seven tiles on a cube.** At the eight corners of a cube lie seven tiles, and one corner is empty. A tile may slide along an edge. Which orders can be reached, with the hole at home? What changes if there is one more line, across one of the faces?
+++ A hint
Can the corners be painted with two colours? And what are the small squares here?
+++ Ours
The corners can be painted with two colours so that every edge joins two different ones: colour a corner by whether the sum of its three coordinates, each $0$ or $1$, is even or odd. So with the hole at home only even arrangements are possible.

All of them are. Begin with one face and add the others one after the other, each sharing an edge with one that is there. The argument for figures made of small squares did not use that they lie in a plane. So one reaches exactly $\frac{7!}2 = 2520$ orders.

A line across a face joins two corners of the same colour and makes a triangle. If the hole walks to the triangle, goes round it and walks back, the number of slides is odd. So now there is an odd arrangement too. Together with all even ones it gives all $5040$.
:::

:::try triangle
**A triangle of pegs.** Fifteen holes form a triangle with rows of $1, 2, 3, 4$ and $5$. A peg may jump over a neighbour in any of the three directions of the lines. At the beginning only the hole at the top is empty. Where can the last peg be?
+++ A hint
Ask for the values again: $a + b + c = 0$ for three neighbours in a line, now in three directions.
+++ Another hint
Give the hole number $k$ in row $r$, both counted from $0$, the colour $r + k$ modulo $3$. How many holes of each colour are there?
+++ Ours
Colour the hole number $k$ in row $r$ by the remainder of $r + k$ on division by $3$. One step along a row changes $r + k$ by $1$, a step down to the left by $1$, and a step down to the right by $2$. So three neighbours in a line always have three different colours. Mark two of the three colours. Then each line of three has two marks, and in a jump the number of pegs on marked holes stays the same or goes down by $2$. So it stays even or stays odd.

There are five holes of each colour. So on the full board the number of marked ones is $10$. The top has the colour $0$. If the colour $0$ is marked, the number at the beginning is $9$, and otherwise $10$. At the end one peg is left, and it must be on a marked hole exactly if $0$ is one of the marked colours. This holds for each choice of two colours, so the last peg has the colour $0$. The holes with this colour are the top, the middle one in the third row, the two ends of the fourth row, and the middle one in the last row.

A search by a computer finds games for the top, for both ends of the fourth row and for the middle of the last one. For the middle hole in the third row it goes through all games and finds none. So here the sums are silent once more: they allow this place, and yet there is no way.
:::

:::piece knot
:::

:::try knot
**A knot that says modulo what.** The drawing shows a closed thread with four crossings. One may redraw it, as one can move a thread on the table: put in or take out a small loop, push one piece over another, or push a piece over a crossing. Can it become a plain ring without crossings?

Give each of the four arcs a number, where an arc runs from one dive under another piece to the next one. At each crossing shall hold: *twice the number of the upper arc is the sum of the two lower ones*. [The number of ways to do this, modulo a fixed $n$, is not changed by redrawing](A:top.knots.colouring). For which $n$ does it say something here?
+++ A hint
Every number may be changed by the same amount, so give one arc the number $0$. Its neighbour gets $t$. What do the crossings demand?
+++ Another hint
At one crossing the arc $a$ is above $b$ and $c$, at the next one $b$ is above $c$ and $d$, then $c$ above $d$ and $a$, and $d$ above $a$ and $b$.
+++ Ours
Let $a = 0$ and $b = t$. The first crossing demands $0 = b + c$, so $c = -t$. The second one demands $2b = c + d$, so $d = 3t$. The third demands $2c = d + a$, so $-2t = 3t$, which is $5t = 0$. The fourth demands $2d = a + b$, so $6t = t$, which is $5t = 0$ again.

*So the knot itself says that one must calculate modulo $5$.* There one may choose $a$ and $t$ freely, which gives $25$ ways. The plain ring has a single arc and no crossing, so it has $5$ ways. So the thread cannot become a plain ring.

Modulo $3$ the condition $5t = 0$ means $t = 0$. There are $3$ ways, as for the ring, and one learns nothing. [For the knot with three crossings](A:top.knots.trefoil) it is $3$ that speaks.
:::

:::try corners
**A twisted corner.** Somebody has taken one corner piece out of a cube puzzle with $2 \times 2 \times 2$ pieces, turned it in its place, and put it back. Everything else is in order. The six faces of the cube can be turned by quarter turns. Show that one can never get back.
+++ A hint
Each of the eight pieces has one sticker of the colours white or yellow, which belong to the top and the bottom. Give each piece a number that says how far this sticker is from the top or the bottom face.
+++ Another hint
Give the number $0$ if the sticker is on the top or on the bottom, and $1$ or $2$ if one has to turn the piece in its corner by one or two thirds clockwise, seen from outside, to get there from the position $0$. What does a quarter turn of the front face do with the sum?
+++ Ours
Let the *twist* of a piece be $0$, $1$ or $2$ as described, calculated modulo $3$. We follow the sum of the eight twists.

A quarter turn of the top or the bottom moves four pieces and leaves their stickers on the top or bottom where they were there. The other stickers of these pieces that are white or yellow go from side to side, and seen from outside each piece keeps its twist, since the whole layer turns about the upright axis. So the sum does not change.

Now turn the front by a quarter. The piece at the upper left goes to the upper right, the upper right to the lower right, and so on. If a sticker at the upper left is on top, it is on the right face after the turn. For the piece at the upper right this face comes next after the top in the clockwise sense, so the twist grows by $1$. A sticker on top at the upper right goes to the right face at the lower right. There, seen from outside, the right face comes last after the bottom in the clockwise sense, so the twist grows by $2$. For the other two places it is $1$ and $2$ again. If the sticker was not on the top or the bottom, the whole piece is turned with it, and the amounts are the same. So the four changes are $1, 2, 1, 2$, and their sum $6$ is nothing modulo $3$. For the other three side faces it is the same, since a turn of the whole cube about the upright axis takes them to the front.

At the beginning the sum is $0$. With one twisted corner it is $1$ or $2$. So there is no way back. (To turn the whole cube in the hand does not help either. It has the same effect as turning two opposite faces.)
:::

## Still open

**A game with two words.** Two words are written with the letters $x$, $y$ and their inverses $x^{-1}$, $y^{-1}$. A letter and its inverse beside each other may be put in or struck out. You may turn one word round, so that it becomes its inverse, you may write the other word behind it, and you may put a letter before it and its inverse behind it. From the two words
$$x y x\, y^{-1} x^{-1} y^{-1} \qquad\text{and}\qquad x^3 y^{-4}$$
one shall come to the two words $x$ and $y$.

Nobody has found a way, and nobody has found anything that is kept and that forbids it. James Andrews and Morton Curtis conjectured in 1965 that in such games there is always a way, if the two words, set equal to $1$, leave nothing but $1$ of the letters. [Most people who work on it now seem to expect the opposite](https://terrytao.wordpress.com/2026/09/11/sair-competition-andrew-curtis-challenge/), and in September 2026 a public competition was opened for finding ways by computer. But a search proves little here. There are four words with four letters for which a way exists, and every way has more than $10^{10000}$ steps.

**A polynomial for knots.** In 1984 Vaughan Jones found a polynomial that can be computed from a drawing of a knot and that redrawing does not change. Is there a real knot for which it is silent, one with the same polynomial as the plain ring? In June 2026 [a proof was announced that there is none](https://arxiv.org/abs/2606.22410). In December 2026 [others still called the question open](https://arxiv.org/abs/2612.22112).

**The longest way.** In a frame with $5 \times 5$ places we know exactly what can be reached. How many slides does the worst position need? [Between $152$ and $205$](https://arxiv.org/abs/2605.20243), and nobody knows the number.

:::answer 3
**How can one prove that there is no way?** Give your answer for the last time. A good one says where the kept quantity comes from, what it means if it differs, and what it means if it does not.
:::

:::ours
**Our answer.** One finds something that can be computed from a position alone and that no move changes. If it differs between here and there, there is no way, of whatever length, and one need not have looked at a single one.

It can be found by asking the moves. Give unknown values to the things, write down what each move demands, and see where these demands can be met. Often they cannot be met with ordinary numbers, but only modulo something, and the moves say modulo what: $2$ for swaps and jumps, $5$ for a map that respects a fifth of a turn or for a knot with four crossings. *A number of which one knows only the remainder is still enough for a "no".* And what is kept need not be a sum. It can be a rule, as on the net with seven places, or a number that belongs to four things together.

If the quantity agrees, one has learned nothing yet. There may be a way, and then one must build it. Best of all is to build enough ways that nothing else can be kept, as for the tiles in a frame. Or there is no way, and one needs a finer quantity. If it is silent although there seems to be no way, it may be watching other moves, for which there is one.
:::

:::found
- The law of even and odd, and that fourteen and fifteen cannot be exchanged
- How to find a kept sum, and where the last peg can be
- Rounds of three that hang together make every even arrangement
- What can be reached in frames, and in nets that grow by ears
- The net with seven places, fractions modulo $5$, and the cross-ratio
- Symmetric maps have degrees that are known modulo $p$
- $L(5, 1)$ and $L(5, 2)$ are different spaces
- What it can mean when a kept quantity is silent
:::
