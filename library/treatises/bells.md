---
title: Every order once
question: Can seven bells ring every order, and none twice?
subject: Groups
treatise: permutations
needs: >-
  You need [permutations and their circles](R:dev.grp.permutations.cycle-decomposition.eight-shuffles) and [why the cosets of a subgroup have one size](R:dev.grp.cosets.lagrange.equal-cosets). [Even and odd permutations](R:dev.grp.permutations.sign.twenty-five-exchanges) are explained again. Nothing is needed about bells.
---

A church bell is swung in a full circle, and a ringer can hold it back or hurry it only a little. So a peal of bells does not play tunes. The bells strike one after the other, each once, and that is a *row*. In the next row each bell strikes in its old place or in a place beside it.

[[ring|Let them ring]] [[hush|Stop]]

In 1677 Fabian Stedman explained the game with five men on five stools, who change places so that "they may sit sixscore times in a row, and not twice alike". Five bells have $5\cdot4\cdot3\cdot2\cdot1=120$ orders. Seven have $5040$, and to ring them takes about three hours.

The ringers do not read the rows from paper. Each follows the way of one bell, by a few rules used over and over, and a *conductor* calls out now and then that a rule changes. *Can such rules lead through every order once, and home?* For one old method on seven bells, with its two usual ways of going on, the answer was proved only in 1886. It can now be said in a few lines. But first one must see what permutations keep.

## One neighbour at a time
@ Can one walk through all orders?

[[#walk]]Four bells have $24$ orders. In the picture each is a corner, and an edge joins two orders if one comes from the other by exchanging two neighbours. **Walk through all of them, and come home.**

[[x1|First two]] [[x2|Middle two]] [[x3|Last two]] [[again|Begin again]]

*For two bells or more one can go through all orders and return, exchanging two neighbours at each step.* {walk}

*Proof.* [[#weave]]For two bells it is clear: exchange them, and exchange them again. For more, suppose that it is done for one bell fewer. Take that round of orders, and add the new bell. It moves from one end of the row to the other, one place at a time, while the others keep their order. When it has arrived, the others make their next step. Then it walks back. So each old order is met with the new bell in every place, once. The number of old orders is even if there are at least two old bells. So at the end the new bell stands where it began, and the round closes.

The picture draws this walk. For three bells it is in the first printed book on the art, in 1668, where the new bell is called the *hunt*.

## Even and odd
@ What does every exchange change?

[[#pairs]]Look at a row and count the pairs in which the larger number comes first. In the picture an arc joins each of them. Exchange two neighbours, and only their own pair is changed. So the count goes up by one or down by one.

[[#parity]]Call a row *even* or *odd* as this count is. **Each exchange of two neighbours turns even into odd and odd into even.** {parity}

That is a small thing to know, and it forbids much. Suppose that five bells ring, and at each step two pairs change places, as they do in many old rules. Then every row is even, if the first one is. Half of the orders are even. So such a rule cannot ring more than $60$ of the $120$, however cleverly it is made. {half}

With seven bells one can exchange three pairs at each step. Three is odd. So even and odd rows take turns, and nothing is forbidden so far.

## Circles
@ How does one see the parity without counting pairs?

A permutation of a finite set can be drawn with arrows, from each point to where it is sent. Every point has one arrow out and one in. So the arrows form circles, and a point that stays is a circle alone.

[[#cut]]Now let two points exchange their arrows. **If they were on one circle, it is cut in two. If they were on two circles, these are joined.** {cut} Press two points and see.

So such an exchange changes the number of circles by exactly one. It is an odd permutation too: to exchange two bells with $k$ others between them takes $2k+1$ exchanges of neighbours. With no exchange, $n$ points are $n$ circles. So we have a second way to see the parity.

*A permutation of $n$ points with $c$ circles is even exactly if $n-c$ is even.* {circles}

[[#five]]A single circle of five points is therefore even. Keep this in mind, for the whole answer rests on it.

## Rooms of one size
@ Why can one ring in blocks?

[[#hunt]]The simplest rule takes two changes in turn. On four bells, exchange both pairs, then the middle two, then both pairs, and so on. Each bell walks to the back and to the front again. After $8$ changes the bells are at home, and $16$ orders have not been heard.

Start the same rule at one of those. The changes ask only for places, and not for the bells that stand there. So one gets $8$ rows again. *Two such blocks are the same or have no row in common*, for from any row of a block the rule leads round the whole block. The $24$ orders fall into three rooms of eight. {rooms} These are [cosets](R:dev.grp.cosets.lagrange.equal-cosets), and ringers used them long before anybody spoke of groups.

So the art is to know when to leave the rule, for one change, and pass into a new room.

[[#lead]]On seven bells an old method, *Grandsire*, does it like this. A *plain lead* has $14$ changes, always the same, and each exchanges three pairs. Bell $1$, red in the picture, walks from the front to the back and to the front again. In every row its place and the parity of the row tell how far the lead has gone: it stands in each place twice, once in an even row and once in an odd one. Let the leads begin with the even rows that have bell $1$ in front. There are $360$ such rows, half of $6!$. Now take any row. The place of bell $1$ and the parity tell the number of changes since its lead began. Undo that many, and one has the first row. So *every one of the $5040$ rows is in exactly one of these $360$ leads*. {lead}

## Plain or bob
@ What is there to choose?

At the end of a lead the conductor decides. If there is silence, the lead ends plainly. If the conductor calls "Bob!", its last change but one is another. Each of the two carries the first row of a lead to the first row of the next one:

- a *plain* lead moves five of the bells round one circle of five,
- a *bob* moves six of them round two circles of three.

[[#wheel]]Here are the $360$ leads as points, each with an arrow to the lead that follows. If all are plain, they form $72$ circles of five. If all are bobs, $120$ circles of three.

Does every row still occur once if some leads are plain and others bobs? The two kinds agree in their first thirteen rows. They can differ only in the fourteenth. But the last change is the same for both, so the fourteenth row is found from the first row of the next lead, by undoing that change. If each of the $360$ first rows is reached by exactly one arrow, then the fourteenth rows are the same as before, all together, and none comes twice.

A round of all $5040$ rows has $360$ leads, and they must begin with $360$ different rows. So to ring everything with plain leads and bobs means to choose one of the two for every lead so that **all $360$ lie on one circle**.

[[allp|All plain]] [[allb|All bobs]] [[flip|Change one room]] [[seek|Search]]

[[#rooms]]One cannot choose freely. No lead may be reached twice. Suppose that $g$ is plain and leads to $h$. There is one other lead $g'$ that would come to $h$ by a bob, so $g'$ must be plain too. Go on from $g'$ in the same way. After five steps one is back at $g$, since "a plain, and a bob backwards" is once more a single circle of five. So the $360$ leads fall into $72$ *rooms* of five, and *all five in a room choose alike*. {fives}

That leaves $72$ switches, and $2^{72}$ ways to set them. No one will ever try them all. Press "Search", and watch the number of circles go down.

## Two, and never one
@ What could no search have found?

[[#even]]The search ends at two circles. It may take as long as it likes. The number under the picture is always even.

**There is no way to ring all $5040$ rows with plain leads and bobs alone.** {thompson}

*Proof.* Turn one switch. The five leads of a room send their arrows to the same five places as before, but each to the next one in the round. So the new permutation is the old one, followed by a single circle of five. That circle is even. So the parity stays, and by the count of circles, *the number of circles stays even or stays odd*. With all switches on plain there are $72$ circles, an even number. One is odd. $\square$

Every setting of the switches can be reached one by one from all plain, and so the proof has seen all $2^{72}$ of them.

W. H. Thompson proved it in 1886, by looking at cases. R. A. Rankin saw in 1948 that it has little to do with bells. *Let $x$ and $y$ be elements of a finite group, let $xy^{-1}$ have odd order, and suppose that one can go through all elements of the group once and return, each step being a multiplication on the right by $x$ or by $y$. Then $|G|/\operatorname{ord}(x)$ and $|G|/\operatorname{ord}(y)$ are odd.* {rankin} The proof is the same. A step from $g$ by $x$ and a step from $gxy^{-1}$ by $y$ would meet. So the rooms are the cosets of the subgroup that $xy^{-1}$ generates, their size is odd, and a circle of odd size is an even permutation.

## What the ringers did
@ How near can one come?

[[#near]]No lead comes back to its beginning after one step or after two, whichever they are. So each circle has at least three leads. With all $360$ leads on circles there are at least two of these, and so *none has more than $357$*. {near} The search reaches that: one circle of $357$ leads and one of three bobs. That is $4998$ rows, and $42$ are missing.

[[#single]]Then one needs a third call. A *single* follows a bob for thirteen changes, and then exchanges two pairs in place of three. So the whole lead has an odd number of odd changes, and it leads from an even row with bell $1$ in front to an odd one. After it the leads begin with odd rows.

A bob can be rung backwards. Between its $14$ rows there are $13$ changes, and these are the same when they are read from the end. Each change undoes itself. So whoever starts at the last row of a bob, and rings a bob from there, meets its $14$ rows in the opposite order. The change that joins one lead to the next undoes itself too. So a whole circle of bobs can be rung backwards.

It remains to join the two circles. In the peal drawn here the $357$th lead begins with $1467352$. As a bob it would reach $1325476$ and then go home to $1234567$. Instead call a single: in the last change only places $4$ and $5$ and places $6$ and $7$ are exchanged. That gives $1324567$, which is the last of the $42$ rows of the small circle, if that is begun at $1235476$. So ring the small circle backwards, in three leads. They end at $1235476$. There exchange the same two pairs once more, and the row is $1234567$. This is the second single, at the end of the $360$th lead. **All $5040$ rows have been rung, each once, and the bells are at home.** {holt}

[[ringend|Hear the last three leads, or stop]]

On 7 July 1751 a peal with two singles by John Holt was rung for the first time, at St Margaret's in Westminster. The Cumberland Youths' record of a later ringing of it, in 1796, says that he sat in a chair, with his manuscript in his hand, and called from it. In his peal too, by modern accounts, the singles stand at the end of the $357$th lead and of the $360$th. The peal drawn here is another one, found by the search.

Thompson's theorem explains why he needed at least two. Without singles it is impossible. With only one, the row at which the bells arrive after the last change would be odd, and rounds is even. {two}

::inquiries
