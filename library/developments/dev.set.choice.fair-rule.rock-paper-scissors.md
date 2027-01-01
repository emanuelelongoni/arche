---
id: dev.set.choice.fair-rule.rock-paper-scissors
title: If one can choose from every pair, can one choose from every three or four?
status: draft
commission: the reading "when-pairs-are-enough" of the inquiry "choice" in docs/proposals/levels
mathematics: dev.set.choice.fair-rule.rock-paper-scissors/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

Two people have tossed coins, once and for all. For every two things in the world it is now decided which one of them is to be taken. This spoon and that stone: the stone. This stone and the moon: the moon.

With these decisions, and nothing else, I must take one thing out of every set of *four* things. You must do the same with every set of *three*. No more coins. And we cannot go from set to set and point with a finger, for there are infinitely many sets, and nobody ever comes to an end with pointing. What we need is a *rule* that works for all of them at once.

:::write guess line | Who has the harder task?
Four things, or three? Say it before you try, and give a reason if you can.
:::

[When is a rule needed at all?](/read/dev.set.maps.choice.hats-in-a-line) All sets from which we choose shall have at least one element. For one such set, or for finitely many, no rule is necessary. There one takes an element from one after the other and is done. For infinitely many one needs a rule, or else an axiom, the *axiom of choice*, which says that the choices can be made all the same. If one element has been chosen from each set of a family, this is called a *choice function* of the family. The coins have given us one for the pairs. We want to know how far they reach.

## A knockout

The first idea is a tournament. Two of the things play against each other, the winner plays against the third, and so on. Whoever wins the last match is taken.

Try it with three things called rock, paper and scissors. Scissors beat paper, paper beats rock, and rock beats scissors. Let scissors and paper play first. Scissors win, and then lose against rock. So rock is taken.

:::pause
Now let rock and paper play first. And what if rock and scissors begin? Who is taken, and what is the rule behind it?
+++
Paper beats rock, and then scissors beat paper. So scissors are taken. If rock and scissors begin, rock wins and then loses against paper. *Each time the one that stays out of the first match is taken.*
:::

So in this case the knockout decides nothing. It only hands the question back: who stays out of the first match? For a single set of three somebody says it, and all is well. For infinitely many sets it has to be said infinitely often. This is a choice from every set of three, and that is exactly what we do not have.

Be careful with the names, too. "Take the rock" is no rule for all sets of three things, because there are sets without this rock, for example paper, scissors and a spoon. A rule may use everything that is there. It may not use names that somebody would first have to give.

## Six votes for four things

Let us see what *is* there. Each pair votes for one of its two members. In a set of four things there are six pairs, so there are six votes. Below, each arrow points to the thing that is taken from the pair, and in each circle stand the votes for it. Press an arrow, and it turns round. The letters are there only so that we can talk about the things. The rule does not know them.

::live choice/votes

Make the votes as even as you can. You will not succeed in giving all four the same number. *Six votes cannot be shared equally among four things.* So the votes always make a difference between them, and a rule can hold on to this difference.

Look at those that have the *most* votes. There are one, two or three of them, but not four.

- If there is one, take it.
- If there are two, they are a pair, and the coins have decided about every pair. Take that one.
- If there are three, one thing is left over. Take the one that is left over.

The last line looks unfair. The thing that is taken has fewer votes than the others, and [in fact none at all][^scores]. But nobody has asked for the best. We need *one* that the rule can point to, and here this is the loser.

[^scores]: ![types]
  The four ways in which six votes can fall, apart from the letters. In each picture the dark thing is the one that the rule takes. In the second and in the third the three others form a circle. *There are no others.* If somebody has three votes or none, leave them out. Among the other three either one has two votes, one has one and one has none, or each has one. This gives the first three pictures. Otherwise everybody has one or two votes. So two of them have two, say $A$ and $B$, and let $A$ be taken from this pair. Then $B$ gets its two votes against the others. $A$ gets one more, say against $C$, and none against $D$. This is the one vote of $D$, so $C$ is taken against $D$. This is the fourth picture.

I have a rule for all sets of four at once. No axiom is used, except that somebody has chosen from the pairs.

:::atom set.choice.pairs-to-four | From pairs to sets of four
The following is proved without the axiom of choice.

(a) If every family of sets with two elements has a choice function, then every family of sets with four elements has one.

(b) Let $k,n\ge1$. If every family of sets with $kn$ elements has a choice function, then every family of sets with $n$ elements has one.

So choosing from all pairs and choosing from all sets of four are equally hard.
:::

Part (a) is the rule that we have just found. Part (b) goes the other way. Suppose that one can choose from every set of four, and let infinitely many pairs of socks be given. From the pairs themselves we do not see how to choose, for what we have been granted speaks of four things. But we can make four things out of two.

:::pause
How?
+++
Put a red and a blue ticket on each sock, one after the other. This gives four things: this sock with red, this sock with blue, that sock with red, that sock with blue. Choose one of these four, *and forget the colour.* What remains is a sock.

In the general case the things are the pairs $(x,j)$ with $x$ in the set of $n$ elements and $j\in\lbrace1,\dots,k\rbrace$. There are $kn$ of them.
:::

::drills votes

## The round table

Now your task. Three things have three pairs and three votes. If one of them gets two votes, take it. But the votes can also fall as in the game with rock, paper and scissors, one for each. Is there a cleverer way to read them?

Seat the three at [a round table][^table], so that each is taken from the pair with its neighbour on the left. Now turn the table by one seat. Everybody has moved, and *the picture of the votes is the same as before*. Whatever can be said about rock with the help of the votes can be said about paper and about scissors too, word for word.

[^table]: ![table]
  Every arrow points to the thing that is taken. After a third of a turn each arrow lies where another one was.

A rule that does not know names gives the same answer if the picture is the same. Suppose that it takes the thing on a certain seat. After the turn the picture is unchanged, so it takes the thing on the same seat again. But another thing sits there now. And yet all votes are as they were, for each pair the same as before. So the rule has taken two different things from one and the same set with the same votes.

This deserves a name. A *vote* on a finite set chooses one element from each of its pairs. A rule that gives for each vote on $n$ things one of them, the winner, is called *fair* if it respects every renaming: if a bijection carries one vote to another, it carries the winner to the winner. A renaming that carries a vote to itself is a *symmetry* of this vote, like the turn of the table. Our rule for four things is fair, since it speaks only of the numbers of votes and of the choice from a pair.

*If some renamings carry a vote to itself, and together they leave nobody in place, there is no fair rule.* For the winner would have to stay in place under each of them.

Look for such votes yourself. Below, somebody is marked as soon as no renaming that respects all votes can move them. Find a vote in which nobody is marked.

::live choice/nobody

:::pause yes
With four things some votes have symmetries too. In the third picture of the votes above, three things form a circle that can be turned. Does our rule survive this?
+++
Yes. The turn leaves the fourth thing in place, and it is this one that the rule takes. For four things every vote has somebody who stays in place under all its symmetries. With three things there need not be anybody.
:::

For five things there is again a round table. Each is taken against the two that sit next on its left. With seven things each is taken against the three that sit next on its left, and in the same way this works for every odd number from three on.

:::pause
Now seat six at one round table, and again let each be taken against the two next on its left. Which pairs have no vote yet? Can you give them one, so that the table can still be turned by one seat?
+++
The three pairs that sit opposite each other. After half a turn such a pair sits on the same two seats again, but the two have changed places. If the one was taken before, the other would have to be taken now. But it is the same pair, and its vote is given once and for all. So whatever you decide, the table can no longer be turned by one seat.

But there is a way out. Turn by *two* seats. Number the seats round the table from $1$ to $6$, and from each pair of opposite ones take the one with the odd number. This survives the turn, and nobody stays in place.
:::

*No symmetry of a vote exchanges two things*, because something has been chosen from the pair that they form. So six things cannot move in one circle either. For if one goes half way round, opposite ones are exchanged. But they can in two circles of three. It is easiest to see with *two* tables that have three seats each. From two things at different tables take always the one at the first table. [Each table can be turned by itself][^two], and every vote stays as it was. Try it above with six things. At first everybody is marked. Turn round the arrow between A and C and the one between D and F, and all marks are gone.

[^two]: ![two]
  The arrow in the middle stands for nine. They lead from each thing on the right to each on the left, and they do not change if one of the tables is turned.

:::atom set.choice.fair-rule | When do the votes of all pairs name one element?
For $n\ge1$ there is a fair rule for $n$ elements if and only if $n$ is $1$, $2$ or $4$.
:::

For one thing there is nothing to decide, and for two the vote itself does it. For an even number $n\ge6$ take two tables with $3$ and $n-3$ seats. Both numbers are odd and at least $3$. So the three numbers $1$, $2$ and $4$ remain, and no others.

## Why one, two and four?

A strange list. Where does it come from?

Look at what a symmetry does. It moves the things in circles. One goes to the place of a second, this one to the place of a third, and so on, until somebody comes to the place of the first. Whoever does not move is a circle alone. And *no circle has an even number of things*. For if one repeats the symmetry until the circle has gone half way round, this is a symmetry again, and it exchanges two things that stand opposite each other.

So a symmetry that leaves nobody in place seats all the things at tables with $3$, $5$, $7$ or more seats, always an odd number. Six things can sit like this, and so can eight, as three and five. Which numbers of things cannot? [Only one, two and four][^seats].

[^seats]: ![seats]
  One to eight things at tables with an odd number of seats, and no table with one seat. With one, two and four things somebody is left over.

*Four is three and one.* If three things go round in a circle, the fourth has nowhere to go. This is the one that the rule takes.

:::recall guess
Three things can be turned in a circle, and nobody is left over. Four cannot. So four things are more, and yet the task with four can be done by a fair rule, and the one with three cannot.
:::

::drills tables

## What has not been proved

You have no fair rule. Does this mean that one *cannot* choose from all sets of three, if one can choose from all pairs?

:::pause no
Has the round table proved it?
+++
No. It excludes one way, the natural one: a rule that looks at a set of three and the votes in it, and at nothing else. Perhaps somebody combines the choices from pairs in a wholly different way, with pairs that have been built out of other sets.
:::

That there is no other way either is a theorem about the axioms of set theory, which we [quote and do not prove][^quoted]. But look at what the simple argument gives. One sees *why* a fair rule is impossible for three, and one sees it in a picture with three arrows. What a symmetry of the votes moves cannot be named by means of the votes. [The same thought](/read/dev.logic.sentences.symmetry.which-hand) tells in logic what a sentence can and cannot say about its objects.

[^quoted]: If the usual axioms without the axiom of choice are free of contradictions, they remain so when one adds: there are choices from every family of pairs, but not from every family of sets with three elements. For which finite sizes the choices from some give the choices from others was studied by Andrzej Mostowski in 1945.

In this story all choices could be made at once. None of them had to wait for another. It is different if [each choice depends on the one before](/read/dev.set.choice.dependent.town-without-dead-ends).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To choose from infinitely many sets, none of them empty, one needs a rule or an axiom. A rule may use everything that is there, but no names that were not given.
- Six votes cannot be shared equally among four things. So choices from all pairs give choices from all sets of four.
- Look for a symmetry. If the symmetries of a picture together leave nobody in place, no rule can name somebody from this picture.
- A symmetry of a vote moves the things in circles of odd length. Only one, two and four things cannot be divided into such circles without somebody left over. So only for these numbers do the votes of the pairs give a fair rule.
- That the natural way fails does not prove that there is no way.
:::

## Problems

:::write memory proof | From memory
Show that there is no fair rule for five things.
+++ hint
Put them round a table. Each thing is in four pairs.
+++
Let the things be $0,1,2,3,4$, seated in this order round a table. From a pair take the thing $x$ if the other one is one of the two that come next after $x$, where $0$ comes after $4$. For two different things exactly one of them is one of the two next after the other, since going round one way and the other way takes five steps together. So this is a vote.

Let everybody move one seat on. This is a bijection, and it carries the vote to itself, because "one of the two next after $x$" remains true when both move. A fair rule would take a winner that is carried to itself. But nobody stays in place. So there is no fair rule.
:::

In the last problem votes of the triples are added to those of the pairs. Alone they do not even help with four things. Together with the pairs they do something surprising. Ask which circles they forbid.

::problem x.set.choice.six
