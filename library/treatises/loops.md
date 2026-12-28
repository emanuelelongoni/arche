---
title: Loops and coverings
question: What does a loop remember?
subject: Topology
treatise: loops
needs: >-
  You need [permutations](R:dev.grp.permutations.cycle-decomposition.eight-shuffles), [subgroups and their cosets](R:dev.grp.cosets.lagrange.equal-cosets), and what it means for a map to be [continuous](R:dev.top.limits.continuity.open-sets-only). Loops, words and coverings are explained here.
---

Everybody hangs a picture over two nails in the same way. Pull out one nail, and it still hangs, crooked, on the other. Is there a way to lay the cord so that the picture hangs, but falls whichever nail you pull out?

Try it. The cord is long enough, and it slides without friction. Draw its way from one ring of the frame to the other, round the nails as you like, and let go.

[[usual|As everybody does it]] [[left|Pull the left nail]] [[right|Pull the right nail]] [[again|Hang it again]]

The puzzle has a solution, and to be sure of it one must know how to name loops, and how to tell two of them apart. The cord runs from ring to ring, and the frame closes it to a loop. The rings hang below the nails, so the frame plays no part.

## One nail counts
@ What does a loop remember after it is deformed?

Take one nail, and a loop of cord on the wall that begins and ends at the same place. It may be pulled about, but not over the nail, and *its beginning and end stay where they are*. So it is with every loop here. How many times does it go round?

Angles alone do not answer, since after a whole turn the angle is what it was. So build over the wall a ramp that winds about the nail, one storey higher after each turn. Every point of the wall except the nail now has infinitely many points above it, one on each storey, and near each of them the ramp looks just like the wall below. Such a thing is called a *covering*. It has one property that does all the work:

**A path below, and a point above its beginning, determine one path above.** One builds it piece by piece. Over a small patch of wall the storeys are separate, and the path above has no choice but to stay on its own. That finitely many patches are enough is [the compactness of an interval](/atom/ana.line.heine-borel).

So lift the loop. It begins on some storey and ends over the same point, $n$ storeys higher. Now pull the loop about, and begin above always at the same point. If it moves very little, each piece stays over its patch, and the path above moves as little. So the end of the lifted path moves continuously, but it can only stand at points above the beginning, and these are a whole storey apart. It cannot jump, so *it does not move at all*. The number $n$ survives every deformation. {winding}

It is also all that survives. If $n=0$, the lifted path is closed. The ramp has no hole, and can be spread out flat, so there the loop shrinks to a point, and its shadow on the wall shrinks with it. One nail turns loops into whole numbers, and one loop after another into their sum.

## Two nails spell
@ How do the loops of the pieces determine the loops of the whole?

Draw a line upwards from each nail. Follow the cord from the left ring to the right one, and write $a$ when it crosses the left line to the right, $\bar a$ when it crosses it to the left, and $b$, $\bar b$ for the other nail. The usual way to hang a picture reads $ab$.

The word tells everything. Cut the wall along both lines, and what is left has no hole. {cut} So two cords that cross the lines in the same order can be pulled into each other, piece by piece. (If a cord is so wild that it crosses a line infinitely often, first pull it into a near one made of finitely many straight pieces.) And where $a\bar a$ or $\bar aa$ stands in the word, the cord crosses a line and comes straight back. That piece can be pulled back over the line, and the two letters disappear. **A cord whose word cancels to nothing comes free.**

Whether it comes free *only* then is the harder half, and we shall need it.

What does it mean to pull out a nail? Its line no longer counts. **Strike its letter from the word.** The picture falls if what is left cancels to nothing. So the puzzle asks for a word that does not cancel, but does so when all the $a$ are struck out, and also when all the $b$ are. The shortest is

$$a\,b\,\bar a\,\bar b ,$$

or the same with letters exchanged or turned round. Without $a$ it is $b\bar b$, without $b$ it is $a\bar a$. {strike} If $a$ and $b$ commuted, it would be nothing.

[[comm|Hang it so]] [[left|Pull the left nail]] [[right|Pull the right nail]]

For three nails, let $w=ab\bar a\bar b$, and hang the picture by $w\,c\,\bar w\,\bar c$, where $\bar w$ is $w$ read backwards with every letter turned round. Strike out $c$, and $w\bar w$ is left. Strike out $a$ or $b$, and $w$ is gone, so $c\bar c$ is left. In this way any number of nails can be served. {nails}

## But does it hang?
@ Which spaces lie evenly over a given one?

We have shown that the picture falls when a nail is pulled. We have not shown that it hangs while both are there. The word does not cancel *letter against letter*, but how do we know that no clever way of pulling, through longer and longer words, undoes it?

One nail was settled by a ramp. For two we need something above the wall on which this one loop does not close. Three storeys are enough. Hang up three copies of the wall, cut each along both lines, and join them again like this. Whoever crosses the left line changes between storeys $1$ and $2$, and on storey $3$ stays there. Whoever crosses the right line changes between $2$ and $3$, and on storey $1$ stays there.

This is a covering with three points above every point of the wall except the nails, so paths lift, and the end of a lifted loop does not move when the loop is pulled about. Begin on storey $1$ and follow $a\,b\,\bar a\,\bar b$:

$$1\ \xrightarrow{\,a\,}\ 2\ \xrightarrow{\,b\,}\ 3\ \xrightarrow{\,\bar a\,}\ 3\ \xrightarrow{\,\bar b\,}\ 2 .$$

It ends on storey $2$. A cord that could be pulled free would lift to a path that comes home to storey $1$. *So the picture hangs.* {hang} And no covering with two storeys could have shown it: there each line either exchanges the two storeys or does not, exchanges of two things commute, and the loop would close.

## Every cord you can draw
@ How much of a word do its storeys know?

Three storeys settled one word. Here is a way that settles them all. Spell one, and the page builds its storeys.

[[la|a]] [[lA|ā]] [[lb|b]] [[lB|b̄]] [[del|Take one away]]

**Every word that does not cancel keeps the picture on the wall.** {everyword}

*Proof.* First take out neighbours that are opposite, as long as there are any. The cord stays the same up to pulling, and some letters are left. Let there be $L$ of them, with no letter next to its opposite. Take $L+1$ storeys, numbered from $0$ to $L$, and let the first letter lead from $0$ to $1$, the second from $1$ to $2$, and so on. If the letter is barred, its line leads the other way.

Can these orders contradict each other? Only if one line had to lead a storey to two others, or two storeys to one. Both would need two steps that meet at a storey, with the same letter, one barred and one not. But those stand side by side, and we said that there are none. So each line sends some storeys to as many others, one to one. The storeys left over on the two sides are equally many. Pair them as you like, and each line gives a permutation of all storeys, so there is a covering.

In it the word leads from storey $0$ to storey $L$. It does not come home, so the cord is caught. $\square$

Now both halves are there. *The cord comes free exactly when its word cancels.* {free} The words in which no letter stands next to its opposite, the empty word among them, are therefore a faithful list of all the ways to lay a cord. {list} For if two of them are different, put one before the other turned round. Only equal ends cancel, and something is left. To multiply two words, write one after the other and cancel. This is the *free group* on two letters. It is large, and yet finitely many storeys always suffice to tell one of its elements from nothing.

## All storeys at once
@ How do coverings match subgroups?
With two storeys there are three coverings that hang together. Either line can exchange the storeys, or both can. The picture shows them as graphs, a point for each storey and an edge for each way across a line.

Any two permutations of $n$ storeys, one for each line, build a covering of the wall with its two nails, and every covering with $n$ storeys arises in this way. For cut the wall along both lines. What is left has no hole, so there any two ways between the same two points can be pulled into each other, and the covering over it is just $n$ copies of it. Across a line each copy is joined to one other. Which one that is cannot change along the line, for it does not change over a small patch. So each line gives one permutation. And two coverings are the same, up to the names of their storeys, if one renaming turns both permutations of the one into those of the other. Suppose that one can walk from every storey to every other, and mark one point above the beginning. The loops that close when they are lifted from there form a subgroup $H$ of the free group $F$, and the storeys are its cosets: two loops end at the same point above exactly when one is the other with an element of $H$ put before it. Conversely every subgroup of $F$ comes from a covering, unique up to renaming, namely from the action of $F$ on its cosets. As we walk, the storey that is reached by the word $w$ is $Hw$, and the letter $x$ leads from it to $Hwx$. (The reading on [this action](R:dev.grp.actions.coset-action.every-transitive-action) writes cosets on the other side. There the same storey is $w^{-1}H$, and it goes to $x^{-1}w^{-1}H$.) **Connected coverings with a marked point, and subgroups, are the same thing seen twice.** {same} To mark the storey $Hw$ instead is to pass to [a conjugate subgroup](R:dev.grp.actions.coset-spaces.conjugate-subgroups), $w^{-1}Hw$, for $Hwu=Hw$ exactly when $wuw^{-1}$ is in $H$.

This turns algebra into counting. With three storeys there are $7$ connected coverings, or $13$ if one point is marked. For take the $6\cdot6=36$ pairs of permutations of three storeys. If one cannot walk from every storey to every other, some storey is left alone by both permutations. For each storey there are $2\cdot2=4$ such pairs, and the pair that does nothing is among them each time. So these are $3\cdot4-2=10$ pairs, and $26$ are left. Mark the first storey. The names of the other two do not matter. If exchanging them changed neither permutation, the first storey would not be exchanged, nor any that one can reach from it, and that is all of them. So each marked covering is counted exactly twice, and there are $13$. If no point is marked, all $6$ renamings count. In $8$ of the $26$ pairs both permutations only turn the storeys in a circle or do nothing. A turn changes nothing in such a pair, and an exchange makes it another one, so they are $4$ coverings. In the other $18$ no renaming leaves both as they are. For one that keeps a storey does nothing, as we saw. And what goes with a turn in either order is again a turn or nothing, so if a turn changed neither permutation, the pair would be among the $8$. So these are $3$ coverings. Together that is $7$. So the free group on two letters has $13$ subgroups of index $3$. {thirteen}

And it turns pictures into proofs. [[#graph]]Shrink the wall to a figure of eight, one loop round each nail. Take a connected covering with $n$ storeys, where $n$ is finite. It then becomes a graph with $n$ points and $2n$ edges. Here an edge may run back to its own point, and several may join the same two points. For the next step leave out those that run back, and keep only one of those that join the same two points. One can still walk everywhere. So one can choose [a tree that reaches all points](R:dev.comb.graphs.trees.hold-together). It uses $n-1$ of the $2n$ edges, and $n+1$ are left. Cut those in the middle, and a tree with loose ends remains, which has no hole. So loops spell words in $n+1$ letters as they did in two before, and the same storeys show that only words that cancel come to nothing. *So a subgroup of index $n$ in the free group on two letters is itself free, on $n+1$ letters.* {schreier} A larger index gives more letters. Here one looks at a graph and counts.

[[#tree]]The smallest subgroup is that of the empty word. Its covering is the picture beside this text, a tree with a point for every word in which no letter stands next to its opposite, and here no loop closes unless it is nothing. The red path is $a\,b\,\bar a\,\bar b$. It ends four steps from where it began, and that is the second proof. {steps}

## Leaving the wall
@ Why do higher loops commute?

Hang the nails in the air instead, as two points of space. Now any cord slips past them, and no loop remembers anything. That a cord always slips past a point in space needs a careful argument, because a cord may be very wild. {past} To catch a point in space one needs a net: a square sheet whose whole rim is held together at one place. Nets can be added as loops can, one square beside the other.

But squares have room. Shrink both, slide them round each other, and let them grow again. What was left is right. **Nets commute.** More is true. All that a net remembers of two points is two whole numbers, how often it wraps each. {T:That these two numbers tell everything about a square net is a theorem of Hopf and Hurewicz. The rest of this paragraph rests on it. What follows after that does not.} Take one point away, and the number of the other is left. If the net comes free whichever point is taken, both numbers are $0$, and it never held anything. The puzzle has no solution with a square net.

The same can be said without a picture. Squares can be put together in two ways, side by side, $x\cdot y$, or one on top of the other, $x\circ y$. Four of them in a square give the same whichever is done first, $(x\circ y)\cdot(z\circ t)=(x\cdot z)\circ(y\cdot t)$, and the empty square $1$ changes nothing in either way, all this up to pulling about. Then

$$\begin{aligned}x\cdot y&=(x\circ 1)\cdot(1\circ y)\\&=(x\cdot 1)\circ(1\cdot y)=x\circ y,\\[.5em]x\cdot y&=(1\circ x)\cdot(y\circ 1)\\&=(1\cdot y)\circ(x\cdot 1)=y\circ x .\end{aligned}$$ {eckmann}

So the two ways are one, and it commutes. Loops have only one direction in which to be put together, and this is why they alone can fail to commute, and why a picture can hang by that failure.

## Where it goes
::inquiries
