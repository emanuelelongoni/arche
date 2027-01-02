---
title: When only a sign is left
question: How can one know that something will never happen?
subject: Mathematics
arc: only-a-sign
needs: >-
  To multiply by $1$ and by $-1$. In "Two arrows" coordinates in the plane are used, and in "A clock" sums and products of remainders. What is taken from elsewhere is linked where it is used.
---

Fifteen tiles in a box, and one gap. All of them lie in order, but the $14$ and the $15$ are exchanged. *Press a tile beside the gap, and put them right.*

[[mix|Slide at random]] [[lift|Take out two and exchange them]] [[order|From the beginning]]

In the first months of 1880 people all over America tried this, and in spring all over Europe.

Nobody can do it. There are more than twenty million million ways in which the tiles can lie. How can one know of all of them that none of the roads leads to the right one, without having tried them?

*By forgetting nearly everything.* Of an arrangement of fifteen tiles we shall keep a single sign, plus or minus. The sign does not tell where the tiles are, and it does not tell what to do. But it knows what no patience can bring about.

## The box
@ What does no move change?

Read the box row by row, as one reads a page, and let the gap count as $16$. Then there are sixteen numbers in some order. Two of them are *the wrong way round* if the larger one comes first. Count the pairs that are the wrong way round. If their number is even, the order gets a plus, and if it is odd, a minus.

[[#hole]]Now slide a tile. The tile and the gap exchange their places, and nothing else happens. We shall see that whenever two numbers in a row are exchanged, *the sign changes*, however far apart they stand. That does not help yet: after a hundred moves the sign is the old one, after a hundred and one it is the other one, and nobody knows how many moves a road would take.

But something else changes with each move as well. Colour the bottom of the box like a chessboard. The gap goes from a dark field to a light one, or from a light one to a dark one. So give the field of the gap a sign too, and multiply the two. *Whatever one slides, the product stays.* {box}

[[#never]]At the beginning exactly one pair is the wrong way round, $15$ and $14$. That gives a minus, and the gap is in the lower right corner. If all were in order and the gap in the same corner, there would be a plus. **So no road leads there, and one need not have looked at any road.**

That William Johnson [proved in 1879](https://mathworld.wolfram.com/15Puzzle.html), and William Story added the other half: whatever this sign does not forbid [can be reached](/atom/comb.games.fifteen). In this box the sign knows everything.

One thing we still owe. Why does an exchange always change the sign, even when many tiles lie between the two?

## Threads
@ Why can it not be otherwise?

[[#cross]]Write the numbers in their right order above, and an arrangement of them below. Tie each number above to the same number below. *Pull at a lower end.* Two threads cross if their two numbers are the wrong way round, and otherwise they do not. So the sign says whether the number of crossings is even or odd.

[[swap|Exchange two]] [[shuffle|Any arrangement]] [[second|A second one below]] [[bend|Bend the threads]]

The threads need not be straight. Let them wind about, but always downwards, and never three through one point, and where two meet, let them really cross. Then two threads whose ends are the wrong way round cross an odd number of times, and two others an even number of times. So the *sign* does not depend on how one draws.

[[#stack]]**And for this reason signs can be multiplied.** Hang a second arrangement below the first. The crossings above and the crossings below, taken together, are the crossings of the whole. *So the sign of both, one after the other, is the product of the two signs.* {law}

[[#between]]Exchange two numbers with $k$ others between them. Each of the two threads crosses the $k$ in between, and they cross each other. That makes $2k+1$, and this is odd. {exchange} So every exchange multiplies the sign by $-1$, and our debt is paid. One can bring about the same arrangement by exchanges in many ways, now with five, now with [twenty-five](R:dev.grp.permutations.sign.twenty-five-exchanges), but never once with an even number of them and once with an odd one.

[[#only]]Could there be a second such sign that knows something else? Suppose that some rule gives each arrangement a plus or a minus so that the rule for multiplying holds. Every exchange comes from every other one: carry the two numbers to where the others stand, exchange, and carry them back. Carrying there and carrying back have the same sign, so the two cancel. *Hence all exchanges have the same sign.* Since every order can be brought about by exchanges, that settles everything. If it is a plus, everything has a plus. If it is a minus, the rule is ours. **So there is only this one sign.** {only}

Whoever wants to forget as much as possible about an order, and yet to keep something that can be multiplied by $1$ and $-1$, has no choice. So one meets the same sign wherever things can be exchanged, also where nothing is lying in a box.

## Two arrows
@ What is a negative area?

[[#area]]Two arrows $a$ and $b$ span a parallelogram. *Pull at their tips.* As long as the shorter turn from $a$ to $b$ goes to the left, its area shall count as positive. Pull $b$ over $a$ to the other side. The area shrinks, becomes zero, and grows again. But now it is negative.

[[change|Exchange the arrows]] [[over|Turn it over in space]] [[square|The unit square]]

Why should one want this? Because then areas can be added. If one puts two arrows $b$ and $b'$ one after the other, the areas with $a$ add up, in every position. That would be false without a sign.

[[#form]]Let us ask for just three things: that one can add in this way in each of the two arrows, and likewise multiply an arrow by a number, that the area is $0$ if both arrows are the same, and that the unit square has the area $1$. Then the sign comes by itself:
$$0=F(a+b,\,a+b)=F(a,a)+F(a,b)+F(b,a)+F(b,b)=F(a,b)+F(b,a).$$
So an exchange turns the sign round, and if one multiplies out, only one formula remains: {form}
$$F(a,b)=a_1b_2-a_2b_1 .$$

With three arrows in space one gets a volume in the same way, if one asks that it is $0$ as soon as any two of the arrows are the same. If one multiplies out, everything drops out in which one direction comes twice, and what is left is a sum of six products, one for each order of three things. With $n$ arrows there are $1\cdot2\cdots n$ products. Which of them get a minus? The orders whose threads have an odd number of crossings. {many} The three demands never contradict each other, however the exchanges are made, *and the reason is the threads*. It is called the determinant.

[[#hand]]The letter in the picture is carried along by the arrows, and with a negative area it is written in mirror writing. **Take two pairs of arrows, and let neither pair lie in one line. The one can be moved into the other, without ever lying in one line, exactly if both have the same sign.** {frames} If the signs are different, the area has to pass through zero on the way. If they are the same, slide the tip of $b$ parallel to $a$, which does not change the area, until the arrows are perpendicular, make both of them $1$ long, and turn. Every pair gets to the unit square in this way, or to its mirror image.

In space one can lift the letter and turn it over. Its shadow on the paper becomes a line on the way. A right shoe does not become a left one, because for that one would need a fourth direction.

So in the plane it seems that everybody can agree once and for all which side is left. One only has to tell the others.

## A band
@ Can everybody agree?

[[#walk]]Take a strip of paper, turn one end over, and glue it to the other end. *Send the letter round.* It has never left the paper, and nobody has turned it over. And yet it comes back in mirror writing.

[[round|Once round]] [[seam|Glue it elsewhere]] [[plain|Without the twist]]

At the seam, somebody will say, there something happens. So cut the band open there, and glue it at another place. It is the same band, and at the old seam there is nothing to be seen. *The jump can be moved wherever one likes, but it does not go away.*

[[#nowhere]]**Nobody can fix at each point of this band which way round is left so that the choice nowhere jumps.** {band} For send a letter once along the middle. If the choice does not jump, the letter either agrees with it all the time or disagrees with it all the time. But when it is back, it is its own mirror image, and has changed over.

So here the signs of two neighbours can always be compared, and still they do not fit together as a whole. One can feel it with scissors. Cut the band along its middle line. The upper half of the strip goes on, at the end, in the lower half, and so it stays in one piece. {middle}

[[halve|Cut it along the middle]]

August Ferdinand Möbius and Johann Benedict Listing both noticed this band in 1858, independently of each other.

On a plane, on a ball, on a ring there is no such trouble. There all small triangles can go round in the same sense. And then something happens at every edge that two of them share.

## A triangle
@ What is left when everything cancels?

[[#colours]]A large triangle is divided into finitely many small ones, which meet along whole edges or in corners. Its own three corners are red, black and white, in this order against the clock. Every point on a side has one of the two colours at the ends of this side, and a point inside has any of the three. *Press a point that is not one of the three corners, and it takes another colour.* Can one avoid a small triangle with all three?

[[colour|Colour them at random]] [[same|As few as possible]]

No. And one can say more. Go round each small triangle with three colours against the clock. If one meets the colours in the same order as on the large triangle, it gets a plus, otherwise a minus. **There is always exactly one plus more than there are minuses.** {sperner}

[[#edges]]Count steps from red to black. Going along an edge from red to black makes $1$, from black to red $-1$, and everything else $0$. Going round a triangle with a plus makes $1$. With a minus it makes $-1$. If a triangle has only one colour or two, the steps there and back cancel, and it makes $0$. Now add up all the small triangles. *Each edge inside is passed twice, in opposite directions, and falls out.* What is left is the way round the large triangle. Only one of its sides has red and black, and on this side one begins at red and ends at black, so that there is one step more to black than back. That is the $1$.

So the inside may look as it likes. The border knows how it ends.

Emanuel Sperner found this in 1928, without the signs. From it follows [Brouwer's theorem](/atom/top.simplicial.brouwer): however one stirs a disc continuously, its border included, so that it stays in its place, some point ends where it began.

*Why?* A disc can be pulled into the form of a triangle, so let it be one. Each point of it is a mixture of the three corners, with three shares that together make $1$. Suppose that every point moves. Then for each point one of its shares becomes smaller. Colour the point by a corner whose share becomes smaller. A share that is $0$ cannot do so. So each corner gets its own colour, and a point on a side gets one of the two colours at its ends. Hence every division has a small triangle with all three colours. Now divide more and more finely. Among these small triangles there are some that shrink towards one point. At this point no share becomes larger, since the motion is continuous. But together they still make $1$, so all three stay as they are, and this point does not move after all.

Here one could point at every sign. Among the whole numbers there is a question, one of the oldest about remainders, that does not look as if a sign could answer it.

## A clock
@ Which numbers are squares?

On a clock with $11$ hours, multiply every hour by $3$. No two hours land on the same one, so it is only another order. *Tie each hour to its product, and count the crossings.*

[[times|Multiply by the next number]] [[prime|Another clock]]

[[#square]]There is a plus, and $3$ is a square on this clock: $5\cdot5=25$, and that is $3$. For $2$ there is a minus, and $2$ is not a square. **So it is on every clock with an odd prime number of hours: multiplying by $a$ has a plus exactly if $a$ is a square.** {clock} (Here $a$ is not $0$.) Yegor Zolotarev [saw it in 1872](http://www.numdam.org/item/NAM_1872_2_11__354_0/).

[[#power]]*Why?* Among the hours of such a clock [there is always a $g$](/atom/grp.foundations.primitive-root-mod-p) whose powers $g,g^2,g^3,\dots$ run through all hours except $0$. Multiplying by $g$ sends each of them to the next, in one large round of $p-1$ hours. A round of $m$ things can be brought about by $m-1$ exchanges. Here $m-1=p-2$ is odd, so $g$ has a minus. Every other $a$ is a power $g^k$, and by the law of the threads its sign is $(-1)^k$. And $a$ is a square exactly if $k$ is even. (If $g^k=(g^m)^2$, then $k$ and $2m$ differ by a multiple of $p-1$, and that is even.)

One can see at once that this is worth something. Whether $a$ and $b$ are squares decides whether $ab$ is one, and *two that are not squares always have a product that is one*: minus times minus.

Carl Friedrich Gauss called another law of these signs the golden theorem. If $p$ and $q$ are two different odd primes, then the question whether $p$ is a square on the clock with $q$ hours, and the question whether $q$ is one on the clock with $p$ hours, [have the same answer](/atom/nt.reciprocity.reciprocity), except if both primes leave the remainder $3$ on division by $4$. Then the answers are opposite. Zolotarev proved this too with nothing but orders and their signs.

In number theory the sign of an exchange answers a question. In nature it seems to forbid something.

## Two electrons
@ Why do two things not fit into one place?

Two electrons on a line. Quantum mechanics gives them a function $f(x,y)$. Its values can be complex numbers, and up to a factor $|f(x,y)|^2$ says how likely it is to find the first near $x$ and the second near $y$. In the picture the values are real, white is positive and black is negative. *Pull the point about.* Its partner, with $x$ and $y$ exchanged, goes with it.

[[states|Other states]] [[alike|Make the two states alike]]

But nobody can say which electron is the first. So $f(y,x)$ has to give the same chance as $f(x,y)$, and one possibility for this is
$$f(y,x)=-f(x,y).$$
{O: This is how it is with electrons whose spins point the same way. Equal chances alone do not say so. It is an experience. [One sends a strong current through copper](https://pmc.ncbi.nlm.nih.gov/articles/PMC7711554/) and waits for a new electron to fall into a state that is taken. Its X-rays would give it away. No sign of one has been found, so if it happens at all, it is extremely rare.} Whether the whole function is $f$ or $-f$ cannot be seen. But the minus between $f(x,y)$ and $f(y,x)$ can. Put $y=x$. Then $f(x,x)=-f(x,x)$, and only $0$ is left. *On the red line it is grey.* The functions drawn here change continuously, so for them the chance is small near this line as well. Two such electrons avoid each other, and that has nothing to do with their electric charge. It is only a sign.

[[#pauli]]If the one electron is in the state $u$ and the other in the state $v$, the function is, up to a factor,
$$f(x,y)=u(x)\,v(y)-v(x)\,u(y).$$
If the values are real, that is the area of the parallelogram with the arrows $(u(x),v(x))$ and $(u(y),v(y))$. **If both states are the same, there is no parallelogram anywhere, and $f$ is $0$ everywhere.** {pauli} So two such electrons cannot be in the same state. (*Make the two states alike*, and the picture becomes paler. On the way it changes only by a factor, and so it is still the same state of the two. Only at the end there is none.) Wolfgang Pauli stated it as a rule in 1925, and in 1926 Werner Heisenberg and Paul Dirac found the sign behind it. If $n$ electrons are in $n$ given states, one takes the determinant, with its $1\cdot2\cdots n$ products and the signs of the threads. Other functions with this sign are sums of such determinants.

If one counts the spin as a part of the state, this holds for all electrons. Think of an atom as if each of its electrons had a state of its own. Then two of them can share the lowest place in space, with opposite spins, and a third one has to take another state, with more energy. So they cannot all be where the energy is smallest, and on that rests chemistry.

It looks as if the sign knew everything that is forbidden. Back to the tiles, then.

## Seven places
@ Is what is not forbidden allowed?

Seven places are joined by lines, six in a ring and one in the middle, and there are six tiles. *Press a tile beside the gap.*

[[slide|Slide at random]] [[two|Take out two and exchange them]] [[start|From the beginning]]

[[#silent]]Here the sign is silent. Let the gap go once round one of the smaller rings, with five places. Four tiles move on by one place, and that is three exchanges, so a minus. Everything else is as before, and the gap is back. So plus and minus can both be reached, and the sign forbids nothing. One should think that all $720$ orders of the six tiles are possible.

[[#six]]**For each place of the gap only $120$ are.** {theta} The arrangements fall into six classes of $840$ each, with the gap anywhere, and no move leads from one class into another. Take out any two tiles and exchange them, *and the class is always another one*. {classes} So whoever has exchanged two tiles never gets back by sliding.

That can be found by going through all $5040$ positions of tiles and gap. But is it like this on other nets too? Richard Wilson [proved in 1974](https://portal.mardi4nfdi.de/wiki/Publication:1844853) what happens in general. **Take any finite net with at least three places, in one piece, in which one can still go from each place to each other one when any one place is taken out, and which is not just a ring. If its places can be coloured with two colours like a chessboard, the sign decides, as in the box. If they cannot, every order can be reached. There is a single exception among all nets, and it is this one.** {wilson}

[[#rounds]]*Why?* In every such net there are two places joined by three ways that do not meet in between, and so two rings with a stretch in common. If the net is not the exception, [one can choose them so that they do not form the exception either](/atom/comb.nets.wilson.proof). Send the gap round the one ring, then round the other, then backwards round the first and backwards round the second. Nearly every tile is home again. Only three or four are not. If there are four, two pairs have been exchanged. If there is enough room, one can bring about the same small disorder a little farther along the ring, right after the first, so that the two have just one tile in common. Do both once more. Then the pairs that stand apart are home, three tiles have gone round, and all others lie as before. (In a few small nets another mixture of rounds does it.) One such round of three is not yet everything. But sliding also carries every place to every other one, and it respects no division of the places into several groups of two or more. From both together follows that [every even order can be made](/atom/comb.nets.theta) on the three ways. The rest of the net is stirred in, one way after the other. For the odd orders one needs a ring with an odd number of places, and there is one exactly if the two colours fail.

[[#line]]Our net has too little room for this, and something stands in the way. *Read the ring as a clock with five hours, $0$ to $4$, that begins to the right of the place at the top, and call the middle $\infty$.* The gap starts at the top. If it goes against the clock round the large ring, each tile moves from its $z$ to
$$z+1.$$
If it goes against the clock round the small ring on the right, each tile moves to
$$\frac3{z-2}.$$

[[large|Once round the large ring]] [[small|Once round the small ring]]

If the gap is elsewhere, it first goes to the top, and the rule holds for the round after that. Here one divides as the clock allows: $\frac32$ is $4$, because $2\cdot4=8$, and that is $3$. And $\frac30$ is $\infty$, and $\frac3\infty$ is $0$. Every walk of the gap that begins and ends at the top is made of these two rounds, forwards and backwards. For a step that is taken back at once changes nothing. Without such steps the gap goes from the top to the place $2$ on one of the three ways, back on another one, and so on. **So with the gap back at the top, every tile has gone from its $z$ to $\frac{\alpha z+\beta}{\gamma z+\delta}$, with the same four numbers for all of them and $\alpha\delta\ne\beta\gamma$, and such a rule is known as soon as one knows it at three places.** {line} (The place $\infty$ goes to $\frac\alpha\gamma$.) One can send three tiles wherever one likes. For the small round moves $\infty$. The large one leaves $\infty$ and carries the five others to each other. And the small one leaves $3$ and $4$ where they are and, done again and again, carries the four others to each other. Then the last three tiles have no choice: [$6\cdot5\cdot4=120$](/atom/comb.nets.seven). Whoever exchanges two tiles leaves four where they are. But a rule that leaves three where they are leaves all.

[[#dial]]So one asked the wrong question here. Not "even or odd?", but "which of the six?". The six classes are themselves like six tiles. Give the tiles new numbers. It does not matter whether one does so before sliding or after it, so a whole class becomes a whole class. Whoever exchanges two numbers exchanges the classes in three pairs. {outer} And [nothing gets lost](/atom/grp.linear.s6-outer-automorphism-from-pgl2-f5): different ways to number the tiles anew move the classes differently. So the $720$ orders of six things can be read a second time, as the orders of the six classes, and one exchange is then read as three. [Only with six things](/atom/grp.permutations.aut-of-sn) is there such a second reading in which nothing gets lost.

**A sign can say never. It cannot say yes.** If no move changes it, and the goal has the other sign, then no road leads there, and one may stop looking. If the goal has the same sign, one has only not been refused. That the road is then open is another theorem. On this net no sign refuses anything, and still five of six orders are out of reach.

::steps
