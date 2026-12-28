---
title: Groups
question: What does a group act on?
subject: Mathematics
tree: groups
needs: >-
  You need no group theory. A *subgroup* is a selection of moves that contains doing nothing, and with each two moves also the one after the other, and with each move the way back. [One can stretch one round any moves](R:dev.grp.order.closure-operator.rubber-band), and [its cosets have one size](R:dev.grp.cosets.lagrange.equal-cosets).
---

A group is a stock of moves. One can make a move, take it back, and make one after another, and each time it is a move from the stock. But moves of what?

The answer has changed again and again since 1771, and many parts of the subject began with one of the changes. One group was there through all of them and never changed itself: *the $24$ ways to put four things into four places*.

[[two|Exchange two]] [[both|Exchange both pairs]] [[three|Move three round]] [[four|Move all four round]]

Press one of the moves, here or below the picture, now or in any later year. Whatever the group acts on will be moved by it, though some moves leave some things where they are.

## 1771: the roots of an equation
@ How many values can an expression take?

An equation of the fourth degree has four roots. Take the general one, with four letters for the roots. Its coefficients do not change when the letters change places, so they cannot tell the roots apart. Joseph-Louis Lagrange asks what becomes of an expression when the roots change places. Take
$$x_1x_2+x_3x_4 .$$
There are $24$ ways to change the places, but the expression takes only three values, for it asks only which root stands with which. (Two values count as the same here if they agree whatever the letters are.) The picture shows the three. Each comes from $8$ of the $24$ moves, and $3\cdot8=24$.

He sees that this is always so: [the number of values divides $1\cdot2\cdots n$](https://archive.org/details/oeuvresdelagrang03lagr). {values} There is no group yet. There is only a number, and the discovery that it divides another. The three values satisfy an equation of the third degree. Its coefficients do not change under any of the $24$ moves, so one can calculate them from those of the given equation. And that one can be solved. So one climbs down from four roots to three.

[Why the one number always divides the other](/treatise/table) is a treatise of its own.

## 1832: the group decides
@ When can an equation be solved?

[[#apart]]For Évariste Galois every equation has its group, once it is settled which numbers count as known, and what one can do with the equation is written in it. For this he looks at the groups inside the group. A selection of its moves is a *subgroup* if doing nothing belongs to it, and with any two moves also the one after the other, and with each move the way back. Take one move $g$ of the whole group, and make every move of the subgroup and then $g$. This gives a [coset, and all cosets have one size](R:dev.grp.cosets.lagrange.equal-cosets). One can also make $g$ first and the subgroup after it, and in general that is another coset.

Galois asks whether [the group can be taken apart](https://www.gutenberg.org/ebooks/40213): whether it has a subgroup for which the two are always the same, other than the whole group and the one that only does nothing. If so, there is the subgroup, and the cosets are again a group. One goes on with both.

The $24$ moves come apart like this. They fall into two halves, each half into three parts, each part into two, and each of these into two. The sizes $2,3,2,2$ are all prime {apart}, and so an equation of the fourth degree can be solved with square roots and a cube root, and arithmetic between them.

[[#five]]Take the general equation of the fifth degree, and let the rational numbers and its coefficients be known. It has $120$ moves. They fall into two halves of $60$, and there it ends. The group of $60$ cannot be taken apart, and for this equation there is no such formula. He adds without proof that $5\cdot4\cdot3$ is the smallest size of a group that cannot be taken apart, if one leaves out the primes and the group of one element. {sixty} He was twenty, and it was the night before the duel.

## 1854: anything at all
@ What is left when one forgets what is moved?

[[#symbols]]Arthur Cayley no longer says what is moved. "A set of symbols, $1,\alpha,\beta,\dots$, all of them different, and such that the product of any two of them (no matter in what order), or the product of any one of them into itself, belongs to the set, [is said to be a *group*](https://archive.org/details/collmathpapers02caylrich)." He has said just before that the products may be bracketed in any way, and that a factor may be cancelled. So if there are finitely many symbols and he writes the products in a square, no symbol comes twice in a row or in a column, and every row and every column contains all of them.

The picture is the square of our $24$ moves, with a colour for each. It looks as if the group had nothing left to act on. But look at what a move does to it. It carries the rows to one another. **A group can always act on itself.**

Now two groups can be the same though they move different things. So one can ask how many there are of each size, and Cayley begins the list.

## 1870: letters in blocks
@ What moves as a whole?

[[#blocks]]Camille Jordan gives [a whole treatise](https://archive.org/details/traitdessubsti00jorduoft) to groups of substitutions of letters. To each equation, he says, corresponds a group in which its essential features are mirrored. Three questions stand out in it: whether each letter can be carried to each, whether the letters can be packed into blocks that move as wholes, with more than one letter and not all of them in a block, and whether the group is simple, that is, has more than one element and cannot be taken apart.

Four single roots cannot be packed so. But they have six pairs, and these shall be the letters now. A pair and the pair of the two others make a block. Whatever move one makes, *the blocks stay whole*. There are three of them, and they move as Lagrange's three values did.

And four of the $24$ moves leave every block in its place: to do nothing, and to exchange two pairs, in the three ways in which one can. So the blocks find a subgroup that may be divided out. It is the part of size four that Galois came to. {blocks}

Bell ringers had been moving letters for two hundred years by then, and [how they go through all orders without repeating one](/treatise/bells) is a matter of blocks too.

## 1872: its own parts
@ What does one prime see?

[[#prime]]Nobody has given the group anything new to act on, and yet there is something. It has subgroups, and it can move those: to take a move back, then make a move of the subgroup, and then make the first move again.

Ludwig Sylow shows that for the highest power of a prime that divides the size of a group there are subgroups of that size, and that the group carries each of them to each. Here $24=8\cdot3$. For the prime $2$ there are three subgroups of size $8$. For the prime $3$ there are four of size $3$. {sylow} *Their number leaves the remainder $1$ on division by the prime*, and it divides the rest of the size: $3$ divides $3$, and $4$ divides $8$.

"No considerable progress in the theory, as apart from its applications, was made till the appearance in 1872 of Herr Sylow's memoir," [writes William Burnside](https://www.gutenberg.org/ebooks/40395) in 1897.

## 1897 and 1911: vectors
@ What do matrices say about a group?

[[#vectors]]In the same preface Burnside explains why his book often represents a group by permutations and never by matrices: "it would be difficult to find a result that could be most directly obtained by the consideration of groups of linear transformations".

[[#later]]Fourteen years later he writes a new preface. The reason he gave, he says, "no longer holds good. In fact it is now more true to say that for further advances in the abstract theory [one must look largely to the representation of a group as a group of linear substitutions](https://archive.org/details/theoryofgroupsof0000wbur_z2s4)." It is rare that an author takes a sentence back so plainly, at the front of the same book.

What had happened? Georg Frobenius had founded the theory of characters in 1896. Put the four roots at the corners of a tetrahedron with equal edges, and its centre at zero. Then each of the $24$ moves is a rotation or a reflection of space, or one after the other, and has a matrix. [[#sums]]Of its nine numbers keep one, the sum along the diagonal. Here it is the number of corners that stay, less one: $3$, $1$, $0$ or $-1$. Square the $24$ sums and add. The result is $24$. From this alone Frobenius' theory reads that *no line and no plane through the centre is kept by all the moves*. {sums} One number for each move, and it knows that.

## 1987: words, and the view from afar
@ How can one tell whether a word does nothing?

Roots, pairs, corners: so far something was given, and the group was found on it. Matrices still are moves of a space. But one can also begin with nothing but letters, and say which laws they shall obey.

Let $x$ be the exchange of two, and let $y$ move three round, chosen so that $x$ and then $y$ moves all four round. Every one of the $24$ moves is a word in these two letters, read from left to right. These three words do nothing:
$$xx,\qquad yyy,\qquad xyxyxyxy .$$
And that is the whole group. Whatever other word does nothing, it does so because of these three. {laws}

[[#tiles]]In the picture every move is a tile on a ball, and *each letter takes you over one side of a tile*. A word is a walk, and it does nothing exactly if the walk ends where it began, on the red tile.

[[x|x]] [[y|y]] [[clear|The empty word]]

Now change a single number, and let the third law say that $xy$ does nothing if it is made five times, or six, or seven. That is another group each time. The four moves below the picture belong to the first one and lead back to it, so walk with the two letters here.

[[n4|4 times]] [[n5|5 times]] [[n6|6 times]] [[n7|7 times]]

With five the ball takes $60$ tiles, and the group is the one that Galois could not take apart. With six there is no ball any more. The tiles lie in a plane and never end. And with seven they need [a plane with more than one parallel](/inquiry/hyperbolic). {tiles}

In all four one can walk and look. But what if somebody gives us letters and laws, and no picture? In 1911 Max Dehn asked for a procedure that tells of each word whether it does nothing. It sounds like a matter of patience. In 1955 Pyotr Novikov showed that it is not: there are finitely many letters and finitely many laws for which [no procedure can tell](/atom/grp.undecidable.novikov-boone).

[[#afar]]Mikhail Gromov steps back. From far away one cannot make out single letters, and what remains is a shape. *Count the tiles that can be reached with a given number of letters*, where $y$ may also be made backwards. With six, there are $176$ within $12$ letters and $677$ within $24$: at twice the distance nearly four times as many, as in the plane of Euclid. With seven, there are $288$ and $4616$, a little over sixteen times as many. {growth} There the number grows like the powers of a fixed number, and almost all of the world lies near its rim.

In 1987 Gromov calls a group with finitely many letters [*hyperbolic*](/atom/grp.hyperbolic.space) if from afar it is bent like this last one. Growth alone does not tell. What tells is [the triangles](/atom/grp.hyperbolic.thin): join three places by shortest walks, and every place on one side is within a fixed distance of at least one of the two other sides, however large the triangle is. For such groups Dehn's question has the best answer one could wish for. If a word does nothing and is not empty, then [some piece of it, no longer than a fixed bound, can be replaced by a shorter one](/atom/grp.hyperbolic.dehn) that has the same effect. So one shortens until nothing is left, or until one is stuck, and then one knows.

## 1995: four lines
@ What has this group to do with Fermat?

While some let groups grow without end, a very small one helped to settle the most famous question about numbers. It is ours.

[[#nine]]Take a plane in which the coordinates are only the three remainders on division by $3$. It has nine points, and *exactly four lines go through zero*. A table of two rows moves the points and leaves zero where it is, and if its determinant is not $0$, it carries lines to lines. There are $48$ such tables, and two different ones move the lines in the same way exactly if each is the other multiplied by $-1$. That makes $24$ moves of four lines: **all that there are.** {plane}

[[#curve]]This little plane lies in every curve $y^2=x^3+ax+b$ whose right side has three different roots, real or not. [The points of such a curve can be added](/atom/nt.elliptic.group), and among those with complex coordinates there are nine that give zero if one adds them three times. (Zero itself is one of them, a point at infinity. The picture draws a curve with real $a$ and $b$, and of the eight others it shows the two that are real. They are the points where the curve bends neither way.) On each of the four lines there are two points besides zero. They have the same $x$, and so there are four such numbers, the roots of
$$3x^4+6ax^2+12bx-a^2=0 .$$ {triple}
An equation of the fourth degree, its four roots, and at most $24$ moves. Lagrange could have written it down.

This group can be taken apart, as Galois saw, and that is what counts. Let $a$ and $b$ be rational. The nine points have coordinates that solve equations with rational coefficients, and the symmetries of such numbers, which keep sums, products and every rational number, carry the nine points to one another. So each symmetry gives one of the $48$ tables, though not every table need occur. And the $48$ can be written as complex tables with two rows, in which they multiply as before.

For such symmetries in the form of complex tables Robert Langlands and Jerrold Tunnell had proved a theorem around 1980. Suppose that no line through zero is kept by all of them, that they move the lines through zero as a group among our $24$ does, and that the table of complex conjugation, which turns every $u+iv$ into $u-iv$, has the determinant $-1$. Now take the field that the coordinates of the nine points generate. The tables depend only on what a symmetry does to this field. Its *algebraic integers* are the numbers in it that solve an equation with whole coefficients in which the highest power has the coefficient $1$. They form a ring. Choose in this ring a prime ideal $P$ that contains the prime $p$. For all but finitely many $p$ there is exactly one symmetry $\sigma$ of the field for which $\sigma(a)-a^p$ lies in $P$ for every algebraic integer $a$ of the field. It is called a *Frobenius element* of $p$. (Another prime ideal that contains $p$ may give another symmetry, but its table has the same sum along the diagonal.) The theorem says that for all but finitely many $p$ this sum is the coefficient number $p$ of a *modular form* of weight one, a function with a great deal of symmetry in the plane with more than one parallel.

[Here Andrew Wiles sets in](https://arxiv.org/abs/math/9407220), for the curves that misbehave at a prime in the mildest way only, the *semistable* ones. If not all the symmetries keep one and the same of the four lines, he climbs from the remainders modulo $3$ up to the whole curve. If they do, he looks at the remainders modulo $5$, where six lines go through zero. If one of these is kept too, the curve is one of those for which everything was known before. And if none is, he finds a second curve that looks the same modulo $5$ and for which one can begin with $3$, and so he comes to the first by way of the second. In the end every semistable curve with rational $a$ and $b$ comes from a modular form.

Now let $a^n+b^n=c^n$ with whole numbers, none of them $0$, and $n>2$. Then there would be such a solution also for $n=4$ or for $n=3$, which was excluded long before, or for a prime $n\ge5$. And then there would be a semistable curve that does not come from a modular form, as Gerhard Frey had suspected and Kenneth Ribet had proved. So there is none. The proof was printed in 1995, with a second paper that Wiles wrote with Richard Taylor.

Modulo $5$ one could not have begun in this way. Among the moves of the six lines are the $60$ that cannot be taken apart. {five} Where they occur, there was no theorem like that of Langlands and Tunnell to begin with.

## 2004: every piece
@ Which groups cannot be taken apart?

What can be taken apart was the key in 1832 and again in 1995. So what are the pieces that cannot, the simple groups, as Jordan called them? One would like to have a list of all finite ones.

In 1963 Walter Feit and John Thompson needed $255$ pages for its first line: a finite simple group has an even number of elements, or its size is a prime. An even number means that some move, other than doing nothing, is its own way back, and with such moves the search began. Hundreds of papers followed. In the 1980s the list was believed to be finished, but a part of the proof had never been written down. Michael Aschbacher and Stephen Smith closed the gap, and in 2004 Aschbacher could write down [the theorem](https://authors.library.caltech.edu/24909/1/ASCnams04.pdf). There are the groups of prime size, the even ways to rearrange five or more things, the groups of tables over finite fields with their relatives, and $26$ that belong to no row. The largest of these has about $8\cdot10^{53}$ elements.

So all pieces are known. But does one know a group if one knows its pieces? [[#fifteen]]Our $24$ moves come apart into $2$, $2$, $2$ and $3$. In the picture are the squares of *all groups with $24$ elements. There are fifteen, and every one of them has these four pieces.* {fifteen} Ours has the red frame, and its rows follow the moves that you make. The rows of each other square are moved meanwhile by an element of its own group. And from the single piece $2$, taken ten times, one can build [$49\,487\,367\,289$ different groups](https://www.tandfonline.com/doi/full/10.1080/00927872.2021.2006680).

"In practice the Extension Problem is too hard, except in special cases," Aschbacher says of putting them together. "It seems better not to look too closely at the general finite group, but instead when faced with a problem about finite groups, to attempt to reduce the problem or a related problem to a question about simple groups or groups closely related to simple groups." So one asks the pieces. And a piece, too, can be asked what it moves.

## What comes back
@ Is the group what it moves?

[[#wall]]Here are six of the things that our group has acted on, side by side, and every move is made by all at once.

Look at the four subgroups of size $3$. Each keeps one root in its place and turns the other three. So when a move carries the roots to new places, it carries these four subgroups in just the same way. The three subgroups of size $8$ belong to Lagrange's three values, for each of them is the eight moves that keep one value. {wall}

We began with four things and their moves. Then Cayley threw the things away and kept only the square of products. And from the square alone one can find the subgroups, let the group move them, and there they are again: **four things, moved in $24$ ways**. The four lines of 1995 are no others.

So a table says what a group is. To find out something about it, one lets it act, and often it brings along what it can act on.

## Around it
@ Where does the likeness stop?

Groups are found in other people's houses. With each neighbour they share something, and with each there is a point where the likeness stops.

- **Numbers.** The remainders $1,\dots,p-1$ on division by a prime form a group under multiplication, and Lagrange's theorem for the powers of one of them gives Fermat's. But if one takes $0$ back in, remainders can also be added, and how the two operations meet, this group cannot see.
- **Fields.** Between a field and the larger one that all roots of a polynomial generate, if they are all different, the fields match the subgroups of a finite group, one to one. Whether every finite group occurs, if one starts from the rational numbers, nobody knows.
- **Linear algebra.** The solutions of a system of linear equations, if there are any, are a coset. But every subspace has a partner that has only zero in common with it and with which it generates the whole space, and a subgroup need not have one. In the group of the four quarter turns, the half turn has none. {turn}
- **Geometry.** The shifts of a plane are a group, and the plane is a copy of it with no first point. Of a figure the group knows only what is symmetric about it.
- **Topology.** Loops in a space move [the sheets that lie above a point](/treatise/loops). Let the space be in one piece, and let near each point any two points be joined by a path that stays near, and each small loop be one that can be drawn together in the space. Then the ways in which the group can act on a set match the coverings of the space, if on both sides one does not tell apart what differs only by names. But two different spaces may have the same group, as a point and a sphere do.
- **Combinatorics.** As soon as one asks which necklaces are the same, a group has entered. Say that two are the same if one can be turned round into the other, without turning it over. Number the places of the beads. One counts, for each rotation, the ways to colour the numbered places that it leaves as they are. The average is the number of different necklaces {necklaces}, and nobody had to list them.
- **Logic.** Letters and laws are a language, and in it one can write down any calculation of a machine. That is why there are finitely many letters and laws for which no procedure can tell of every word whether it does nothing. But the sentences of logic also say "every" and "some", and no word in a group does.

## The parts
@ Where does one go in?

Each part of the subject is an argument of its own. Two of them are written.

::treatises

And there are more ways in. Groups in which the order of two moves never matters have a history of their own, through numbers, and so have the groups whose moves pass into one another without a jump, like all the turns of a ball.
