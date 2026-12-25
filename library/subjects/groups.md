---
title: Groups
question: What does a group act on?
subject: Mathematics
tree: groups
needs: >-
  You need no group theory. The words subgroup and coset are used before they are explained: [what a subgroup is](R:dev.grp.order.closure-operator.rubber-band), and [why its cosets have one size](R:dev.grp.cosets.lagrange.equal-cosets). Each treatise says what it needs itself. This page tells what happened and proves nothing: the proofs belong to the parts.
---

A group is a stock of moves. One can make a move, take it back, and make one after another, and each time it is a move from the stock. But moves of what?

The answer has changed again and again in a hundred and forty years, and many parts of the subject began with one of the changes. This page follows them, with one group that never changes: *the $24$ ways to put four things into four places*.

[[two|Exchange two]] [[both|Exchange both pairs]] [[three|Move three round]] [[four|Move all four round]]

Press one of the moves, here or below the picture, at any place on this page. Whatever the group acts on will move.

## 1771: the roots of an equation
@ How many values can an expression take?

An equation of the fourth degree has four roots, and nobody can tell them apart by looking at the equation. Joseph-Louis Lagrange asks what becomes of an expression when the roots change places. Take
$$x_1x_2+x_3x_4 .$$
There are $24$ ways to change the places, but the expression takes only three values, for it asks only which root stands with which. The picture shows the three. Each comes from $8$ of the $24$ moves, and $3\cdot8=24$.

He sees that this is always so: [the number of values divides $1\cdot2\cdots n$](https://archive.org/details/oeuvresdelagrang03lagr). There is no group yet. There is only a number, and the discovery that it divides another. Three values satisfy an equation of the third degree, and that one can be solved. So one climbs down from four roots to three.

The treatise [The same number over every point](/treatise/table) begins here.

## 1832: the group decides
@ When can an equation be solved?

[[#apart]]For Évariste Galois every equation has its group, and what one can do with the equation is written in it. He asks whether [the group can be taken apart](https://www.gutenberg.org/ebooks/40213): whether it has a subgroup whose left and right cosets are the same. If so, there is the subgroup, and there is a group of pieces. One goes on with both.

The $24$ moves come apart like this. They fall into two halves, each half into three parts, each part into two, and each of these into two. The sizes $2,3,2,2$ are all prime, and so an equation of the fourth degree can be solved with square roots and a cube root, and arithmetic between them.

[[#five]]With five roots there are $120$ moves. They fall into two halves of $60$, and there it ends. The group of $60$ cannot be taken apart, and for the general equation of the fifth degree there is no such formula. He adds without proof that $5\cdot4\cdot3$ is the smallest size of a group that cannot be taken apart, unless its size is prime. He was twenty, and it was the night before the duel.

## 1854: anything at all
@ What is left when one forgets what is moved?

[[#symbols]]Arthur Cayley no longer says what is moved. "A set of symbols, $1,\alpha,\beta,\dots$, all of them different, and such that the product of any two of them (no matter in what order), or the product of any one of them into itself, belongs to the set, [is said to be a *group*](https://archive.org/details/collmathpapers02caylrich)." He writes the products in a square, and every row and every column contains all the symbols.

The picture is the square of our $24$ moves, with a colour for each. It looks as if the group had nothing left to act on. But look at what a move does to it. It carries the rows to one another. **A group can always act on itself.**

Now two groups can be the same though they move different things. So one can ask how many there are of each size, and Cayley begins the list.

## 1870: letters in blocks
@ What moves as a whole?

[[#blocks]]Camille Jordan gives [a whole treatise](https://archive.org/details/traitdessubsti00jorduoft) to groups of substitutions of letters. To each equation, he says, corresponds a group in which its essential features are mirrored. Three questions stand out in it: whether each letter can be carried to each, whether the letters can be packed into blocks that move as wholes, and whether the group is simple, that is, cannot be taken apart.

Four roots have six pairs. A pair and the pair of the two others make a block. Whatever move one makes, *the blocks stay whole*. There are three of them, and they move as Lagrange's three values did.

And four of the $24$ moves leave every block in its place: to do nothing, and to exchange two pairs, in the three ways in which one can. So the blocks find a subgroup that may be divided out. It is the part of size four that Galois came to.

The treatise [Every order once](/treatise/bells) is on moves of letters.

## 1872: its own parts
@ What does one prime see?

[[#prime]]Nobody has given the group anything new to act on, and yet there is something. It has subgroups, and it can move those: to make a move, then a move of the subgroup, and then to take the first one back.

Ludwig Sylow shows that for the highest power of a prime that divides the size of a group there are subgroups of that size, and that the group carries each of them to each. Here $24=8\cdot3$. For the prime $2$ there are three subgroups of size $8$. For the prime $3$ there are four of size $3$. *Their number leaves the remainder $1$ on division by the prime*, and it divides the rest of the size: $3$ divides $3$, and $4$ divides $8$.

"No considerable progress in the theory, as apart from its applications, was made till the appearance in 1872 of Herr Sylow's memoir," [writes William Burnside](https://www.gutenberg.org/ebooks/40395) in 1897.

## 1897 and 1911: vectors
@ What do matrices say about a group?

[[#vectors]]In the same preface Burnside explains why his book often represents a group by permutations and never by matrices: "it would be difficult to find a result that could be most directly obtained by the consideration of groups of linear transformations".

Fourteen years later he writes a new preface. The reason he gave, he says, "no longer holds good. In fact it is now more true to say that for further advances in the abstract theory [one must look largely to the representation of a group as a group of linear substitutions](https://archive.org/details/theoryofgroupsof0000wbur_z2s4)." It is rare that an author takes a sentence back so plainly, at the front of the same book.

What had happened? Georg Frobenius had founded the theory of characters in 1896. Put the four roots at the corners of a tetrahedron. Then each of the $24$ moves is a rotation or a reflection of space, or one after the other, and has a matrix. [[#sums]]Of its nine numbers keep one, the sum along the diagonal. Here it is the number of corners that stay, less one: $3$, $1$, $0$ or $-1$. Square the $24$ sums and add. The result is $24$. From this alone Frobenius' theory reads that *no line and no plane through the centre is kept by all the moves*. One number for each move, and it knows that.

## What comes back
@ Is the group what it moves?

[[#wall]]Here are all of them together, and every move is made by all at once.

Look at the four subgroups of size $3$. Each keeps one root in its place and turns the other three. So when a move carries the roots to new places, it carries these four subgroups in just the same way. The three subgroups of size $8$ belong to Lagrange's three values, for each of them is the eight moves that keep one value.

We began with four things and their moves. Then Cayley threw the things away and kept only the square of products. And from the square alone one can find the subgroups, let the group move them, and there they are again: **four things, moved in $24$ ways**.

So a table says what a group is. To find out something about it, one lets it act, and often it brings along what it can act on.

## Around it
@ Where does the likeness stop?

Groups are found in other people's houses. With each neighbour they share something, and with each there is a point where the likeness stops.

- **Numbers.** The remainders $1,\dots,p-1$ on division by a prime form a group under multiplication, and for it Lagrange's theorem is Fermat's. But remainders can also be added, and how the two operations meet, a group cannot see.
- **Fields.** Between a field and the larger one that all roots of a polynomial generate, if they are all different, the fields match the subgroups of a finite group, one to one. Whether every finite group occurs, if one starts from the rational numbers, nobody knows.
- **Linear algebra.** The solutions of a system of linear equations, if there are any, are a coset. But every subspace has a partner that fills up the rest without overlapping it, and a subgroup need not have one.
- **Geometry.** The shifts of a plane are a group, and the plane is a copy of it with no first point. Of a figure the group knows only what is symmetric about it.
- **Topology.** Loops in a space move [the sheets that lie above a point](/treatise/loops). Whether the group then tells everything depends on the space near each point, and of this it knows nothing.
- **Combinatorics.** As soon as one asks which necklaces are the same, a group has entered. It says how many there are, and gives no list.
- **Logic.** A group can be given by finitely many letters and laws, and there is one for which no procedure decides which words the laws make equal to one.

## The parts
@ Where does one go in?

Each part of the subject is an argument of its own. Two of them are written.

::treatises

How groups are put together from smaller ones, abelian groups, and infinite groups seen from far away have no place in the account above. They have histories too, through numbers and through geometry.
