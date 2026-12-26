---
level: subject
unit: groups
title: Groups
question: What does a group act on?
---
To each element of a group belongs a way of moving something about, and one says that the group *acts* on it. What is this something? The answer has changed again and again in a hundred and forty years, and many parts of the subject began with one of the changes.

## 1771 | On the roots of an equation

@ uniform-fibres
Lagrange permutes the roots of an equation and counts how many values an expression takes. For four roots, $x_1x_2 + x_3x_4$ takes three. There is no group yet. There is only a number, and the discovery that it divides $1 \cdot 2 \cdots n$.[^lagrange]

[^lagrange]: J.-L. Lagrange, *Réflexions sur la résolution algébrique des équations*, art. 97, Œuvres III, pp. 370–371. [The volume](https://archive.org/details/oeuvresdelagrang03lagr)

## 1832 | On the roots, and the group decides

@ quotients apart simple
For Galois every equation has its group, and what one can do with the equation is written in it. He asks whether it has a subgroup whose left and right cosets are the same, so that the group can be taken apart into the subgroup and the pieces. If at the end all pieces are of prime size, the equation can be solved by radicals, that is, by arithmetic and roots of any degree; if not, not. And he adds, without proof, that the smallest group that cannot be taken apart, unless its size is prime, has $5 \cdot 4 \cdot 3$ elements.[^galois]

From these two pages come three parts of the subject: which subgroups may be divided out, how a group comes apart, and what is left when it does not.

[^galois]: É. Galois, letter to Auguste Chevalier, 29 May 1832, *Œuvres mathématiques*, Paris 1897, pp. 25–26. [The text](https://www.gutenberg.org/ebooks/40213)

## 1854 | On anything at all

@ first-words words gallery
Arthur Cayley no longer says what is moved. His symbols are still operations, but on what they operate is left open. "A set of symbols, $1, \alpha, \beta, \dots$, all of them different, and such that the product of any two of them (no matter in what order), or the product of any one of them into itself, belongs to the set, is said to be a *group*." He writes the products in a square table, and sees that every row and every column contains all the symbols. In a footnote he says whose idea it was: it is due to Galois, and marks "an epoch in the progress of the theory of algebraical equations".[^cayley]

Now two groups can be the same though they move different things. So one can ask how many there are of a given size, and Cayley begins the list. One can also write down laws and ask which group they make.

[^cayley]: A. Cayley, *On the theory of groups, as depending on the symbolic equation $\theta^n = 1$*, Philosophical Magazine 7 (1854), pp. 40–47; Collected Papers II, pp. 123–130. [The volume](https://archive.org/details/collmathpapers02caylrich)

## 1870 | On letters, for the sake of equations

@ permutations uniform-fibres
Camille Jordan gives a whole treatise to groups of substitutions. To each equation, he writes in the preface, corresponds a group *dans lequel se reflètent ses caractères essentiels*, in which its essential features are mirrored. To solve equations by radicals now appears as only "the first link in a long chain of questions", and under all of them lies the theory of substitutions, which he finds still little advanced. Three ideas begin to stand out in it: whether the letters can be packed into blocks that move as wholes, whether each letter can be carried to each, and whether the group is simple, that is, cannot be taken apart.[^jordan]

[^jordan]: C. Jordan, *Traité des substitutions et des équations algébriques*, Paris 1870, preface, pp. V–VIII. The second quotation is translated from *le premier anneau d'une longue chaîne de questions*. [The book](https://archive.org/details/traitdessubsti00jorduoft)

## 1872 | One prime at a time

@ at-a-prime
"No considerable progress in the theory, as apart from its applications, was made till the appearance in 1872 of Herr Sylow's memoir." So writes William Burnside, looking back.[^b1897] Today his theorem says that for every power of a prime that divides the order of a finite group there is a subgroup of that size, and one proves it by letting the group move its own subsets and subgroups.

[^b1897]: W. Burnside, *Theory of Groups of Finite Order*, Cambridge 1897, preface, p. v. [The text](https://www.gutenberg.org/ebooks/40395)

## 1897 and 1911 | On vectors

@ representations matrices
In the same preface Burnside explains why his book often represents a group by permutations, and never by matrices: "it would be difficult to find a result that could be most directly obtained by the consideration of groups of linear transformations".

Fourteen years later he writes a new preface. The reason he gave, he says, "no longer holds good. In fact it is now more true to say that for further advances in the abstract theory one must look largely to the representation of a group as a group of linear substitutions."[^b1911] Frobenius had founded the theory of characters, which is about groups of matrices, in 1896, a year before the first preface. Between the two editions he carried it further, and Burnside came to its main results by a way of his own. The second edition has five chapters on it.

It is rare that an author takes a sentence back so plainly, at the front of the same book.

[^b1911]: Second edition, 1911, preface. On Frobenius see the note there on p. 269. [The book](https://archive.org/details/theoryofgroupsof0000wbur_z2s4)

## What the changes have in common

One could think that the things a group moves are its applications, and that the group itself is the table. Cayley's paper allows one to think so. But more than once a question about the group itself was answered by giving the group something new to move: its own subsets, or vectors. The table says what a group is. To find out something about it, one lets it act.

## What is not told here

@ together abelian from-afar
Three parts of the subject have no place in this account: how groups are put together from smaller ones, abelian groups, and infinite groups seen from far away. They have histories too, through numbers and through geometry. We have not read their sources yet.

## Around it

Groups are always found in somebody else's house. With each neighbour they share something, and with each there is a point where the likeness stops.

- **Numbers.** The remainders $1, \dots, p-1$ on division by a prime form a group under multiplication, and for it Lagrange's theorem is Fermat's. But remainders can be added too, and how the two operations meet, a group cannot see. `division`
- **Fields.** Between a field and the larger one that all the roots of a polynomial generate, if they are all different, the fields match the subgroups of a finite group, one to one. Whether every finite group occurs, if one starts from the rational numbers, nobody knows. `galois`
- **Linear algebra.** The solutions of a system of equations, if there are any, are a coset. But every subspace has a partner that fills up the rest without overlapping it, and a subgroup need not have one. `complements`
- **Geometry.** The shifts of a plane are a group, and the plane is a copy of it with no first point. Of a figure, the group knows only what is symmetric about it. `plane-motions`
- **Topology.** Loops in a space move the sheets that lie above a point. Whether the group then tells everything depends on the space near each point, and of this it knows nothing. `coverings`
- **Combinatorics.** As soon as one asks which necklaces are the same, a group has entered. It says how many there are, and gives no list. `orbit-counting`
- **Logic.** A group can be given by finitely many letters and laws, and there is one for which no procedure decides which words the laws make equal to one. `undecidable-words`
- **Categories.** A group is a category with one object in which every arrow can be undone. What is true of all categories says little about the number sixty. `arrows`
