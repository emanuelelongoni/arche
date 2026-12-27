---
id: dev.cat.products.arrows.one-after-another
title: What must maps do before one can reason with nothing else?
status: draft
commission: the reading "what-maps-must-do" of the inquiry "through-maps" in docs/proposals/levels, lane categories of docs/commissions/first-readings/README.md
checks: dev.cat.products.arrows.one-after-another/checks/
mathematics: dev.cat.products.arrows.one-after-another/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

For a birthday one bakes $2$ cakes and $1$ loaf of bread, for a picnic $1$ cake and $3$ loaves. A cake takes $3$ eggs and $2$ cups of flour, a loaf takes $1$ egg and $4$ cups. How many eggs does a birthday take?

You find [$3 \cdot 2 + 1 \cdot 1 = 7$][^party]. In the same way a picnic takes $3 \cdot 1 + 1 \cdot 3 = 6$ eggs, and the flour is $8$ cups for a birthday and $14$ for a picnic. Look at what you have done. There were two tables, and you have made a third. The rows stand for eggs and cups on the left, for cakes and loaves in the middle:

$$\begin{pmatrix} 3 & 1 \\ 2 & 4 \end{pmatrix}\begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix} = \begin{pmatrix} 7 & 6 \\ 8 & 14 \end{pmatrix} .$$

[^party]: ![party]
  From a birthday to eggs there are two ways, one through cakes and one through loaves.

The table in the middle says what a birthday and a picnic need, one in each column. It is used first and stands on the right of the product. The table on the left says the same of a cake and a loaf. Such tables are called *matrices*.

If somebody had asked you to invent a multiplication of tables, you might have multiplied entry by entry. At the top left that gives $3 \cdot 2 = 6$. It counts the eggs in the cakes and forgets the loaf. What you did instead was to go along a row of the left table and down a column of the right one, to multiply in pairs, and to add. As a rule this looks like something that nobody would guess, and yet you did not have to be told it. It is the answer to a question: *which one table does the work of two, one after the other?*

::live cat-products/recipes

This question can be asked wherever one thing is done after another. How much can be said if one knows nothing else?

::drills tables

:::write guess line
Whatever it is that is done, "first this, then that" should obey some rules. Guess one or two of them in one line.
:::

## A table is a machine

Read a table with $n$ rows and $m$ columns as a machine. A column of $m$ numbers goes in, a column of $n$ numbers comes out:

$$\begin{pmatrix} 2 & 1 \\ 1 & 3 \end{pmatrix}\begin{pmatrix} x \\ y \end{pmatrix} = \begin{pmatrix} 2x + y \\ x + 3y \end{pmatrix} .$$

:::aloud
$A : m \to n$ | A, from m to n
:::

For $x$ birthdays and $y$ picnics one needs $2x + y$ cakes and $x + 3y$ loaves. We write $A : m \to n$ for such a table $A$. The number of its columns comes first, because that is what goes in.

Put in one birthday and no picnic, and the first column of the table comes out. Put in one picnic and no birthday, and you get the second column. So one can read off the table from what the machine does. *Two different tables of the same shape are two different machines.*

:::atom cat.examples.matrices | The product of two tables
Let $A : m \to n$ and $B : n \to p$ be tables of real numbers. There is exactly one table $BA : m \to p$ that does the work of first $A$ and then $B$. Its entry in row $i$ and column $j$ is

$$b_{i1}a_{1j} + b_{i2}a_{2j} + \cdots + b_{in}a_{nj} .$$
:::

There is no choice. Column $j$ of $BA$ must be what comes out when one puts in $1$ at place $j$ and $0$ elsewhere. From this $A$ makes its own column $j$, with the entries $a_{1j}, \dots, a_{nj}$. And $B$ makes from it a column with the entries of the formula. The table found in this way does the right thing for every other column too, for each machine turns sums into sums and multiples into multiples: what two parties need together is the sum of what each of them needs.

Now let a third table $C : p \to q$ say what an egg and a cup of flour cost in $q$ shops. Is $C(BA) = (CB)A$? With the formula this is a page full of sums. With machines there is nothing to calculate. Both sides do the same work: first $A$, then $B$, then $C$. The brackets only say which two tables we replaced by one first. And one work belongs to one table.

There is also a table $n \to n$ that does nothing. It has $1$ in the places $(1,1), (2,2), \dots$ and $0$ elsewhere.

:::pause
One *can* multiply tables entry by entry, if they have the same shape. Take the tables with two rows and two columns. Do the brackets matter then? Is there a table that changes nothing?
+++
The brackets do not matter, because they do not matter for numbers. And the table with four times the entry $1$ changes nothing. So no law speaks against this multiplication. It just does not answer our question.
:::

## What we have kept

We have argued with very little: there are things, there are arrows between them, and arrows can be put one after another. Let us keep just this and forget the tables.

:::atom cat.products.arrows | Categories
A *category* consists of *objects* and of *arrows*, each from one object to one object. We write $f : A \to B$ if $f$ goes from $A$ to $B$. Moreover

- for any two arrows $f : A \to B$ and $g : B \to C$ there is an arrow $g \circ f : A \to C$, their *composite*, read "first $f$, then $g$";
- for each object $A$ there is an arrow $1_A : A \to A$, its *identity*.

Two laws hold. For all $f : A \to B$, $g : B \to C$ and $h : C \to D$ [the brackets do not matter][^brackets]:

$$h \circ (g \circ f) = (h \circ g) \circ f ,$$

and $1_B \circ f = f = f \circ 1_A$ for every $f : A \to B$.
:::

[^brackets]: ![brackets]
  Whichever bow one takes, one has done first $f$, then $g$, then $h$.

:::aloud
$g \circ f$ | g after f: first f, then g
$1_A$ | the identity of A
:::

In our example the objects are the numbers $1, 2, 3, \dots$, and the arrows from $m$ to $n$ are the tables with $n$ rows and $m$ columns. In another example the objects are all [sets][^sets], and the arrows are the maps between them. An arrow always comes with the object where it begins and the object where it ends. The definition does not say what an object is made of, nor what an arrow does. It says only which arrow does the work of two.

[^sets]: All sets together [do not form a set](/atom/cat.size.russell). So we speak of "the objects" and do not ask for a set of them.

:::recall guess
Did you ask for more than the two laws, or for less?
:::

An arrow that does nothing is known only by what it does to others. Could an object have two of them?

:::atom cat.iso.identity-unique | One object, one identity
If an arrow $i : A \to A$ satisfies $i \circ f = f$ for every arrow $f$ that ends at $A$, then $i = 1_A$.
:::

Take $f = 1_A$. Then $i \circ 1_A = 1_A$. But $i \circ 1_A = i$, because $1_A$ changes nothing either. So $i = 1_A$. You may [have seen this before][^met].

[^met]: *The same argument.* This is how one shows that [a group has only one identity](/read/dev.grp.foundations.units-of-a-monoid.undo): let the two candidates meet in one product. The identity of a group is also called its neutral element. There every two elements can be multiplied. Here one needs that $i$ and $1_A$ begin and end at the same object.

::drills laws

## Two checks are enough

Most categories that one meets are made of sets with some structure, and of those maps that respect it. For them the two laws cost nothing. If $f$, $g$, $h$ are maps, then $h \circ (g \circ f)$ and $(h \circ g) \circ f$ both send $x$ to $h(g(f(x)))$. An equation cannot go wrong. The only thing that can go wrong is that an arrow is *missing*.

:::atom cat.examples.concrete-laws | Allowed maps
Let some objects be given, and for each a set. For any objects $A$ and $B$ let it be said which maps from the set of $A$ to the set of $B$ are *allowed*. Suppose that

1. the identity map of each object is allowed from it to itself;
2. if $f$ is allowed from $A$ to $B$ and $g$ from $B$ to $C$, then $g \circ f$ is allowed from $A$ to $C$.

Then the objects form a category, with the allowed maps as arrows. An arrow is a map together with its two objects, so the same map between other objects is another arrow.
:::

The second check cannot be avoided. The first almost cannot. If the identity map is not allowed, some other map may still do its work: on the real numbers, the map $x \mapsto 0$ alone is a category with one arrow. This is rare, and we shall look out for it.

Here are some. The second check takes one line each time.

- *Groups and homomorphisms.* $g(f(xy)) = g(f(x)f(y)) = g(f(x))\,g(f(y))$.
- *Vector spaces over the real numbers and linear maps*, the maps that turn sums into sums and multiples into multiples. The line is the same as for groups.
- *Ordered sets and maps that keep the order.* If $x \le y$, then $f(x) \le f(y)$, and so $g(f(x)) \le g(f(y))$.
- *[Spaces](/read/dev.top.limits.continuity.open-sets-only) and continuous maps*, for which the points that land in an open set always form an open set. If $W$ is open, the points that $g$ sends into $W$ form an open set $V$, and those that $f$ sends into $V$ form an open set again. They are the points that $g \circ f$ sends into $W$.

In each of these subjects such a line is among the first exercises, and it looks like a formality. Now one sees what it is good for. Whoever has written it may reason with arrows, and whatever is proved from the two laws alone holds in all these subjects at once.

:::pause no
Take all sets, and as arrows the maps that are *not* one-to-one, or *injective*. Is this a category?
+++
The identity maps are missing, since they are one-to-one. Nothing else can stand in for them. A set with a single element has no arrow to itself at all, because its only map to itself is one-to-one.

The maps that are one-to-one do form a category. So do the *bijective* ones, which are one-to-one and reach every element.
:::

::drills checks

## Arrows that are not maps

Nobody said that an arrow must send something somewhere. Let some people speak some languages, and let some languages be spoken in some towns. [Who can talk to somebody in which town?][^languages]

[^languages]: ![languages]
  The first person can talk to somebody in the town $u$ through $p$ and through $q$. The second speaks only $r$, which nobody speaks in these towns.

A *relation* from a set $A$ to a set $B$ is a choice of pairs $(a, b)$, with any number of pairs for one $a$, or none. As an arrow it comes with the two sets.

:::atom cat.examples.relations | Relations one after another
Let $R$ be a relation from $A$ to $B$, and $S$ a relation from $B$ to $C$. The composite $S \circ R$ consists of all pairs $(a, c)$ for which there is some $b$ in $B$ with $(a, b)$ in $R$ and $(b, c)$ in $S$. With the pairs $(a, a)$ as identities, sets and relations form a category.
:::

Compare this with the cakes. There one goes through everything in the middle, *multiplies* along each way and *adds* the ways up. Here one goes through everything in the middle, says *and* along each way and *or* between the ways. This is more than a likeness. Let the sets be finite, and write a relation from $A$ to $B$ as a table with a column for each $a$ and a row for each $b$. Put $1$ where the pair belongs to the relation, and $0$ elsewhere. Then the product, with the table of $S$ on the left and the table of $R$ on the right, counts the ways through the middle. The composite consists of the places where the count is not $0$.

One can go further and forget more. Take the numbers $1, 2, 3, \dots$, with one arrow from $a$ to $b$ if $a \le b$, and none otherwise. Such an arrow sends nothing anywhere. It is just the fact that $a \le b$.

:::atom cat.order.thin | An order is a category
Let $\preccurlyeq$ be a relation on some objects. Take one arrow from $a$ to $b$ if $a \preccurlyeq b$, and no other arrows. These are the arrows of a category exactly when

- $a \preccurlyeq a$ for every $a$;
- if $a \preccurlyeq b$ and $b \preccurlyeq c$, then $a \preccurlyeq c$.
:::

:::aloud
$a \preccurlyeq b$ | a comes before b
:::

Such a relation is called a *preorder*. Two different objects may each stand before the other. The first condition provides the identities and the second the composites. And the laws? Two arrows from $a$ to $d$ are always equal, because there is at most one. So every equation holds by itself.

Conversely, in every category the objects are ordered in this loose sense by the words "there is an arrow from $A$ to $B$". So a category is like an order that remembers more. An order knows *whether* one gets from $A$ to $B$. A category knows *in which ways*.

::drills not-maps

## Must one say how arrows are composed?

For maps nobody has to choose what $g \circ f$ is, and in an order there is only one candidate. So perhaps a list of all arrows, with their beginnings and ends, always decides the rest.

:::pause
Take a single object and two arrows from it to itself, the identity $1$ and another arrow $a$. Which of the four composites are forced, and what can the others be?
+++
$1 \circ 1 = 1$, $1 \circ a = a$ and $a \circ 1 = a$ are forced. Only $a \circ a$ is open. It is an arrow of the list, so it is $1$ or $a$.
:::

:::atom cat.group.composition-is-data | Is a list of arrows enough?
*"Whoever knows the objects, the arrows with their ends, and the identities knows the category."*

Take one object with the arrows $1$ and $a$. [Both $a \circ a = 1$ and $a \circ a = a$ give a category][^tables]. For the first rule read $a$ as the number $-1$, for the second as the number $0$. Then composing is multiplying, and the laws hold because they hold for numbers. In the first category $a$ can be undone, by doing it once more. In the second no arrow after $a$ gives $1$.
:::

[^tables]: ![tables]

::live cat-products/own-table

So how arrows are composed is part of the category, like the arrows themselves. The cooks show it too. Take only the tables with two rows and two columns, as arrows from one object to itself. Rows times columns gives one category, and entry by entry gives another. There even the identities differ.

A category with a single object is worth a second look. Its arrows can all be composed with each other, the brackets do not matter, and there is an identity. If the arrows form a set, this is a [monoid][^monoid]. All its life is in the composition, and the one object says nothing. In an order the composition is forced, and everything lies in which arrows there are. [Every category has something of both][^ends].

[^monoid]: A set with an operation such that $(ab)c = a(bc)$, and with an element $e$ such that $ea = a = ae$. [For example](/read/dev.grp.foundations.units-of-a-monoid.undo) the whole numbers with multiplication.

[^ends]: ![ends]
  On the left one object and five arrows besides the identity. On the right the order of $1, 2, 3, 4$, without its identities.

::drills data

:::write whole-proof proof | The laws for tables, without a sum
Two tables of the same shape that do the same work are equal, and for tables $A : m \to n$ and $B : n \to p$ the table $BA$ does the work of first $A$, then $B$. Use only this, and the table $I_n$ that leaves every column of $n$ numbers as it is. Prove that $C(BA) = (CB)A$ for $C : p \to q$, and that $I_nA = A = AI_m$. Say each time what comes out for a column that is put in.
+++ hint
Put a column $v$ into both sides.
+++
Let $v$ be a column of $m$ numbers. The machine $C(BA)$ first does the work of $BA$, which is first $A$ and then $B$. So out of $v$ comes first $Av$, then $B(Av)$, and then $C(B(Av))$. The machine $(CB)A$ first makes $Av$, and then does the work of $CB$, which makes $C(B(Av))$. Both do the same to every $v$, and they have the same shape, with $q$ rows and $m$ columns. So they are equal.

$I_nA$ makes $Av$ and then leaves it as it is. $AI_m$ leaves $v$ as it is and then makes $Av$. So both do the work of $A$, and have its shape.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- When a rule looks arbitrary, ask which question it answers. Rows times columns answers: which one table does the work of two?
- An equation that is a page of sums for tables may be free for maps.
- For sets with structure, check the identity and the composite of two allowed maps. Nothing else can go wrong.
- An order says whether one gets from $A$ to $B$. A category says in which ways, and which ways are the same.
- How arrows are composed is part of a category. Ask for it, because the list of arrows need not decide it.
:::

## Problems

::problem x.cat.maps.is-it-a-category

In the next problem $\bullet$ may be any thing at all. The *opposite* of a category has the same arrows with their ends exchanged, and so it composes them in the other order.

::problem x.cat.group.one-object

:::write trips proof | Trips of ten roads
There are two towns, $X$ and $Y$. One road leads from $X$ round a lake back to $X$, one road leads from $X$ to $Y$, and one from $Y$ to $X$. All are one-way. In how many ways can one travel from $X$ to $X$ along ten roads, if a road may be used again and again? Find the number with a table, and prove for any number of towns that your method is right.
+++ hint
Put into row $i$ and column $j$ the number of roads from the town $j$ to the town $i$. What does the product $A^2 = AA$ of this table with itself count? And $A^3 = AA^2$?
+++ hint
$A^{10} = A^5A^5$.
+++
Let $A$ be the table whose entry $a_{ij}$ is the number of roads from the town $j$ to the town $i$. *The entry of $A^n$ in row $i$ and column $j$ is the number of trips of $n$ roads from $j$ to $i$.* For $n = 1$ this is the definition. Suppose it holds for $n$. A trip of $n + 1$ roads from $j$ to $i$ is a trip of $n$ roads from $j$ to some town $k$, and then a road from $k$ to $i$. For each $k$ there are as many of these as the product of $a_{ik}$ and the number of trips from $j$ to $k$. Adding over all $k$ gives the entry of $AA^n = A^{n+1}$.

Here $A = \begin{pmatrix} 1 & 1 \\ 1 & 0 \end{pmatrix}$, with $X$ first. One finds $A^2 = \begin{pmatrix} 2 & 1 \\ 1 & 1 \end{pmatrix}$, $A^4 = \begin{pmatrix} 5 & 3 \\ 3 & 2 \end{pmatrix}$ and $A^5 = \begin{pmatrix} 8 & 5 \\ 5 & 3 \end{pmatrix}$. The entry of $A^5A^5$ at the top left is $8 \cdot 8 + 5 \cdot 5 = 89$. So there are $89$ trips.

That we could take five roads and five roads, and not one road after another, is the law about brackets.
:::

:::write chances proof | Tables of chances
Call a table with real entries a *table of chances* if no entry is negative and the numbers in each column add up to $1$. For example, the columns stand for today's weather, the rows for tomorrow's, and the entries for the chances. Show that the numbers $1, 2, 3, \dots$ with the tables of chances as arrows form a category. How many arrows are there from $m$ to $1$?
+++ hint
The laws hold for all tables. What is left to check?
+++ hint
Add up the entries of column $j$ of $BA$, and change the order in which you add.
+++
Composing is multiplying tables, and there the laws hold. So we need only that the identities and the products are tables of chances. The identity table has one $1$ in each column and $0$ elsewhere. Let $A : m \to n$ and $B : n \to p$ be tables of chances. The entries of $BA$ are sums of products of numbers that are not negative, so they are not negative. The sum of column $j$ of $BA$ is the sum of all $b_{ik}a_{kj}$ over $i$ and $k$. For a fixed $k$ the $b_{ik}$ add up to $1$, and $a_{kj}$ is left. And the $a_{kj}$ add up to $1$.

An arrow from $m$ to $1$ has one row, and each column has the sum $1$. So all its entries are $1$, and there is exactly one.
:::
