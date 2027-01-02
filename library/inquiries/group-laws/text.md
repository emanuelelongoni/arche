title: The fourth corner
question: What do the laws of a group already force?
design: group-laws
needs: shuffles of a few things, remainders, letters that stand for unknown elements; a continuous map in one chapter
colour: #4f2170
form: chapters

# A torn table
@ How much of a table can be lost?

An old sheet of paper turns up. On it stands a square of six rows and six columns, filled with six letters. The edge is torn off, so nobody knows any more what the rows and the columns were called. Water has washed away most of the letters too.

Only one thing is known. It was the table of a *group*: a small world of six things in which any two can be combined, and row by column the table said what came out.

:::piece torn
:::

*Choose an empty field and say which letter stood there.* In each row and in each column every letter occurs once, as in a puzzle from the newspaper. That helps a little. Soon it helps no longer, and then one needs something better.

Here is the something. Take two rows and two columns. They cross in four fields, the corners of a rectangle. If two such rectangles have the same letters in three corresponding corners, then they have the same letter in the fourth.

:::answer 0
A first answer, however rough. **What do the laws of a group already force?** Why should three corners know the fourth, although nobody knows the names of the rows?
:::

## Why three corners are enough

A group is a set in which any two elements $x, y$ have a product $xy$, with three laws. The brackets do not matter: $(xy)z = x(yz)$. There is an element $1$ with $1x = x = x1$. And each $x$ has an inverse $x^{-1}$ with $xx^{-1} = 1 = x^{-1}x$. Shuffles of cards are an example: $xy$ means first $y$, then $x$.

:::try corner
Let the two rows belong to the unknown elements $r$ and $s$, and the two columns to $c$ and $d$. So the corners are
$$\begin{array}{c|cc} & c & d \\ \hline r & rc & rd \\ s & sc & sd \end{array}$$
Calculate $sd$ from the other three, without using $r, s, c$ or $d$ alone.
+++ A hint
In $sc$ the $c$ is a nuisance. Which of the three corners can take it away?
+++ Another hint
Look at $(rc)^{-1}$. It is $c^{-1}r^{-1}$, for $c^{-1}r^{-1}rc = 1$.
+++ Ours
$$(sc)(rc)^{-1}(rd) = s\,c\,c^{-1}\,r^{-1}\,r\,d = sd .$$
Everything unknown cancels.
:::

:::law The fourth corner
In the table of a group let two rows and two columns meet in the corners $x, y$ (above) and $z, w$ (below). Then $w = zx^{-1}y$. So three corners determine the fourth, wherever the rectangle lies.
:::

The margins are not needed. This is the odd thing: the elements $r, s, c, d$ have disappeared from the formula, and with them every reason to know their names.

:::try overlapping
In the table of a group stand somewhere the two rectangles
$$\begin{array}{cc} A & B \\ C & D \end{array} \qquad \begin{array}{cc} D & C \\ E & A \end{array}$$
Somebody says that they have seen a third one in the same table. There $E$ and $A$ stood above, and $B$ stood below $E$. They have forgotten which letter stood below $A$. Which would it have to be? And can they be right?
+++ A hint
Write down three equations, and express everything by few letters.
+++ Another hint
From the second rectangle $A = ED^{-1}C$. So $E^{-1}A = D^{-1}C$. And what we look for is $B(E^{-1}A)$.
+++ Ours
We look for $w = BE^{-1}A$. The second rectangle says $A = ED^{-1}C$, so $E^{-1}A = D^{-1}C$ and $w = BD^{-1}C$.

The first says $D = CA^{-1}B$, so $D^{-1} = B^{-1}AC^{-1}$. Then
$$w = B\,B^{-1}AC^{-1}\,C = A .$$
The letter would be $A$ again. But $A$ stands above it in the same column, and in a column no letter comes twice. So the two rows would be one and the same row. There is no such third rectangle.

The first two rectangles say this already. From the first one $B = AC^{-1}D$, and from the second one $E = AC^{-1}D$. So $E = B$. *Two of the letters are the same thing.* Letters can be forced to coincide, and we shall meet that again.
:::

:::read R:dev.grp.foundations.cayley-table-latin.each-once | Why does each element stand once in every row of a group table?
The rule from the newspaper puzzle, and what it can and cannot do.
:::

# Without names
@ Can the rule of the corners replace the laws?

Two rules hold in the table with its margins torn off.

*Once in each line.* Every letter stands once in every row and once in every column.

*The fourth corner.* Two rectangles that agree in three corners agree in the fourth.

Suppose you find a square of letters with these two properties. Nobody says that it comes from a group. Must it?

One would need names for the rows and the columns. Here is a bold way to get them. Pick any field. Its letter shall be called $1$. Its row names the columns: each column gets the name that stands in this row. Its column names the rows in the same way. Now the square is a table: $x \cdot y$ is the letter in the row called $x$ and the column called $y$.

:::piece names
:::

*Press a field.* The piece tries all triples and counts how often $(xy)z$ and $x(yz)$ differ. Then press another field, as far away as you like. There are thirty-six possible choices of $1$, and it is hard to believe that all of them work.

:::try associative
Prove it. A square has the two properties, and a field is chosen as described. Show that $1x = x = x1$ for all $x$, that every $x$ has an inverse, and that $(xy)z = x(yz)$.
+++ A hint
The first two parts come from the choice of the names and from "once in each line". For the third look for two rectangles, one with the corner $(xy)z$ and one with the corner $x(yz)$.
+++ Another hint
Take the rows $1$ and $x$ with the columns $y$ and $yz$. Then take the rows $y$ and $xy$ with the columns $1$ and $z$.
+++ Ours
In the row called $1$ stands in the column $y$ the letter $y$, because this is how the column got its name. So $1y = y$, and in the same way $x1 = x$. In the row $x$ the letter $1$ stands somewhere, say in the column $y$: then $xy = 1$. In the column $x$ it also stands somewhere, so $y'x = 1$ for some $y'$. Once the brackets do not matter, $y' = y'(xy) = (y'x)y = y$.

Now the brackets.
$$\begin{array}{c|cc} & y & yz \\ \hline 1 & y & yz \\ x & xy & x(yz) \end{array} \qquad \begin{array}{c|cc} & 1 & z \\ \hline y & y & yz \\ xy & xy & (xy)z \end{array}$$
The two rectangles agree in three corners. So they agree in the fourth. (If $x = 1$ or $z = 1$, one of them has two equal rows or columns. But then there is nothing to show.)
:::

:::law Corners are enough
A finite square with at least one field, in which every letter stands once in each row and once in each column, is the table of a group, for some names of its rows and columns, if and only if two rectangles that agree in three corners always agree in the fourth. Then every field may be chosen as the place of $1$.
:::

The law that seems the least visible of the three, the one about brackets, is a statement about rectangles. Mathematicians have known it [for more than a century](https://arxiv.org/abs/math/0701697).

## Is this a strong demand?

:::try four
Try to fill a square of four rows and four columns with four letters, each once in every line, so that the rule of the corners *fails*.
+++ A hint
Choose the letters $1, a, b, c$, and let the first row and the first column be $1, a, b, c$, as you may. What can stand in the field in the row $a$ and the column $a$?
+++ Another hint
If $aa = 1$, then $ab$ is not $a$, not $b$ and not $1$. So the row $a$ is known. If $aa = b$, look at $ac$.
+++ Ours
You will not succeed. Exchanging rows, exchanging columns and renaming letters does not disturb the rule. So one may assume the first row and the first column to be $1, a, b, c$.

*Suppose $aa = bb = cc = 1$.* Then $ab$ is neither $1$, $a$ nor $b$, so $ab = c$, and likewise for the other products of two different letters. There is one such square.

*Suppose one of the squares is not $1$, say $aa = b$.* Then $ac$ is not $a$, $b$ or $c$, so $ac = 1$, and $ab = c$. In the same way $ca = 1$ and $ba = c$. Then $bb$ is not $b$, $c$; and $bc$ is not $b$, $c$ or $1$, so $bc = a$ and $bb = 1$. Likewise $cb = a$, and $cc = b$. There is one such square again, and by naming the letters otherwise one gets three of this kind.

The first is the table of two switches, the second that of a clock with four hours. Both are groups. *With four letters the rule of the corners costs nothing.*
:::

With five letters it costs a lot. If one keeps the first row and the first column in order, there are $56$ squares with five letters, and $6$ of them obey the rule. With six letters there are $9408$, and only $80$ obey. Groups are rare among squares. But a group is never spoiled by a different choice of the field for $1$, and never by losing its margins. (Only the names must be chosen as we did it, by the row and the column of $1$. With other names in the margins the same square need not obey the law of the brackets.)

:::read R:dev.grp.actions.torsor.points-without-origin | What is left of a group when nobody knows where the origin is?
The square without names is one side of this. The hours of the day are another.
:::

## One operation is enough

Here is a second way to say less. We began with a product, an element $1$ and inverses. Suppose somebody can only *divide*. For whole numbers with addition this is the difference $x - y$. In a group let $x / y$ mean $xy^{-1}$.

Then $x/x = 1$, and $x/1 = x$, and
$$(x/z)/(y/z) = xz^{-1}\,zy^{-1} = x/y .$$

:::try division
Now the other way round. A set has an operation $/$ and an element $e$ so that for all $x, y, z$
$$x/x = e, \qquad x/e = x, \qquad (x/z)/(y/z) = x/y .$$
Show that it is a group in which $/$ is the division. First say what the product should be.
+++ A hint
$e/y$ should be the inverse of $y$. Show that $e/(e/y) = y$, and put $xy = x/(e/y)$.
+++ Another hint
For the brackets show first that $e/(y/w) = w/y$. Then show that $x/(w/y) = (x/v)/w$, where $v = e/y$.
+++ Ours
*Twice the inverse.* $e/(e/y) = (y/y)/(e/y) = y/e = y$, by the third rule with $z = y$. So with $xy = x/(e/y)$ we have $x/y = x(e/y)$: division is multiplication by $e/y$.

*The easy laws.* $xe = x/(e/e) = x/e = x$. And $ey = e/(e/y) = y$. And $y(e/y) = y/y = e$. And $(e/y)y = (e/y)/(e/y) = e$.

*The brackets.* Put $v = e/y$ and $w = e/z$. First, $e/(y/w) = (w/w)/(y/w) = w/y$. So
$$x(yz) = x/\bigl(e/(y/w)\bigr) = x/(w/y) .$$
On the other side $(xy)z = (x/v)/w$. Now $w = (w/y)/v$, because $(w/y)/(e/y) = w/e = w$. So
$$(xy)z = (x/v)/\bigl((w/y)/v\bigr) = x/(w/y),$$
by the third rule. Both are the same.
:::

It can be done with a single law. In 1952 Graham Higman and Bernhard Neumann found one equation for division that already makes a set with at least one element a group:
$$x \Big/ \Bigl(\bigl(((x/x)/y)/z\bigr) \big/ \bigl(((x/x)/x)/z\bigr)\Bigr) = y .$$
[William McCune's page](https://cs.unm.edu/~mccune/projects/gtsax/) tells this story, with other such laws that were found later. That each group obeys the equation is quickly checked: the long bracket is $y^{-1}z^{-1}\,zx = y^{-1}x$, and $x$ divided by this is $xx^{-1}y = y$. The other direction is the hard one. A law can be short to write and long to use.

# Is the table honest?
@ Must one really try all the triples?

Somebody gives you a table of a thousand elements and says that it is a group. That each letter stands once in every line is soon checked: one reads every field twice. But the brackets! There are a thousand million triples $x, y, z$. If a single one is wrong, it is no group.

Let us see how much one can save. Call an element $a$ *good in the middle* if
$$(xa)y = x(ay) \quad \text{for all } x \text{ and } y .$$

:::try middle
Show: if $a$ and $b$ are good in the middle, then $ab$ is good in the middle. Use nothing else, neither $1$ nor inverses.
+++ A hint
You want to get from $(x(ab))y$ to $x((ab)y)$. Move the brackets in small steps. In each step $a$ or $b$ must stand in the middle.
+++ Ours
$$\bigl(x(ab)\bigr)y = \bigl((xa)b\bigr)y = (xa)(by) = x\bigl(a(by)\bigr) = x\bigl((ab)y\bigr) .$$
The first step has $a$ in the middle, the second $b$, the third $a$ and the last $b$.
:::

:::law Only the generators
Let a set with a product be given, and let some of its elements be such that every element is a product of these, with some brackets. If these few are good in the middle, then $(xy)z = x(yz)$ holds for all $x, y, z$.
:::

*Proof.* By the task all products of good elements are good, then the products of those, and so on. So all elements are good. $\square$

F. W. Light found this test. In a group with a thousand elements, nine generators or fewer will always do. For if one chooses each new one outside of what the earlier ones give, the number of elements reached at least doubles each time, and $2^{10} > 1000$. For each generator one tries a million pairs. So instead of a thousand million there are at most nine million triples.

:::piece honest
:::

*Test an element in the middle.* One of the three tables is a group. One was a group until somebody changed a single field. And one was made by somebody clever, who took care that $1$ is not the only good element. How few tests do you need to be sure?

:::try onelie
In the table of a group with at least three elements, somebody changes a single field: where $p$ meets $q$ there now stands $w$ instead of $pq$. If one tries triples at random, one will hardly notice. With a thousand elements at most $4000$ of the thousand million triples are wrong. Show this. And then show that the test in the middle notices the lie with *every* element $a \neq 1$.
+++ A hint
For a triple $x, y, z$ one reads four fields. How often is a particular one the changed field?
+++ Another hint
For the second part make sure that the changed field is read on one side only. Try $x = p$ and $y = a^{-1}q$, or $x = pa^{-1}$ and $y = q$.
+++ Ours
*Few are wrong.* One reads $xy$ and $yz$, and then the products $(xy)z$ and $x(yz)$. Let there be $n$ elements. The field for $xy$ is the changed one if $x = p$ and $y = q$, which happens for $n$ triples. For $yz$ it is the same. If the field for $xy$ is honest, then the field for $(xy)z$ is the changed one if $z = q$ and $xy = p$, again for at most $n$ triples, and likewise for the last one. If none of the four is changed, the triple is right. So at most $4n$ are wrong.

*But every middle finds one.* Let $a \neq 1$. If $a \neq q$, take $x = p$ and $y = a^{-1}q$. The fields for $xa$ and $ay$ lie in the column $a \neq q$ and in the column $a^{-1}q \neq q$. So they are honest, and so is the field for $(pa)(a^{-1}q)$ in the same column $a^{-1}q$. It gives $pq$. But $p\bigl(a(a^{-1}q)\bigr)$ is read where $p$ meets $q$, and gives $w$. If $a \neq p$, take $x = pa^{-1}$ and $y = q$, and look at rows instead of columns.

There remains $a = p = q$. Take $x = a$ and some $y$ other than $1$ and $a$. Then $(aa)y$ is now $wy$, and $a(ay)$ is still $a^2y$, because $ay \neq a$. These are different, for $w \neq a^2$.
:::

So it is better to ask one element thoroughly than to ask many in passing.

:::try clever
Where the clever one has been at work, some elements are good in the middle and others are not. Show that in a finite table in which each letter stands once in every line and which has a $1$, the good elements always form a group.
+++ A hint
What is missing? That $1$ is good, that products of good ones are good, and that the inverse of a good one is good.
+++ Another hint
Let $a$ be good. Look at $a, aa, a(aa), \dots$. All of these are good. When does one of them come again?
+++ Ours
$1$ is good, for $(x1)y = xy = x(1y)$. Products of good ones are good. Among good elements the brackets do not matter. (For this it is enough that the middle one is good.)

Let $a$ be good. The products $a, a^2, a^3, \dots$ are all good, and there are only finitely many elements, so $a^i = a^j$ for some $i < j$. Then $a^i \cdot 1 = a^i a^{j-i}$. In the row $a^i$ no letter stands twice, so $a^{j-i} = 1$. If $j - i = 1$, then $a = 1$. Otherwise $a^{j-i-1}$ is a good inverse of $a$, on both sides.
:::

## Less than reading everything

There is a quicker way to test the brackets, for people who can live with a small doubt. It was found by [Sridhar Rajagopalan and Leonard Schulman](https://en.wikipedia.org/wiki/Light%27s_associativity_test).

Take a random *crowd* of elements: toss a coin for each element whether it comes, for each crowd anew. The product of two crowds $X$ and $Y$ is again a crowd. One forms all products $xy$ with $x$ in $X$ and $y$ in $Y$, and keeps the elements that come an odd number of times. For this one reads each field of the table at most once.

:::try crowds
Choose three crowds $X, Y, Z$ by tossing coins, and compare $(XY)Z$ with $X(YZ)$. If $(xy)z = x(yz)$ holds for all triples, the two are equal. Show: if one triple is wrong, then they differ with a chance of at least $\frac18$.
+++ A hint
Fix all coins but one. Suppose the crowds differ if one takes a certain element $x$ alone for $X$. What does it change in general whether $x$ belongs to $X$?
+++ Another hint
Write $D(X, Y, Z)$ for the elements in which $(XY)Z$ and $X(YZ)$ differ. If one more element $x$ comes to $X$, then $D(X, Y, Z)$ is changed exactly in the elements of $D(\{x\}, Y, Z)$.
+++ Ours
Let the triple $x, y, z$ be wrong, so that $D(\{x\}, \{y\}, \{z\})$ is not empty.

First toss for $Z$, with $\{x\}$ and $\{y\}$ instead of $X$ and $Y$. Leave the coin for $z$ until the end. Let $Z'$ be the crowd without $z$. With tail one gets $D(\{x\}, \{y\}, Z')$. With head one gets this, changed in the elements of $D(\{x\}, \{y\}, \{z\})$, so something else. At most one of the two is empty. So the chance that $D(\{x\}, \{y\}, Z)$ is not empty is at least $\frac12$.

If this has happened, toss for $Y$ in the same way, and then for $X$. Each time the chance to keep a difference is at least $\frac12$. Together it is at least $\frac12 \cdot \frac12 \cdot \frac12 = \frac18$.
:::

If there is a wrong triple, one can repeat this forty times with new coins and never see a difference. But the chance for this is at most $\left(\frac78\right)^{40}$, less than one in two hundred. Each round reads the table at most four times. For a thousand elements that is at most four million fields in a round, and at most $160$ million in all, instead of a thousand million triples.

This tests only the brackets. That there is a $1$, and that each letter stands once in every line, must be checked too. A table in which all fields hold the same letter passes the test of the crowds each time.

## Almost a group

A table with a single lie is no group. But everybody sees which group was meant. How many lies can one bear?

Timothy Gowers and Jason Long [asked the question the other way round](https://arxiv.org/abs/1904.08732), in a paper of 2020. Suppose each letter stands at most once in every line, and suppose only that a fixed share of all triples obeys $(xy)z = x(yz)$, perhaps one in a hundred. Is there a group behind it? Something is behind it, they showed: a large part of the table looks approximately like a part of the table of a group in which one can say how near two elements are. They also gave an example which suggested that one cannot get an exact group. Ben Green proved that it does what they expected.

The law about brackets is robust. It cannot be right by accident very often.

# Nothing is missing
@ Could there be a fourth law that everybody has overlooked?

The three laws were not found on a mountain. People looked at shuffles, at movements, at numbers, and wrote down what these have in common. Perhaps they forgot something. Perhaps there is an equation that holds for *all* shuffles of *all* sets of cards, and nobody has noticed that the three laws do not give it.

Arthur Cayley answered the first half in 1854. A group *is* a set of shuffles.

:::try cayley
Let $G$ be a group. Each $g$ in $G$ shuffles the elements of $G$ itself: $x$ goes to $gx$. Show that this is a shuffle, that different $g$ give different ones, and that first $h$, then $g$ is the same as $gh$. Where in the table do you see the shuffle of $g$?
+++ A hint
Which $x$ goes to a given $y$? And where does $1$ go?
+++ Ours
Exactly $x = g^{-1}y$ goes to $y$. So each $y$ is hit once. The element $1$ goes to $g$. So different $g$ do different things. And $x$ goes first to $hx$, then to $g(hx) = (gh)x$.

The shuffle of $g$ is the row of $g$, read under the head of the table.
:::

So a law that holds for all shuffles of all sets holds in all groups. No group can break it. This does not yet say that one can *derive* it from the three laws. For that one needs to know which equations can be derived, and one needs shuffles that break all the others.

## Words that cannot be shortened

An equation between products of letters and inverses can be brought into the form "word $= 1$", for example $ab = ba$ into $aba^{-1}b^{-1} = 1$. If in a word a letter stands beside its own inverse, one can strike out both. If nothing can be struck out, we call the word *short*. By the three laws alone every word becomes a short one.

:::law A short word moves a card
For every short word with $n \ge 1$ letters there are shuffles of $n + 1$ cards, one for each letter that occurs, so that the word, read as a shuffle, moves a card.
:::

:::piece word
:::

*Write a word.* Letters that cancel are struck out at once. The cards lie on a path, and the word leads the first of them step by step to the other end.

:::try path
Prove the law. Let the word be $s_n \cdots s_2s_1$, where each $s_i$ is a letter or the inverse of a letter. It begins on the right. The cards are the places $0, 1, \dots, n$, and $s_i$ shall lead from $i - 1$ to $i$.
+++ A hint
If $s_i = a$, then $a$ must send $i - 1$ to $i$. If $s_i = a^{-1}$, then $a$ must send $i$ to $i - 1$. When could two of these wishes contradict each other?
+++ Another hint
Two wishes for $a$ at the place $i$ can only come from $s_i$ and $s_{i+1}$.
+++ Ours
Write down for the letter $a$ all wishes: $i - 1 \mapsto i$ if $s_i = a$, and $i \mapsto i - 1$ if $s_i = a^{-1}$.

*Could $a$ be asked to send the place $i$ to two places?* Only to $i + 1$ and to $i - 1$. Then $s_{i+1} = a$ and $s_i = a^{-1}$, and the word contains $aa^{-1}$. *Could it be asked to send two places to $i$?* Only $i - 1$ and $i + 1$. Then $s_i = a$ and $s_{i+1} = a^{-1}$, and the word contains $a^{-1}a$. Both are impossible, as the word is short.

So the wishes for $a$ send some places to as many different places. The places that are left over on the one side are as many as those on the other side. Send them to each other in any way. Then $a$ is a shuffle. Do this for each letter. The word now sends $0$ to $1$, to $2$, and at last to $n$. It moves the card $0$.
:::

:::law Nothing is missing
An equation between products of letters and their inverses that holds for all shuffles of all finite sets of cards follows from the three laws of a group, by nothing but striking out letters beside their inverses.
:::

*Proof.* Write it as "word $= 1$", and strike out what can be struck out. If something is left, it is a short word with at least one letter. By the last law some shuffle breaks it. So nothing is left. $\square$

So the list of laws is complete. Nobody will ever find a fourth one that is true for all shuffles. In other words, [each short word is seen by a finite group](A:grp.free.residually-finite).

:::try decide
Which of these equations hold in every group? For those that do not, find shuffles of a few cards that break them.
$$(ab)^{-1} = b^{-1}a^{-1}, \qquad (ab)^2 = a^2b^2,$$
$$(aba^{-1})^5 = ab^5a^{-1}, \qquad a(ba)^3 = (ab)^3a .$$
+++ A hint
Bring everything to one side and strike out.
+++ Ours
The first, the third and the last hold. In the first $ab\,b^{-1}a^{-1}$ can be struck out completely. In the third the product $aba^{-1}\,aba^{-1} \cdots aba^{-1}$ loses the four pairs $a^{-1}a$ in the middle. In the last both sides are $abababa$.

The second does not hold. From $abab = aabb$ one can strike out the first $a$ and the last $b$. There remains $ba = ab$. That is a word with four letters, $bab^{-1}a^{-1} = 1$, and nothing more can be struck out. The law gives shuffles of five cards that break it, but three cards are enough. Let $a$ exchange the cards $1$ and $2$, and $b$ the cards $2$ and $3$. First $a$, then $b$ sends $1$ to $3$. In the other order $1$ goes to $2$.
:::

One might fear that such a question has a third outcome: that nobody finds a derivation and nobody finds an example against it. For equations between words that are to hold in all groups, for all choices of their elements, this cannot happen. Striking out decides. (It does not decide sentences with "if". That $xy = xz$ always gives $y = z$ is true in every group, but not because $yz^{-1}$ can be struck out.)

:::try onlyclocks
For clocks the list is not complete. On every clock, and with whole numbers, $ab = ba$ holds as well. Show that this is the only thing that is missing: a word that is $1$ on all clocks, whatever hours one takes for the letters, can be made empty if one may also exchange neighbouring letters.
+++ A hint
Let the hour of $a$ be $1$ and all other hours $0$. What does the word give on a clock with many hours?
+++ Ours
With this choice the word gives the number of $a$ minus the number of $a^{-1}$, on the clock. Take a clock with more hours than the word has letters. If the result is $0$ there, the difference really is $0$. So the word has as many $a$ as $a^{-1}$, and the same is true for every other letter. If one may exchange neighbours, one can bring each $a$ beside an $a^{-1}$ and strike out all.
:::

:::answer 1
**What do the laws of a group already force?** Has your answer changed? The square without names, the few middles, the short words: say in one sentence what they have in common.
:::

# One rule more
@ How much can a single extra rule destroy?

The laws hold for all groups. Now we demand something more, of a few elements only. Let $a$ and $b$ be elements of a group with
$$aba^{-1} = b^2 .$$
Is this possible? Yes. Let $b$ be the shift of the line by $1$ and $a$ the stretching by $2$, that is $x \mapsto 2x$. Then $aba^{-1}$ halves, shifts by $1$ and doubles. Together this is a shift by $2$.

Now let the two be in the same relation the other way round, too.

:::try mutual
Let $aba^{-1} = b^2$ and $bab^{-1} = a^2$. What can you say about $a$ and $b$?
+++ A hint
Bring both equations into a form in which the same expression $aba^{-1}b^{-1}$ occurs.
+++ Another hint
The first says $aba^{-1}b^{-1} = b$. The second says $bab^{-1}a^{-1} = a$. Now take the inverse.
+++ Ours
From the first equation $aba^{-1}b^{-1} = b^2b^{-1} = b$. From the second $bab^{-1}a^{-1} = a$, and the inverse of this is $aba^{-1}b^{-1} = a^{-1}$. So $b = a^{-1}$.

But then $a$ and $b$ commute, and the first equation becomes $b = b^2$. So $b = 1$ and $a = 1$. *Nothing is left.*
:::

Each rule alone is harmless. Both together destroy everything. From the rules one would not guess it.

## In a ring

Let us put more elements in a ring, each in the same relation to the next:
$$aba^{-1} = b^2, \qquad bcb^{-1} = c^2, \qquad cac^{-1} = a^2 .$$
Again only $a = b = c = 1$ is possible. [The proof](A:grp.free.higman-three-generators-trivial) is a longer calculation. What about four elements, or a hundred? For *finite* groups there is an argument that does not care how many there are.

:::try smallest
In a finite group let $a_1, \dots, a_n$ satisfy $a_ia_{i+1}a_i^{-1} = a_{i+1}^2$ for each $i$, where after $a_n$ comes $a_1$ again. Show that all are $1$.
+++ A hint
Let $a$ and $b$ be neighbours, $aba^{-1} = b^2$, and let $a^k = 1$. What is $a^kba^{-k}$? So what follows for $b$?
+++ Another hint
One gets $b^{2^k} = b$. Let $p$ be a prime that divides the order of $b$ (the smallest $m \ge 1$ with $b^m = 1$). Then $2^k$ leaves the remainder $1$ on division by $p$. What do you know of the smallest such exponent?
+++ Ours
Doing $aba^{-1} = b^2$ twice gives $a^2ba^{-2} = ab^2a^{-1} = (aba^{-1})^2 = b^4$, and $k$ times it gives $a^kba^{-k} = b^{2^k}$. If $k$ is the order of $a$, then $b = b^{2^k}$. So $2^k - 1$ is divisible by the order of $b$.

Suppose not all elements are $1$. Take the *smallest* prime $p$ that divides the order of any of them, say of $b$, and let $a$ be the one before $b$. Then $p$ divides $2^k - 1$, so $p$ is odd. Let $t$ be the smallest positive exponent with $2^t$ leaving the remainder $1$ on division by $p$. Then $t > 1$, and $t$ divides $k$. And $t < p$, for the remainders of $2, 4, 8, \dots$ are among the $p - 1$ numbers $1, \dots, p - 1$. So $t$ has a prime factor $q$ that is smaller than $p$, and $q$ divides $k$, the order of $a$. This contradicts the choice of $p$.
:::

:::piece chain
:::

*Choose a prime for the order of an element.* The clock doubles until it is back at $1$. The number of steps has to divide the order of the neighbour, so the neighbour has a smaller prime in its order, and the neighbour of the neighbour a still smaller one. The chain runs down, and a ring cannot run down for ever.

So no shuffles of finitely many cards have such a ring among them, except the one that does nothing. Now recall that shuffles of finitely many cards see everything that the three laws leave open. One might think that a ring of four is then impossible altogether. It is not. In 1951 Graham Higman showed that the group which four letters and these four rules define [is infinite](A:grp.free.eg-higman-group-on-four-generators). It exists, and no finite set of cards shows anything of it.

:::try whynot
Where is the contradiction to "Nothing is missing"? There is none. Say why.
+++ A hint
What did the shuffles have to satisfy there, and what here?
+++ Ours
There an *equation for all elements* was tested. To break it, one could choose the shuffles freely, and only had to avoid that a wish contradicts itself. Here the shuffles have to satisfy the four rules. The path that we built for a short word pays no attention to these. If it could always be completed to shuffles that obey the four rules, the ring of four would be seen by finite sets of cards. We have proved that it is not.
:::

And it gets worse. One can write down finitely many letters and finitely many rules so that no program can tell, for each word given to it, whether the rules make it $1$. Pyotr Novikov proved this in 1955 and William Boone in 1958, and [here is a proof](A:grp.undecidable.novikov-boone). The three laws alone can be mastered by striking out. A few rules more, and nobody can say what they force.

:::read R:dev.grp.foundations.exponent-two-abelian.which-rules | Which rules for powers make a group abelian?
If every element is its own inverse, then all of them commute. Other rules for powers do less than one expects.
:::

# Two rules at once
@ What happens when a set has two products?

Sometimes two things can be combined in two ways. Pictures can be put side by side or one above the other. Four pictures in a square,
$$\begin{array}{cc} a & b \\ c & d \end{array}$$
can then be put together in two orders: first the rows and then the rows above each other, or first the columns and then the columns side by side. For pictures the result is the same, of course.

Let us write $x \cdot y$ for "beside" and $x * y$ for "above". Then
$$(a \cdot b) * (c \cdot d) = (a * c) \cdot (b * d) .$$
Let us call this *the law of the square*. Suppose there is also an empty picture $1$, which changes nothing in both ways. Here is what can be done with it.

:::piece slide
:::

*Push the two tiles.* The square always keeps the same value, because an empty field may stand anywhere. Read it by rows or by columns, as you like. Can you bring $a$ to the other side of $b$?

:::try exchange
What follows from the path of the tiles? Write it down as a chain of equations.
+++ A hint
Begin with $a \cdot b$, and write $a = a * 1$ and $b = 1 * b$.
+++ Ours
$$a \cdot b = (a * 1) \cdot (1 * b) = (a \cdot 1) * (1 \cdot b) = a * b .$$
So the two products are the same. And
$$a \cdot b = (1 * a) \cdot (b * 1) = (1 \cdot b) * (a \cdot 1) = b * a .$$
So $b * a = a \cdot b = a * b$. *The one product commutes.*
:::

:::law Two products are one
Let a set have two products $\cdot$ and $*$ with a common element $1$ that changes nothing in either, and let $(a \cdot b) * (c \cdot d) = (a * c) \cdot (b * d)$ hold for all $a, b, c, d$. Then the two products are the same, they do not depend on the order, and the brackets do not matter.
:::

*Proof.* The first two parts are the task. For the brackets, $(a \cdot b) \cdot c = (a \cdot b) * (1 \cdot c) = (a * 1) \cdot (b * c) = a \cdot (b \cdot c)$. $\square$

Look at what was assumed. No law for brackets, no order that does not matter. Both come for free. Beno Eckmann and Peter Hilton used the argument in a paper of 1962. One does not even need that the two products have the *same* neutral element, for [this follows too](A:top.interchange.units-agree).

:::try homo
A group has the product $xy$. Suppose the product itself respects products: for all $a, b, c, d$
$$(ab)(cd) = (ac)(bd) .$$
What follows? And what follows for a clock whose hours are added?
+++ A hint
Compare with the law of the square, where both products are the same.
+++ Ours
With $x \cdot y = x * y = xy$ this is the law of the square. So $bc = cb$ for all $b$ and $c$. (Or at once: put $a = d = 1$.) In the other direction, if all elements commute, the equation holds. *Exactly in the groups in which all elements commute the product respects products.*
:::

## Where it is at home

Fill a square with a movement that keeps its border still: every point inside may wander over some space, but on the border of the square nothing happens, all of it rests at one point. Two such squares can be put side by side and shrunk, or one above the other. The empty square, on which everything rests, is neutral, if one regards two squares as the same when one can be deformed into the other. And the four squares of a large one may be put together in both orders. So everything that is done with squares commutes. That is why the higher groups of a space are commutative, while loops, which have only one direction in which to follow each other, need not commute.

It also happens to loops, if the space itself has a product. Take a space with a continuous group law, and the loops in it that begin and end at $1$. Again two loops count as the same if one can be deformed into the other while both ends rest at $1$. [Then the loops commute](A:top.loops.topological-group). They can be put one after the other, and they can be multiplied point by point: two products, one square.

:::answer 2
**What do the laws of a group already force?** You have now seen rules that forced too much. Can one see from the rules beforehand what they will force?
:::

# Nobody stands out
@ Which shapes can carry a group?

In the square of letters every field could be the place of $1$. Seen from inside, no element of a group is special, except that somebody has given it the name $1$.

One can say this so. For any two elements $x$ and $y$ there is a way to move the whole group that carries $x$ to $y$, namely $u \mapsto yx^{-1}u$. It is a shuffle, and if the group is also a shape in which one can speak of near and far, and the product is continuous, then this move is continuous, and so is the way back. So the shape looks the same from every point.

:::law The same from everywhere
Let a space carry a group whose product and inverse are continuous. Then for any two points there is a continuous map of the space onto itself, with a continuous way back, that carries the first point to the second.
:::

:::try stick
Which of these can carry a continuous group: a line, a circle, a stick with its two ends, the figure eight, the letter T?
+++ A hint
Take away a point. Into how many pieces does the shape fall?
+++ Ours
The line can, with addition. The circle can, by adding angles.

The stick cannot. If an inner point is taken away, it falls into two pieces, and if an end is taken away, it remains one piece. A continuous map with a continuous way back preserves the number of pieces. So no such map carries an end to an inner point.

The figure eight falls into two pieces if its crossing is taken away, and remains one piece without any other point. The T falls into three pieces at the point where its lines meet, into two at the other inner points, and remains one piece without one of its three ends. So both cannot.
:::

And the surface of a ball? There all points look alike. One can turn any point to any other. So the argument says nothing, and one has to look for a better one.

:::try ball
Show that the surface of a ball carries no continuous group. You may use that [a hairy ball cannot be combed](A:top.loops.hairy-ball): a continuous field of arrows that lie flat on the surface has the length $0$ somewhere.
+++ A hint
Take an element $g$ very near to $1$, but not $1$. Where does $x \mapsto gx$ carry the points?
+++ Another hint
It moves every point, and every point only a little. Draw at each point the arrow in the direction in which it is moved.
+++ Ours
For $g \neq 1$ every point is moved, since $gx = x$ would give $g = 1$. If $g$ is near enough to $1$, then all points $x$ are moved by less than, say, the radius. (The surface is closed and bounded. If there were $g_n$ tending to $1$ and points $x_n$ that are moved by at least the radius, one could choose the $x_n$ so that they tend to some $x$. Then $g_nx_n$ tends to $1x = x$, a contradiction.)

So $gx$ is neither $x$ nor the point opposite to $x$. Let the arrow at $x$ point from $x$ towards $gx$, flattened onto the surface: with the centre as origin and the radius $1$ it is $gx - (gx \cdot x)\,x$, where the dot is the product of arrows. It lies flat, depends continuously on $x$, and is not $0$, because $gx$ does not lie on the line through $x$ and the centre. Such a field does not exist.
:::

For other smooth surfaces that are closed and bounded and cannot be combed, the idea is the same. But there one still has to show that the flattened arrow is not $0$. This is true for $g$ near enough to $1$, for on a smooth surface the direction from a point to a very near one is almost flat. The surface of a tyre can be combed, and it carries a group: two angles, added.

## Is looking alike enough?

Points that look alike do not make a group. Here is a small example, with ten places and fifteen roads. The places are the pairs of the letters $A, B, C, D, E$. A road joins two pairs that have no letter in common.

:::piece alike
:::

*Exchange letters.* Each shuffle of the five letters moves the places, and the roads go with them. So any place can be carried to any other. All ten look alike.

Suppose that the places were the elements of a group, and that the roads fitted it: each move $u \mapsto gu$ leads roads to roads. Then these would be ten moves of the net, and all of them but one would leave *no* place where it is. The group has an even number of elements, so [one of its elements other than $1$ is its own inverse](R:dev.grp.foundations.even-order-has-involution.left-alone). *Look for it: a move that done twice is nothing, and that keeps no place.*

:::try petersen
Show that there is no such move of this net, whatever way one may find to move it. You may check first that two places without a road between them always have exactly one common neighbour.
+++ A hint
Let $t$ be the move, done twice it is nothing. Suppose the place $x$ is not joined to $tx$. What happens to the common neighbour of $x$ and $tx$?
+++ Another hint
So every $x$ would be joined to $tx$. Now take a road from $x$ to another place $y \neq tx$. You get a round of four roads.
+++ Ours
*The common neighbour.* Two pairs that are not joined and are not the same have one letter in common, say $AB$ and $AC$. A pair without letters in common with either can only be $DE$. So there is exactly one common neighbour. And two pairs that are joined, like $AB$ and $CD$, have none, since only one letter is left.

*The move.* Let $t$ move every place, and let it be nothing if done twice. If $x$ and $tx$ are not joined, they have exactly one common neighbour $u$. The move $t$ exchanges $x$ and $tx$. So it carries $u$ to a common neighbour of $tx$ and $x$, that is to $u$. But $t$ was to keep no place.

So $x$ is joined to $tx$ for each $x$. The place $x$ has three neighbours. Let $y$ be one that is not $tx$. Then $tx$ is joined to $ty$, and $y$ to $ty$. So $y$ and $tx$ are both neighbours of $x$ and of $ty$, and $ty$ is not $x$. So $x$ and $ty$ have two different common neighbours. But if they are not joined, they have only one, and if they are joined, they have none.
:::

So a group is more than a place where nobody stands out. In a group there is for any two elements *exactly one* $g$ whose move $u \mapsto gu$ carries the one to the other, and these moves fit together. The net has several moves from each place to each other one, and no choice of ten of them fits together. (Ten places alone can of course carry a group, for instance that of a clock with ten hours. But its moves do not keep the roads.)

# Your turn
@ What else is already decided?

## Four problems

:::try diagonal
**Down the diagonal.** In the table of a group, with rows and columns in the same order, look at the diagonal from the upper left to the lower right. Show: if the number of elements is odd, each element stands on it exactly once. If the number is even, never.
+++ A hint
On the diagonal stand the squares $x^2$. If the group has $m$ elements, then $x^m = 1$ for each $x$. (That each element's order divides the number of all is a law of its own.)
+++ Another hint
For odd $m$ calculate $x$ from $x^2$. For even $m$ put each $x$ beside $x^{-1}$.
+++ Ours
*Odd.* Let $m = 2k - 1$. Then $(x^2)^k = x^{2k} = x^{m+1} = x$. So $x$ can be calculated from $x^2$, and different elements have different squares. So each element stands once on the diagonal.

*Even.* Put each $x$ beside $x^{-1}$. The elements that are different from their inverse form pairs. So an even number of elements is left over that are their own inverse, and $1$ is one of them. So there is another one, $t$, and $t^2 = 1 = 1^2$. The element $1$ stands at least twice on the diagonal, and then some other element is missing.
:::

:::try cube
**Eight corners.** The corners of a cube are to become the elements of a group so that each element acts as a movement of the cube (a turn or a reflection, or both together), and for any two corners there is exactly one element of the group that carries the first to the second. Find three groups that really differ.
+++ A hint
Look for sets of eight movements that contain with two movements also the one after the other, and of which only the one that moves nothing keeps a corner.
+++ Another hint
Reflections in three planes. Turns about one axis, with something that exchanges above and below.
+++ Ours
Let the cube have the corners $(\pm1, \pm1, \pm1)$.

*First:* the changes of signs. There are eight, and each of them is its own inverse.

*Second:* the four turns about the vertical axis by quarters, each with or without the reflection that exchanges above and below. All elements commute, but the quarter turn is not its own inverse.

*Third:* the four turns about the vertical axis, and the four half turns about horizontal axes, two through the middles of faces and two through the middles of edges. The half turns exchange above and below. Here not all elements commute: a half turn, then a quarter turn is not the same as in the other order.

In each case one can bring a given corner to each of the eight in exactly one way. In the last two one first decides whether above and below must be exchanged; then one of the four turns fits, or one of the four half turns. So the same shape carries several groups. The shape does not know the law.
:::

:::try even
**One from each line.** The table of a clock with $n$ hours has in the row $r$ and the column $c$ the hour $r + c$. Mark $n$ fields so that in each row and in each column exactly one is marked and all marked hours are different. Do it for $n = 5$. Show that for an even $n$ it cannot be done.
+++ A hint
Add up all the marked hours, in two ways.
+++ Ours
For $n = 5$, and for each odd $n$, the diagonal will do, by the first problem.

Let $n$ be even, and suppose it could be done. Let $S = 0 + 1 + \dots + (n - 1)$. The marked fields use each row once and each column once, so the sum of the marked hours is $S + S$ on the clock. On the other hand each hour is marked once, so it is $S$. So $S = 0$ on the clock. But $S = \frac n2(n - 1)$, and as $n - 1$ is odd, this is $\frac n2$ on the clock and not $0$.
:::

:::try threecards
**A law for three cards.** Every single finite group has laws of its own. Find an equation in $a$ and $b$ that holds for all shuffles of three cards, but not for all shuffles of four cards, and that is not simply of the form $a^m = 1$.
+++ A hint
What are the squares of the six shuffles of three cards?
+++ Ours
$$a^2b^2 = b^2a^2 .$$
Three cards have the shuffle that does nothing, three exchanges of two cards, whose square is nothing, and two that send the cards round, one the square of the other. So all squares are among the three shuffles that send the cards round or do nothing, and these commute.

For four cards let $a^2$ send $1 \to 2 \to 3 \to 1$, and let $b^2$ send $1 \to 2 \to 4 \to 1$. Both are squares, since sending three cards round twice in the other direction is the same. First $b^2$, then $a^2$ sends $1$ to $2$ and then to $3$. In the other order $1$ goes to $2$ and then to $4$.
:::

## Still open

*One from each line, for any square.* Forget groups, and take any square of $n$ letters in which each letter stands once in every line. Can one mark $n$ fields with $n$ different letters, one in each row and one in each column? For even $n$ not always, as we have seen. Herbert Ryser supposed that for odd $n$ it is always possible, and others that one can always mark at least $n - 1$. In 2023 Richard Montgomery [proved the second part for all large $n$](https://arxiv.org/abs/2310.19779). For odd $n$ the full number was still open when we looked for it in December 2026.

*Almost right shuffles.* The ring of four rules cannot be obeyed by shuffles of finitely many cards, unless all of them do nothing. But perhaps nearly: for almost all of the cards, with an error as small as one likes, and so that any finitely many different elements that one has chosen are still seen to be different? Mikhail Gromov studied such groups in 1999, and for a long time nobody knew a group that cannot be approached in this way. In September 2026 [a manuscript published by OpenAI](https://github.com/openai/math/blob/main/CONTENTS.md) (number 197 of their list) announced one. We know of no judgment by independent experts yet. Whether the ring of four can be approached is another matter.

:::answer 3
**What do the laws of a group already force?** Give your answer for the last time. A good one says what the laws force, how one can be sure that they force nothing else, and what changes when a rule is added.
:::

:::ours
**Our answer.** The laws of a group force the fourth corner: three products know the next one, and need no names for it. In a finite square of letters that is not empty this *is* the law of the group, together with the rule that each letter stands once in every line, if one names the rows and columns by the row and the column of $1$. All the rest hangs on it. That is why a few middles are enough for a test, why any field can be the place of $1$, and why a group looks the same from each of its points.

And they force nothing else. If a word cannot be made empty by striking out, then a few cards can be shuffled so that it moves one of them. The list of laws is complete, and which equations between words hold for all elements of all groups can be decided by striking out.

A rule for particular elements is another thing. A harmless rule and its mirror image can destroy everything. Four rules in a ring define something infinite of which finite sets of cards show nothing. And there are finite lists of rules whose consequences no program can decide. Two products with a common neutral element that satisfy the law of the square are in truth one, and it commutes.

So the laws are weak enough to hold for shuffles, numbers and movements alike, and strong enough that a torn table can be filled in again. What they allow one can find out only by looking for examples: a square, a net, a surface.
:::

:::found
- Three corners determine the fourth, and for finite squares in which each letter stands once in every line this replaces the law of the brackets
- With up to four letters every such square is the table of a group. If the first row and the first column are kept in order, it is $6$ of $56$ with five letters, and $80$ of $9408$ with six
- Division with three rules is enough for a group
- It is enough to test the brackets with generators in the middle, and if some triple is wrong, three crowds from independent coins show it with a chance of at least $\frac18$
- An equation that holds for all shuffles of finite sets follows by striking out
- In a finite group a ring of the rules $aba^{-1} = b^2$ leaves only $1$
- Two products that satisfy the law of the square, with a common neutral element, are one, and it commutes
- A stick, a figure eight and the surface of a ball carry no continuous group, and the net of ten places has no group whose moves keep the roads, although all places look alike
:::
