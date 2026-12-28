title: Two lists for each
question: How much is there in a table?
design: rank
needs: sums of lists of numbers, simple equations, even and odd; lengths and products of lists in the fifth chapter
colour: #0f5f8a
form: chapters

# The coffee
@ When does a table come from two lists?

Somebody has spilled coffee on a table of numbers. It had four rows and five columns. You remember one thing about it: each row had a number, each column had a number, none of them was $0$, and in every place stood the product of the two. The numbers of the rows and columns are lost.

:::piece coffee
:::

*Press a place, and what is written there appears.* Whatever can then be calculated appears by itself, in a paler colour. Try to get the whole table with as few places as you can.

:::try coffee
How few places are enough? Which places are wasted? And why can no cunning do with fewer?
+++ A hint
If you know three corners of a rectangle, what is the fourth?
+++ Another hint
Think of the four rows and five columns as nine islands. To look at a place is to build a bridge between a row and a column. When is a place known?
+++ Ours
In a rectangle with the corners $u_1v_1$, $u_1v_2$, $u_2v_1$, $u_2v_2$ the products over the two diagonals are equal. So three corners give the fourth. More generally, a place is known as soon as one can get from its row to its column over the bridges: along the way, multiply and divide by turns.

At the beginning there are nine separate islands, and each bridge joins at most two pieces into one. So one needs at least eight bridges until all is joined, and eight are enough. A place is wasted if its row and its column were joined already.

With fewer than eight, the islands lie in at least two pieces. Then one can double all numbers of rows in one piece and halve all numbers of columns in it. No place that has been seen changes, because both of its ends lie in the same piece. But a place whose ends lie in two pieces changes. So nobody can know it.
:::

The table has twenty places, and there are only eight numbers' worth of news in it. The rest is repetition.

## One rectangle at a time

Let us call a table a *product table* if there are a list $u$, with a number for each row, and a list $v$, with a number for each column, such that $u_iv_j$ stands in row $i$ and column $j$. Zeros are allowed now.

:::try balanced
Somebody gives you a table and does not tell you any lists. Show that it is a product table exactly if in every rectangle the two diagonals have the same product, $ad = bc$. Zeros are allowed.
+++ A hint
If there are only zeros, it is easy. Otherwise choose one place where the number is not $0$, and use its row and its column as lists.
+++ Ours
In a product table both diagonals give $u_iu_kv_jv_l$. Conversely, let all rectangles be balanced, and let $a_{pq} \neq 0$ be the number in row $p$ and column $q$. For any $i$ and $j$ the rectangle with the corners in the rows $i, p$ and the columns $j, q$ says $a_{ij}\,a_{pq} = a_{iq}\,a_{pj}$. So
$$a_{ij} = \frac{a_{iq}}{a_{pq}} \cdot a_{pj},$$
and we have two lists: column $q$ divided by $a_{pq}$, and row $p$. If all numbers are $0$, take lists of zeros.
:::

A product table is what one gets when rows and columns have nothing to say to each other. Suppose that people give points to films. If every person is only more or less generous, and every film only more or less good, then the points are generosity times quality. It would be a dull world. One row would tell all rows, up to a factor.

## More than one pair of lists

Write $i + j$ in row $i$ and column $j$. It begins
$$\begin{pmatrix} 2 & 3 & 4\\ 3 & 4 & 5\\ 4 & 5 & 6\end{pmatrix}.$$
The first rectangle has $2 \cdot 4$ on one diagonal and $3 \cdot 3$ on the other. So this is not a product table. But it is the *sum of two* of them: $i + j = i \cdot 1 + 1 \cdot j$. The first has the lists $i$ and $1, 1, 1, \dots$, and the second has $1, 1, 1, \dots$ and $j$.

:::try squares
Write each of these tables as a sum of as few product tables as you can: $(i + j)^2$, then $2^{i+j}$, then $\cos(i - j)$, for $i$ and $j$ from $1$ to $1000$.
+++ Ours
- $(i + j)^2 = i^2 \cdot 1 + 2i \cdot j + 1 \cdot j^2$, three product tables.
- $2^{i+j} = 2^i \cdot 2^j$, a single one.
- $\cos(i - j) = \cos i\cos j + \sin i\sin j$, two. The table looks quite irregular, a million numbers between $-1$ and $1$, and four lists of a thousand numbers hold all of it.
:::

Every table is such a sum, if one takes enough terms. For instance, let each row be a table of its own, with zeros everywhere else. So there is a smallest number of terms, and it is a good answer to the question how much a table contains.

:::law The rank of a table
The *rank* of a table is the least number of product tables whose sum it is. A table of zeros has rank $0$.
:::

A table with $m$ rows and $n$ columns has at most the rank $m$, and at most the rank $n$. If its rank is $r$, one can store it in $r(m + n)$ numbers in place of $mn$.

But there is something uncomfortable about this number. We found three product tables for $(i+j)^2$. Perhaps two would do, and we have not been clever enough. There are infinitely many lists, and nobody can try them all.

:::answer 0
A first answer, however rough. **How much is there in a table?** How would you find out whether two tables contain equally much?
:::

# Fewer will not do
@ How can one be sure that nobody finds a shorter sum?

Let a table be the sum of $r$ product tables, with the lists $u^1, \dots, u^r$ for the rows and $v^1, \dots, v^r$ for the columns. (The small numbers above are names, not powers.) Look at one column, say column $j$. It is
$$v^1_j\,u^1 + v^2_j\,u^2 + \dots + v^r_j\,u^r .$$
So *all* columns, and there may be a million, are mixtures of the same $r$ lists. By a *mixture* of some lists we mean a sum of multiples of them, and the multiples may be negative or $0$. This leaves a trace.

:::try relation
Take $r + 1$ columns. All of them are mixtures of the same $r$ lists. Show that there are numbers $c_0, \dots, c_r$, not all $0$, such that $c_0$ times the first column plus $c_1$ times the second, and so on, gives a column of zeros.
+++ A hint
What do the $c$ have to satisfy, so that each of the $r$ lists comes in $0$ times? How many equations are there, and how many unknowns?
+++ Another hint
Show that $r$ equations $a_0c_0 + \dots + a_rc_r = 0$ with $r + 1$ unknowns have a solution other than zeros. Use one equation to get rid of one unknown, and go on.
+++ Ours
In the mixture of the $r + 1$ columns, the list $u^k$ comes in $v^k_{j_0}c_0 + \dots + v^k_{j_r}c_r$ times. We want this to be $0$ for $k = 1, \dots, r$. These are $r$ equations with $r + 1$ unknowns, with $0$ on the right sides.

Such equations always have a solution in which not all unknowns are $0$. If there is no equation, take $c_0 = 1$. Otherwise look at the last equation. If all its coefficients are $0$, drop it, and set one unknown to $0$ as well. If the coefficient of some unknown is not $0$, solve for this unknown and put the result into the others. In both cases one equation and one unknown are gone, and one goes on with $r - 1$ equations and $r$ unknowns. At the end some unknown is free. Choose it to be $1$, and go back.
:::

We say that some lists are *independent* if no mixture of them is zero except the one that takes each of them $0$ times. In these words:

:::law Too many mixtures
Among $r + 1$ mixtures of $r$ lists there is always a relation: they are not independent.
:::

This is what we need. *If a table has $s$ independent columns, its rank is at least $s$.* And now nobody has to try all lists. Take $(i + j)^2$ and its first three columns. Suppose that $c_1(i+1)^2 + c_2(i+2)^2 + c_3(i+3)^2 = 0$ for $i = 1, 2, 3$. On the left there is a polynomial in $i$ of degree at most $2$. It has three zeros, so all its coefficients are $0$:
$$c_1 + c_2 + c_3 = 0, \quad c_1 + 2c_2 + 3c_3 = 0, \quad c_1 + 4c_2 + 9c_3 = 0 .$$
The first two give $c_1 = c_3$ and $c_2 = -2c_3$, and then the third says $2c_3 = 0$. So the three columns are independent, and two product tables are not enough, for whoever looks.

## The other way round

Suppose now that somebody has found $r$ independent columns, and that one cannot find more. Then every other column is a mixture of these $r$. For there is a relation between them and the new column, and the new column takes part in it, since the $r$ are independent. So the whole table is a sum of $r$ product tables: the lists for the rows are the $r$ chosen columns, and the multiples are the lists for the columns.

So *the rank is the largest number of independent columns.* That is a number which one can find by calculating. But look once more at what we started from. A product table is a list times a list. The definition does not know which of the two belongs to the rows. If one lays the table on its side, nothing changes. So everything we have said about columns holds for rows, *with the same number*.

:::law Rows and columns
In every table the largest number of independent rows is equal to the largest number of independent columns. Both are the rank.
:::

That is more than it seems. A thousand people have given points to two hundred films. Suppose that there are three films from which one can calculate all others, always by the same mixture for everyone: "this film gets half of the first and twice the third". Then there are three people from whom one can calculate all the others, always by the same mixture for all films. Nobody would have guessed it. A statement about films has become one about people.

:::try cross
A table has rank $2$. What stands in the place of the question mark, and in which of the two tables can one know it?
$$\begin{pmatrix} 1 & 2 & 3\\ 2 & 3 & 5\\ 3 & 5 & ?\end{pmatrix} \qquad \begin{pmatrix} 1 & 2 & 3\\ 2 & 4 & 6\\ 1 & 1 & ?\end{pmatrix}$$
+++ A hint
Write the third column as a mixture of the first two, using only the places that you know.
+++ Ours
In the first table the first two columns are independent, already in the first two rows. As the rank is $2$, the third column is a mixture of them, and from the first two rows one sees that it is their sum. So there stands $3 + 5 = 8$.

In the second table the first two rows are multiples of each other. So the rank is at most $2$ whatever stands there. It is exactly $2$, because the first and the last row are independent. One can know nothing.

In a product table one needs one known place, not $0$, as a beginning. In a table of rank $r$ one needs a square of $r$ rows and $r$ columns that has itself the rank $r$. Then the $r$ full rows and the $r$ full columns give all the rest.
:::

:::read R:dev.lin.rank.rows.thousand-rows | Why is the row rank the column rank?
There is a second reason, which comes from questions that one can ask about a list. Open it if you want to compare the two.
:::

## Strip it

Here is a way to find the rank with a finger.

:::piece strip
:::

*Press any number that is not $0$.* The piece takes the column and the row through this place, divides their product by the number itself, and subtracts this product table. The row and the column are empty afterwards. Go on until only zeros are left, and count. Then begin again and press other numbers.

:::try strip
The count is always the same. Why?
+++ A hint
Each time one product table is taken away. So the rank falls by at most one. Can it fail to fall?
+++ Another hint
After the step all columns have a $0$ in row $p$, where $p$ is the row that was pressed. The column that was pressed did not.
+++ Ours
Let the rank be $s$ after the step. As one product table was subtracted, the rank before was at most $s + 1$. Now we show that it was at least $s + 1$. Choose $s$ independent columns of the new table, and add the old column $q$, which was pressed. All of these are mixtures of old columns: a new column is an old one minus a multiple of column $q$. And they are independent. For in row $p$ the new columns have a $0$ and the old column $q$ has not. So in a relation the old column $q$ comes in $0$ times, and then the others do too. By "too many mixtures" the old rank is at least $s + 1$.

So each press lowers the rank by exactly one, and the count is the rank.
:::

Notice what was used in all this. We added, subtracted, multiplied, and divided by numbers that are not $0$. Nothing else. So it all holds wherever these four are possible, for fractions, for complex numbers, and for a world with only two numbers.

# Clubs
@ What can a table know about people?

In a town with $n$ people there are many clubs. The mayor is tired of them and makes two rules.
- Every club has an *odd* number of members.
- Any two different clubs have an *even* number of members in common. Zero is even.

:::piece clubs
:::

*Found as many clubs as the rules allow.* Here there are six people. A row is a club, a column is a person, and a press lets a person join or leave.

:::try oddclubs
How many clubs can you found with six people? Is it possible to have more clubs than people?
+++ Ours
Six is easy: every person founds a club alone. There are livelier ways. Take four people and the four clubs that leave out one of them each: they have three members, and any two share two. Nobody finds seven.
:::

Without an idea this is a long search. There are $32$ possible clubs with an odd number of members, and more than three million ways to choose seven of them. For a town of thirty people there is no hope of going through all cases. But there is a table.

## The table of what they share

Let $m$ clubs be given. Make a table with a row and a column for each *club*, and write in the place $(A, B)$ how many members the clubs $A$ and $B$ have in common. On the diagonal stand the sizes of the clubs.

:::try overlap
Show that this table has at most the rank $n$, where $n$ is the number of *people*.
+++ A hint
Ask each person separately. What does Ann contribute to the place $(A, B)$?
+++ Ours
Ann contributes $1$ if she belongs to $A$ and to $B$, and otherwise $0$. That is the product of two numbers. Let $u_A = 1$ if she belongs to $A$, and $0$ if not. Then her contribution is the product table $u_Au_B$. The whole table is the sum over all people, so it is a sum of $n$ product tables.
:::

Now look at the mayor's rules. On the diagonal there are odd numbers, everywhere else even ones. So count as one does with even and odd only: there are two numbers, $0$ and $1$, and $1 + 1 = 0$. One can add, subtract and multiply, and one can divide by $1$, the only number that is not $0$. So everything about rank holds here too. In this arithmetic the table of what they share is
$$\begin{pmatrix} 1 & 0 & \cdots & 0\\ 0 & 1 & \cdots & 0\\ \vdots & & \ddots & \vdots\\ 0 & 0 & \cdots & 1\end{pmatrix}$$
with $m$ rows. Its columns are independent, so its rank is $m$. And the rank is at most $n$.

:::law The odd clubs
If all clubs in a town of $n$ people have an odd number of members, and any two different clubs share an even number, then there are at most $n$ clubs.
:::

Paul Erdős had asked for this number. Elwyn Berlekamp published the answer in 1969, and Jack Graver, who had found it independently, in 1975. No club was looked at in the proof. We have only seen that people make product tables, and that there are not enough of them.

## Exactly the same number in common

The other table, in ordinary numbers, is just as strong.

:::try share
Now the rule is another one: any two different clubs have exactly $k$ members in common, with one fixed $k \geq 1$. No two clubs have the same members. Show that again there are at most $n$ clubs.
+++ A hint
Let $d_A$ be the size of the club $A$. Suppose first that all $d_A$ are larger than $k$. In a relation between the columns of the table of what they share, with the multiples $c_A$, multiply row $A$ by $c_A$ and add up all rows.
+++ Another hint
You get $k\,(\text{sum of all } c_A)^2 + \text{sum of } (d_A - k)\,c_A^2$. When is that $0$?
+++ Ours
If the columns have the relation with the multiples $c_B$, then for each $A$ the sum over $B$ of $(\text{shared by } A, B) \cdot c_B$ is $0$. Multiply by $c_A$ and add over $A$. Off the diagonal the table has the number $k$, and on it $k + (d_A - k)$. So one gets
$$k\Bigl(\sum_A c_A\Bigr)^2 + \sum_A (d_A - k)\,c_A^2 = 0 .$$
If all $d_A$ are larger than $k$, no term is negative, so all $c_A$ are $0$. The $m$ columns are independent, and the rank is $m$. It is at most $n$, so $m \leq n$.

One case is left. If some club $A$ has only $k$ members, it lies inside each of the others. Any two others share exactly the members of $A$, so outside $A$ they have nobody in common, and each has somebody there. So there are at most $n - k$ others, and at most $n - k + 1 \leq n$ clubs in all.
:::

Here is what this says about points and lines, where nobody thinks of clubs. Take finitely many points in the plane, not all on one line, and draw every line that joins two of them. *How many lines are there at least?*

Let each point be a club, and let its members be the lines through it. Two different points share exactly one line, so $k = 1$. No two clubs are the same: if all lines through $P$ were also lines through $Q$, there would be only the line $PQ$, and all points would lie on it. So the number of clubs is at most the number of members.

:::law Points and lines (de Bruijn and Erdős)
If $n$ points in the plane do not all lie on one line, then they are joined by at least $n$ different lines.
:::

We have used nothing about the plane but that two points have exactly one line. So it is true in every world in which this holds.

:::answer 1
**How much is there in a table?** You have a number now, and three ways to find it. What does it say about a table that nobody could see in the entries?
:::

# Lamps
@ What gets through, and what is lost?

Twenty-five lamps in a square. Each of them is also a button. If you press it, it changes, and so do its neighbours above, below, left and right. What is dark becomes light, and the other way round.

:::piece lamps
:::

*Begin with all lamps dark and try to light all of them.* You can also ask for a pattern that somebody has drawn by hand, and try to reach it.

One sees soon that the order of the presses does not matter, and that pressing twice is the same as not pressing. So all that counts is *which* buttons are pressed. Write a table with a column for each button and a row for each lamp. In the place $(i, j)$ stands $1$ if button $j$ changes lamp $i$, and otherwise $0$. Count again with $1 + 1 = 0$. The pattern that you see is the sum of the columns of the buttons that you pressed. *What can be reached are the mixtures of the columns.*

So a table is not only a store of numbers. It is a machine. One puts in a list $x$, a number for each column, and gets out a list $Ax$, the mixture of the columns with these multiples.

## Silent buttons

Some machines lose something. If two choices of buttons $x$ and $y$ give the same lamps, then $x - y$ gives none at all. Let us call a list $x$ *silent* if $Ax = 0$.

:::law What is lost and what gets through
Let a table have $n$ columns and rank $r$. Then the largest number of independent silent lists is $n - r$.
:::

:::try lost
Prove it. Take as many independent silent lists as you can, $k_1, \dots, k_s$. Then go on and add lists $x_1, \dots, x_t$ that are not silent, as long as all of them together stay independent.
+++ A hint
The lists have $n$ numbers each. How many independent ones are there, at most? If one cannot add another one, what does this say about any list $x$?
+++ Another hint
Look at $Ax_1, \dots, Ax_t$. Is every output a mixture of them? Are they independent?
+++ Ours
All lists of $n$ numbers are mixtures of the $n$ lists with a single $1$. So at most $n$ of them are independent. If $s + t$ of them are independent and one cannot add another, then every list is a mixture of these $s + t$. So $s + t \geq n$, or else the $n$ lists with a single $1$ would not be independent. So $s + t = n$.

Every output $Ax$ is a mixture of $Ax_1, \dots, Ax_t$, because the $k_i$ add nothing. And these are independent: if $A(c_1x_1 + \dots + c_tx_t) = 0$, then $c_1x_1 + \dots + c_tx_t$ is silent. As one could not add another silent list to $k_1, \dots, k_s$, it is a mixture of them. All lists together are independent, so the $c_i$ are $0$. So $t$ is the largest number of independent outputs. The columns of $A$ are outputs, and the outputs are mixtures of columns. So $t = r$, and $s = n - r$.
:::

With the piece one can show the silent choices of the square with $25$ lamps. There are two independent ones, and with their sum and the empty choice there are four in all. So the rank is $23$. There are $2^{23}$ patterns that can be reached, out of $2^{25}$. *Of all patterns that somebody may draw, only one quarter can be reached.* Is there a way to know which, without trying?

:::try detect
Let $y$ be a silent choice of buttons, and let $b$ be a pattern of lamps that can be reached. Show that $b$ and $y$ have an even number of places in common.
+++ A hint
Button $j$ changes lamp $i$ exactly if button $i$ changes lamp $j$. So the table is the same when it is laid on its side.
+++ Ours
Let $b = Ax$. The number of places that $b$ and $y$ have in common is, counted as even or odd, the sum of all $y_ib_i$, so it is the sum of all $y_i a_{ij} x_j$. Add up over $i$ first. As $a_{ij} = a_{ji}$, this gives the sum of $(Ay)_j x_j$, and $Ay = 0$. So the number is even.
:::

This excludes many patterns. Does it exclude *all* that cannot be reached? Count. The patterns $b$ that have an even number of places in common with each silent choice are the solutions of $s = n - r$ independent equations, so they are the silent lists of a table with $n$ columns and rank $n - r$. By the law there are $n - (n - r) = r$ independent ones among them. The patterns that can be reached have $r$ independent ones as well, and they all lie among the former. So the two are the same.

:::law What can be reached
Let the wiring be symmetrical: button $j$ changes lamp $i$ exactly if button $i$ changes lamp $j$. Then a pattern can be reached exactly if it has an even number of places in common with every silent choice of buttons.
:::

## Any house at all

Now forget the square. Let there be any lamps, each with its own button. A button changes its own lamp and some others, in any way whatever, but symmetrically. At the beginning everything is dark.

:::try all
Show that one can always light all lamps.
+++ A hint
By the law, you have to show something about the number of buttons in a silent choice.
+++ Another hint
Let $Y$ be a silent choice. For each lamp in $Y$ count the buttons of $Y$ that change it. Add up all these numbers. Each is even. What do two different lamps that change each other contribute?
+++ Ours
The pattern "all on" has with $Y$ as many places in common as $Y$ has buttons. So we must show that *every silent choice has an even number of buttons*.

Since $Y$ is silent, each lamp is changed by an even number of buttons of $Y$. Add these numbers over all lamps in $Y$. The sum is even. It counts all pairs $(i, j)$ in $Y$ for which button $j$ changes lamp $i$. Pairs with $i \neq j$ come two by two, $(i, j)$ and $(j, i)$. So the pairs $(i, i)$ are even in number, and there is one for each button in $Y$.
:::

Klaus Sutner proved this in 1989. For a building with a thousand lamps and a wiring that you have never seen, you know that all can burn at once. The proof does not say which buttons to press. But the equations do, and one solves them as we did above, by getting rid of one unknown after the other.

:::read R:dev.lin.dual.transpose.all-lamps-on | What does a map become when it is turned round?
Here the wiring was symmetrical. If it is not, the detectors are the silent lists of the table laid on its side. There you find why.
:::

:::try even
Back to the clubs. The mayor changes the first rule: now every club must have an *even* number of members, and any two still share an even number. Show that $32$ people can found $65{,}536$ clubs, and that more are not possible.
+++ A hint
For the first part let people always join two by two.
+++ Another hint
For the second part take the clubs as lists of $0$ and $1$. If you add two clubs that obey the rules, the sum still shares an even number with each of them. So let $k$ be the largest number of independent clubs, and count the lists that share an even number with all of them.
+++ Ours
Sixteen couples who do everything together give $2^{16} = 65{,}536$ clubs, if one counts the empty club too.

Let $S$ be the set of all mixtures of the clubs, in the arithmetic of even and odd. If the largest number of independent clubs is $k$, then $S$ has $2^k$ elements, one for each choice of multiples. Any two elements of $S$ share an even number of people, because this is so for the clubs. So all of $S$ consists of silent lists of the table whose rows are $k$ independent clubs. This table has $32$ columns and rank $k$. So it has $32 - k$ independent silent lists and not more. In $S$ there are $k$ independent ones, so $k \leq 32 - k$, and $k \leq 16$. There are at most $2^{16}$ clubs.
:::

From $32$ clubs to $65{,}536$, by changing one word in a rule. *Odd* makes the clubs independent. *Even* lets them all be silent for each other.

# Nearly
@ What if the numbers are only nearly right?

Take the table $(i+j)^2$ with a thousand rows and a thousand columns. It has rank $3$. Now let somebody measure the million numbers and make a tiny error in each. Strip the measured table, and you will almost certainly press a thousand times. Almost every table has the largest rank that its size allows, and tiny errors, if they are as irregular as errors usually are, are enough to get there.

:::try jump
The other direction is safe. Let a table have rank $r$. Show that all tables which are near enough to it have at least the rank $r$.
+++ A hint
Strip the table, and look at the numbers that you press. What happens to them if all entries are changed very little?
+++ Ours
Strip the table by pressing $r$ places one after the other. Each time the number that is pressed is not $0$, and it is calculated from the entries by adding, subtracting, multiplying, and dividing by the numbers pressed before. So it depends continuously on the entries. If all entries are changed little enough, the same $r$ places can be pressed again, and none of the numbers is $0$. Each press lowers the rank by one, so the rank of the changed table is at least $r$.
:::

So rank can jump up at the smallest touch, and never down. For measured numbers the good question is not "what is the rank?" It is "*how near is there a table of small rank?*"

:::piece picture
:::

*This picture is a table too, with $48$ rows and $48$ columns.* The numbers say how light each spot is. The slider adds up product tables, the best ones first. With all $48$ of them there are more numbers in the lists than in the picture. How many do you need until you recognise it?

## The best product table

What does "the best" mean here? Think of the table $A$ as a machine again. The length of a list is the square root of the sum of its squares, and two lists are perpendicular if the sum of the products of their entries is $0$. We write $x \cdot y$ for this sum. Let us call the *stretch* of $A$ the largest length of $Ax$ for a list $x$ of length $1$. There is a largest one, because $|Ax|$ is continuous and the lists of length $1$ form a bounded closed set. If the difference of two tables has stretch $\varepsilon$, then no entry differs by more than $\varepsilon$, and no mixture of the columns with multiples of total length $1$ differs by more than $\varepsilon$ either.

:::try longest
Let $v$ be a list of length $1$ for which $|Av|$ is as large as possible. Let $w$ be perpendicular to $v$. Show that $Aw$ is perpendicular to $Av$.
+++ A hint
Compare with a neighbour. How long is $v + tw$, and how long is $A(v + tw)$, for a small number $t$?
+++ Ours
Let $s = |Av|$. The length of $v + tw$ has the square $1 + t^2|w|^2$. So for every number $t$
$$s^2 + 2t\,(Av \cdot Aw) + t^2|Aw|^2 \leq s^2\,(1 + t^2|w|^2) .$$
Subtract $s^2$. For small $t$ the term with $t$ is much larger than those with $t^2$, if $Av \cdot Aw$ is not $0$, and with the right sign of $t$ the inequality is false. So $Av \cdot Aw = 0$.
:::

This is the whole secret. Take the best $v_1$, with the stretch $s_1$. Then look only among the lists perpendicular to $v_1$, and take the best $v_2$ there, with the stretch $s_2 \leq s_1$. Go on in this way. The outputs $Av_1, Av_2, \dots$ are perpendicular to each other. At the end there are $n$ perpendicular lists of length $1$, if the table has $n$ columns, and every list $x$ is the sum of its parts $(v_i \cdot x)\,v_i$. So
$$Ax = (v_1 \cdot x)\,Av_1 + (v_2 \cdot x)\,Av_2 + \dots$$
This says that $A$ is the sum of the product tables with the lists $Av_i$ and $v_i$. If the rank is $r$, only the first $r$ of them are not $0$. We have taken the table apart into product tables that do not disturb each other, ordered by size.

:::law The best table of small rank
Let $A_k$ be the sum of the first $k$ of these product tables. Then the difference $A - A_k$ has the stretch $s_{k+1}$ (or $0$, if there is no further term). For no table $B$ of rank at most $k$ is the stretch of $A - B$ smaller.
:::

:::try nobetter
Prove the second sentence. Let $B$ have rank at most $k$. Find a list $x$ of length $1$ on which $A$ and $B$ differ by at least $s_{k+1}$.
+++ A hint
$B$ has many silent lists. The mixtures of $v_1, \dots, v_{k+1}$ are $k + 1$ independent directions. Must there be a silent one among them?
+++ Ours
Let $x = c_1v_1 + \dots + c_{k+1}v_{k+1}$. Then $Bx$ is a mixture of the $k + 1$ lists $Bv_i$, and these are mixtures of at most $k$ lists. So there is a relation, and one can choose the $c_i$, not all $0$, with $Bx = 0$. Divide by the length, so that $|x| = 1$. Then $c_1^2 + \dots + c_{k+1}^2 = 1$, and because the $Av_i$ are perpendicular with the lengths $s_i$,
$$|Ax - Bx|^2 = |Ax|^2 = c_1^2s_1^2 + \dots + c_{k+1}^2s_{k+1}^2 \geq s_{k+1}^2 .$$
So the stretch of $A - B$ is at least $s_{k+1}$.

For the first sentence: $A - A_k$ sends $v_1, \dots, v_k$ to $0$ and the others where $A$ sends them. So by the same calculation its stretch is $s_{k+1}$.
:::

It is again the count of unknowns and equations. It said that two product tables cannot make the table of squares. Now it says that nobody can come nearer to a picture with ten product tables than these ten do, if one measures by the stretch.

So the rank was the answer to a question that is too sharp for measured numbers. The better answer is a list of sizes $s_1 \geq s_2 \geq s_3 \geq \dots$, and the rank says only how many of them are not $0$. In the points that people give to films, the first few are large and the others small. One guesses the missing points from the large ones.

:::read R:dev.lin.svd.compress.fifty-terms | How well can a matrix be compressed?
The same theorem, with other measures of the error as well.
:::

# On the telephone
@ What does a table know about a conversation?

You and I have a file each, and we would like to know whether they are the same. We are far apart, and every bit that we send costs something. How many must we send?

Let us make it general. You have an $x$, I have a $y$, and there is a question about both, to which the answer is $1$ or $0$, yes or no. Before we know our $x$ and $y$ we may agree on a plan: who sends the first bit and what it says, who sends the next, and so on, depending on what has been sent. At the end both of us must know the answer. The answers for all $x$ and $y$ form a table.

:::piece talk
:::

*A row is what you have, a column is what I have.* Whoever speaks divides the rows, or the columns, into two parts and says in which part they are. Press the names of the rows or the columns for which the bit is to be "yes", then "Say it". Every block has to be cut until it has one colour. Try to do it with as few bits as you can in the worst case.

:::try blocks
Suppose that after at most $c$ bits both know the answer, whatever $x$ and $y$ are. Show that the rank of the table is at most $2^c$.
+++ A hint
Which pairs $(x, y)$ lead to the same conversation? What does the table look like there?
+++ Ours
At the beginning all pairs are possible, and that is a block: all rows, all columns. If you speak, the rows of the block are divided in two, and if I speak, the columns are. So all pairs with the same conversation form a block, some rows and some columns. There are at most $2^c$ conversations, so at most $2^c$ blocks.

At the end of a conversation we both know the answer. You calculate it from $x$ and the conversation, and I from $y$ and the conversation. Take two pairs $(x, y)$ and $(x', y')$ of the block. The pair $(x, y')$ lies in it too. It has the answer of $(x, y)$, because you see the same, and the answer of $(x', y')$, because I see the same. So the answer is the same in the whole block.

A block of ones, with zeros around it, is a product table: the lists say which rows and which columns belong to it. The table is the sum of its blocks of ones. So its rank is at most $2^c$.
:::

:::law A conversation is a sum
If a question about $x$ and $y$ can always be settled with $c$ bits, then $2^c$ is at least the rank of the table of its answers.
:::

This was found by Kurt Mehlhorn and Erik Schmidt in 1982. Now the two files. If they have $n$ bits, there are $2^n$ rows and $2^n$ columns, with $1$ on the diagonal and $0$ elsewhere. The rank is $2^n$. So one needs at least $n$ bits. *One has to send as much as if one sent the whole file.* No clever dialogue helps.

## And yet it is done every day

Two computers compare large files with a few hundred bits. Are they breaking a law? They do something that is not in the law. They toss coins.

Let the two of us have the same sequence of coin tosses in front of us. For each place of the file there is a coin. We both add up, with $1 + 1 = 0$, the bits of our file in the places where the coin shows heads, and compare the results.

:::try coins
Show that equal files always give the same sum, and different ones give different sums with probability $\frac12$. What do you do to be nearly certain?
+++ Ours
For equal files there is nothing to show. If they are different, choose a place where they differ, and toss the coin of this place last. The other coins have decided some difference. If the last coin shows heads, the difference changes, and otherwise not. So in exactly one of the two cases the sums agree, and the probability is $\frac12$.

Do it fifty times, with new coins. You send fifty bits and I answer with one. If the files are different, all fifty sums agree with probability $2^{-50}$ only. The length of the file does not matter.
:::

What has become of the rank? The conversation with coins does not give the table of answers. It gives, on average, a table that is *near* to it. So there must be tables of small rank near to the one with ones on the diagonal. Measured by the stretch there are none: here all $s_i$ are $1$, and no table of smaller rank is nearer than $1$. But now ask for something else, that each single *entry* is nearly right.

:::law Nearly the diagonal
Let $N \geq 2$ and $0 < \varepsilon < 1$, and let $d$ be a whole number larger than $\frac{4\ln N}{\varepsilon^2}$. Then there is a table with $N$ rows and $N$ columns, of rank at most $d$, with $1$ on the diagonal and with numbers between $-\varepsilon$ and $\varepsilon$ everywhere else.
:::

:::try nearly
Prove it. Give each $i$ from $1$ to $N$ a list of $d$ signs, $+1$ or $-1$, by tossing coins. Write in the place $(i, j)$ the *average* of the products of the signs of $i$ and $j$.
+++ A hint
Why is the rank at most $d$, and what stands on the diagonal? Off the diagonal there is the average of $d$ independent signs. How likely is it to be larger than $\varepsilon$?
+++ Another hint
For an independent sum $S$ of $d$ signs, the average value of $e^{tS}$ is $\left(\frac{e^t + e^{-t}}2\right)^d$, and the bracket is at most $e^{t^2/2}$. How often can $e^{tS}$ be larger than $e^{td\varepsilon}$?
+++ Ours
The table is the sum of $d$ product tables, one for each of the $d$ tosses, divided by $d$. So its rank is at most $d$. On the diagonal each sign is multiplied by itself, and the average is $1$.

For $i \ne j$ the products of the signs are again $d$ independent signs. Let $S$ be their sum. For $t > 0$ the average value of $e^{tS}$ is $\left(\frac{e^t + e^{-t}}2\right)^d \leq e^{dt^2/2}$. (Compare the series: $\frac{t^{2k}}{(2k)!} \leq \frac{(t^2/2)^k}{k!}$.) A positive quantity is at least $a$ with a probability of at most its average divided by $a$. So $S \geq d\varepsilon$ has at most the probability $e^{dt^2/2 - td\varepsilon}$, and with $t = \varepsilon$ this is $e^{-d\varepsilon^2/2}$. The same holds for $S \leq -d\varepsilon$.

There are fewer than $\frac{N^2}2$ pairs. So the probability that anything goes wrong in one of them is less than $N^2e^{-d\varepsilon^2/2}$, and this is less than $1$ because $d\varepsilon^2 > 4\ln N$. So some tosses give a table that is right everywhere.
:::

Take a million rows and $\varepsilon = \frac1{10}$. The exact table has the rank $1{,}000{,}000$, and there is one of rank at most $5527$ in which no entry is wrong by more than $\frac1{10}$. In a space with $5527$ directions there is room for a million directions that are nearly perpendicular to one another. *How much a table contains depends on how exactly one wants to know it, and on what one calls near.*

:::answer 2
**How much is there in a table?** By now there are several answers, and they are different numbers. Which question belongs to which?
:::

# Boxes of numbers
@ What if there is a third direction?

To multiply two complex numbers one calculates
$$(a + bi)(c + di) = (ac - bd) + (ad + bc)\,i .$$
These are four multiplications, $ac$, $bd$, $ad$ and $bc$, and additions. For long numbers a multiplication costs much more than an addition. Can one do with fewer?

:::piece multiply
:::

*Each line is one multiplication: a mixture of $a$ and $b$ times a mixture of $c$ and $d$.* Press the numbers in front of the letters to change them. The piece says whether the two results can be put together from the lines, by adding and subtracting multiples of them.

:::try three
Do it with three multiplications.
+++ A hint
Two of them can be $ac$ and $bd$. That settles the first result. What product contains both $ad$ and $bc$?
+++ Ours
$(a + b)(c + d) = ac + ad + bc + bd$. So $ad + bc = (a+b)(c+d) - ac - bd$. The three products $ac$, $bd$ and $(a+b)(c+d)$ are enough.
:::

And with two? Here is a question like the one about the table of squares, and we have a tool. The products of $a, b$ with $c, d$ form a table of two rows and two columns. One multiplication, a mixture of $a, b$ times a mixture of $c, d$, is a product table. The two results are
$$R = \begin{pmatrix}1 & 0\\ 0 & -1\end{pmatrix}, \qquad I = \begin{pmatrix}0 & 1\\ 1 & 0\end{pmatrix}.$$

:::try two
Show that two multiplications are not enough, if all numbers in the mixtures are real.
+++ A hint
Suppose $R$ and $I$ are mixtures of the product tables $P$ and $Q$. Then $P$ and $Q$ are also mixtures of $R$ and $I$. Which mixtures of $R$ and $I$ are product tables?
+++ Ours
$R$ and $I$ are independent. If both are mixtures of $P$ and $Q$, then $P$ is a mixture of $R$ and $I$: otherwise $R$, $I$ and $P$ would be three independent mixtures of two lists. So $P = xR + yI = \begin{pmatrix}x & y\\ y & -x\end{pmatrix}$. In a product table the diagonals are balanced, so $-x^2 = y^2$, and for real numbers $x = y = 0$. So $P$ is zero, and in the same way $Q$ is. That cannot be.
:::

So it is exactly three. A rule that takes two lists and gives several results is a *box* of numbers: rows, columns, and one layer for each result. A product box has $u_iv_jw_k$ in its places. The rank of a box is the least number of product boxes whose sum it is, and by the same thought as before it is the least number of multiplications, if one may use mixtures at will. Everything seems to go on as with tables. But three things are different.

**It depends on the numbers.** With complex numbers in the mixtures, two are enough, for then $-x^2 = y^2$ has the solution $x = 1$, $y = i$. The two products $(a + bi)(c + di)$ and $(a - bi)(c - di)$ do it. For a table this cannot happen: when one strips a table of real numbers, one never leaves the real numbers, and the count is the count.

**It can fall in the limit.** Look at the tab "$\varepsilon^2 = 0$" of the piece. There one multiplies $(a + b\varepsilon)(c + d\varepsilon)$ and forgets what has the factor $\varepsilon^2$. The results are $ac$ and $ad + bc$.

:::try limit
Show that this needs three multiplications as well. Then show that two are enough to calculate results as near to these as one likes.
+++ A hint
For the second part try the two products $ac$ and $(a + tb)(c + td)$, with a small number $t$ that is not $0$.
+++ Ours
The two results are $\begin{pmatrix}1 & 0\\ 0 & 0\end{pmatrix}$ and $\begin{pmatrix}0 & 1\\ 1 & 0\end{pmatrix}$, and their mixture $\begin{pmatrix}x & y\\ y & 0\end{pmatrix}$ is balanced only if $y = 0$. So all product tables among the mixtures are multiples of the first result. As before, two multiplications would need two independent product tables among them.

But $(a + tb)(c + td) - ac = t\,(ad + bc) + t^2\,bd$. Divided by $t$, this is $ad + bc + t\,bd$. So with two multiplications one gets $ac$ exactly, and $ad + bc$ with an error $t\,bd$ that is as small as one likes.
:::

So this box has rank $3$, and as near to it as one likes there are boxes of rank $2$. With tables the rank could never jump down at a small touch, and there was always a best table of small rank. For boxes the question "which box of rank $2$ is nearest?" may have no answer at all. One comes nearer and nearer and never arrives.

**No quick way to find it is known.** For a table one presses numbers and counts. For boxes nobody has anything of the kind. Even small ones are a riddle, and one of them is famous.

## Seven

To multiply two tables with two rows and two columns, one after the other as machines, one usually needs eight multiplications. In 1969 Volker Strassen did it with seven. For
$$\begin{pmatrix}a & b\\ c & d\end{pmatrix}\begin{pmatrix}e & f\\ g & h\end{pmatrix}$$
take
$$\begin{aligned} p_1 &= a\,(f - h), & p_2 &= (a + b)\,h,\\ p_3 &= (c + d)\,e, & p_4 &= d\,(g - e),\\ p_5 &= (a + d)(e + h), & p_6 &= (b - d)(g + h),\\ p_7 &= (a - c)(e + f) . \end{aligned}$$
Then the product is
$$\begin{pmatrix} p_5 + p_4 - p_2 + p_6 & p_1 + p_2\\ p_3 + p_4 & p_5 + p_1 - p_3 - p_7\end{pmatrix}.$$
One can check it in two minutes. Why should anybody care for one multiplication out of eight?

:::try blocksinblocks
The letters $a, b, \dots, h$ need not be numbers. They can be tables themselves, because no product was turned round: in each $p_i$ the first factor comes from the first table. How many multiplications does this need for tables with $1024$ rows and columns, and how many does the usual way need?
+++ Ours
Cut each table into four tables of half the size, and use the seven products. Each of them is again a product of tables, half as large. From $1024$ it takes ten steps to come down to $1$. So $7^{10} = 282{,}475{,}249$ multiplications are enough. The usual way needs $1024^3 = 8^{10} = 1{,}073{,}741{,}824$, nearly four times as many. (There are more additions, but for large tables this changes little: for each fixed number of additions per step the total grows like $7^k$ as well.)
:::

So for tables with $n$ rows and columns one needs about $n^{2.81}$ multiplications in place of $n^3$, with $2.81$ for $\log_2 7$. A better box would give a better exponent. This is why people look for the ranks of boxes.

# Your turn
@ Which table belongs to the question?

In each of these problems there is a table that nobody mentions. Look for it before you open a hint.

## Four problems

:::try stones
**Thirteen stones.** Whichever of the thirteen stones one takes away, the other twelve can be laid on a balance, six on each side, so that it stands level. Show that all stones have the same weight. The weights may be any real numbers.
+++ A hint
For each stone write down the equation that belongs to taking it away. Which numbers stand in the table of the equations? You know one solution: all weights equal.
+++ Another hint
If the rank of the table is $12$, all solutions are multiples of one. Bound the rank from below by counting with $1 + 1 = 0$. Why can a relation in whole numbers not vanish there?
+++ Ours
Row $i$ has a $0$ in the place $i$ and otherwise six times $1$ and six times $-1$, and the list of weights is silent. Also the list $1, 1, \dots, 1$ is silent. If the rank is $12$, there is only one independent silent list, so the weights are a multiple of $1, \dots, 1$.

Take the first twelve rows and columns. In the arithmetic of even and odd this part has $0$ on the diagonal and $1$ everywhere else. Its columns are independent there: if one adds up a choice of $k \geq 1$ columns, the rows of the chosen columns get $k - 1$ and the other rows get $k$. For all to be even there may be no other rows, so $k = 12$, and then $k - 1 = 11$ is odd.

So they are independent in ordinary numbers as well. For a table of whole numbers with a relation between its columns has also one with fractions, since stripping it uses only fractions. Multiply by a common denominator and divide by common factors, until the multiples are whole numbers and not all even. Read as even and odd, this is a relation in the small arithmetic, in which not all multiples are $0$. There is none. So the rank is at least $12$, and with the silent list it is exactly $12$.
:::

:::try gcd
**Common divisors.** Write in row $i$ and column $j$ the greatest common divisor of $i$ and $j$, for $i, j$ from $1$ to $n$. What is the rank?
+++ A hint
Let $\varphi(d)$ be the number of fractions $\frac1d, \frac2d, \dots, \frac dd$ that cannot be shortened. Sort the fractions $\frac1m, \dots, \frac mm$ by their shortest form. What does this say about $m$?
+++ Another hint
Each of the $m$ fractions has a shortest form with a denominator $d$ that divides $m$. So $m$ is the sum of all $\varphi(d)$ with $d$ dividing $m$. Take $m = \gcd(i, j)$.
+++ Ours
$\gcd(i, j)$ is the sum of $\varphi(d)$ over all $d$ that divide $i$ *and* $j$. So the table is the sum of $n$ product tables, one for each $d$: with $u_i = 1$ if $d$ divides $i$ and $0$ if not, and with $\varphi(d)\,u_j$ for the columns.

This says only that the rank is at most $n$. But look at the lists. The list for $d$ has zeros before the place $d$, and a $1$ there. Now strip the table by pressing the places $(1,1), (2,2), \dots$ one after the other. The first press takes away the product table for $d = 1$, because $d = 1$ is the only one that touches the first row, and so on. The number that is pressed each time is $\varphi(d)$, and this is never $0$. So one presses $n$ times, and *the rank is $n$*.
:::

:::try memory
**A sequence and its table.** From an endless sequence $a_0, a_1, a_2, \dots$ make the endless table with $a_{i+j}$ in row $i$ and column $j$, both counted from $0$. For the Fibonacci numbers $0, 1, 1, 2, 3, 5, \dots$ what is the rank? What does it say about a sequence if this table has a finite rank $r$?
+++ A hint
In the Fibonacci table each column is the sum of the two before it.
+++ Another hint
If the rank is $r$, there is a relation between the first $r + 1$ columns. Look at the last column that takes part.
+++ Ours
From the third on, each column is a mixture of the first two, and these are independent, as they begin with $0, 1$ and $1, 1$. So the rank is $2$.

In general let the rank be $r$. All columns are mixtures of $r$ lists, so there is a relation between the columns $0, \dots, r$. If the sequence is not all zeros, let $k$ be the last column with a multiple that is not $0$. Divide by it. Then for all $i$
$$a_{i+k} = b_1a_{i+k-1} + b_2a_{i+k-2} + \dots + b_ka_i .$$
So each term is calculated from the $k \leq r$ terms before it, always by the same rule. ($k = 0$ would say that the sequence is zero.) *A sequence has a table of finite rank exactly if it can be continued by such a rule with a finite memory.* For the converse: with such a rule all columns are mixtures of the first $k$.
:::

:::try rounds
**Everybody once.** Some people want to play chess, each against each, exactly once. An evening goes like this: two groups are formed, not everybody has to belong to one, and everybody in the first group plays against everybody in the second. With $n$ people $n - 1$ evenings are enough: on the first evening one person plays against all others, and then goes home for good. Show that fewer are never enough.
+++ A hint
Give each person $i$ a number $x_i$. The sum of all products $x_ix_j$ over the pairs is then a sum over the evenings. Of what?
+++ Another hint
On one evening the sum is (sum of the first group) times (sum of the second group). Choose the $x_i$, not all $0$, so that on every evening the first factor is $0$, and also the sum of all $x_i$. When is that possible? Then look at the square of the sum of all $x_i$.
+++ Ours
Suppose that $m \leq n - 2$ evenings are enough. We ask for numbers $x_i$ such that on each evening the first group has the sum $0$, and all people together have the sum $0$. These are $m + 1 \leq n - 1$ equations with $n$ unknowns. So there is a solution in which not all $x_i$ are $0$. Now
$$0 = \Bigl(\sum_i x_i\Bigr)^2 = \sum_i x_i^2 + 2\sum_{i<j} x_ix_j .$$
Each pair meets on exactly one evening, so the last sum is the sum over the evenings of (sum of the first group) times (sum of the second group), and that is $0$. So the sum of the squares is $0$, and all $x_i$ are $0$. This is a contradiction.

The table with $0$ on the diagonal and $1$ elsewhere is here a sum of two product tables for each evening. The rank alone would only give $m \geq \frac n2$. Here one has to use as well that for each evening the two product tables are mirror images of each other.
:::

The last theorem is by Ronald Graham and Henry Pollak, who met it in 1971 when they worked on the addresses in a telephone network. The proof is Helge Tverberg's.

## Still open

**Conversations.** We know that a question needs at least as many bits as the logarithm of the rank. Is there also a promise in the other direction? László Lovász and Michael Saks conjectured in 1988 that a fixed power of the logarithm of the rank is always enough. Nobody has proved it or found a counterexample. Benny Sudakov and István Tomon proved in 2023 that a fixed multiple of the square root of the rank is enough, and that is far from it.

**Nine in place of four.** For tables with three rows and three columns the usual way needs $27$ multiplications. In 1976 Julian Laderman found a way with $23$. It is known that one needs at least $19$. Nobody knows the right number for real numbers. For the arithmetic of even and odd a paper of October 2026 says that it is $23$. It rests on a long calculation by computer.

**Not even and not odd.** Let the mayor demand that no club has a number of members divisible by $6$, while any two share a number that is. For a prime number in the place of $6$ our proof goes through, and there are at most $n$ clubs. One cannot divide by $2$ or by $3$ if $6$ counts as $0$, and there the proof breaks. For a long time it was not known whether more than $n$ clubs are possible. In 2025 Boris Bukh, Ting-Wei Chao and Zeyu Zheng showed that they are: for large $n$ almost $2n$. How many exactly, is not known.

:::answer 3
**How much is there in a table?** Answer for the last time. Say what one can count, in which arithmetic, and what changes when the numbers are only nearly right, or when there is a third direction.
:::

:::ours
**Our answer.** As many product tables, each made of a list for the rows and a list for the columns, as one has to add up to get it. This number, the rank, is the same when one looks for independent columns, or for independent rows, or strips the table by hand, whatever one presses. No sum can be shorter, because among more mixtures than lists there is always a relation.

The number belongs to a question about exact numbers. It can be used wherever one can add, subtract, multiply and divide, and in the arithmetic of even and odd it counts clubs and lamps. Read as a machine, a table with $n$ columns loses $n - r$ independent directions and lets $r$ through. If a table of answers has the rank $r$, no conversation settles the question with fewer than $\log_2 r$ bits.

If the numbers are only nearly right, the rank says little by itself. Then one asks how near there is a table of small rank. Measured by the stretch, the best ones are found by taking the largest product table first, each perpendicular to those before. Measured entry by entry, even the table with ones on the diagonal, for which nothing can be left out, is close to one of much smaller rank.

For boxes with three directions the least number of products still says how many multiplications a rule needs, if one may use mixtures at will. But it depends on the numbers that one allows, it can fall in the limit, and nobody knows a quick way to find it.
:::

:::found
- When a table is one list times another, and how much one must see of it to know all of it
- Why the largest number of independent rows is the largest number of independent columns
- Why more clubs than people are impossible, if the sizes are odd and the overlaps are even
- At least as many lines as points, if the points do not all lie on one line
- Which patterns of lamps can be reached, and why all lamps can always be lit when the wiring is symmetrical
- The best table of small rank, measured by the stretch
- Why comparing two files exactly costs as many bits as the file, and with coins only a few
- Three multiplications for complex numbers, and why real mixtures cannot do with two
- Why a box can be the limit of boxes that contain less
:::
