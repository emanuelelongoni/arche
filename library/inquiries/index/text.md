title: How many values
question: What does the index of a subgroup control?
design: index
needs: permutations and simple counting, remainders, prime numbers, vectors in the plane
colour: #6e4b00
form: chapters

# Three values
@ How many values can an expression take?

Write four numbers into the places $x_1, x_2, x_3, x_4$ of the expression
$$x_1x_2 + x_3x_4 .$$
Then let the numbers change places in all possible ways. There are $24$ ways. But the expression does not take $24$ values. Take $1, 2, 3, 4$. It is $14$, or $11$, or $10$, and nothing else.

:::piece values
:::

*Choose an expression.* All values are listed that arise when the four letters change places. Which numbers of values do you find, and which never?

:::try three
Why are there three values for $x_1x_2 + x_3x_4$, and why does each arise in equally many ways?
+++ A hint
Which of the $24$ moves of the letters do not change the expression at all?
+++ Ours
It depends only on which letter is multiplied by $x_1$. That can be $x_2$, $x_3$ or $x_4$. This gives $x_1x_2 + x_3x_4$, $x_1x_3 + x_2x_4$ and $x_1x_4 + x_2x_3$.

The expression remains as it is if $x_1$ and $x_2$ change places, if $x_3$ and $x_4$ do, and if the two pairs do. Together these are $2 \cdot 2 \cdot 2 = 8$ moves. If some move $g$ leads to another value, exactly the moves $gh$ lead there, where $h$ is one of the $8$. So each value arises $8$ times, and $24 : 8 = 3$.
:::

Let us keep this in general. The moves of some things are a **group** $G$: one can do one after the other ($gh$ means first $h$, then $g$), there is the move $1$ that does nothing, and each $g$ is undone by $g^{-1}$. The moves that do not change a certain expression are a group by themselves, a **subgroup** $H$. For every $g$ the elements $gh$ with $h$ in $H$ form a **lot** $gH$. Two moves give the same value exactly if they lie in the same lot. The number of lots is called the **index** of $H$ in $G$, and is written $[G : H]$.

:::law Values
Let an expression in $n$ letters be given, and let $H$ be the subgroup of the moves of the letters that do not change it. Then the number of its values is the index of $H$, and each value arises from as many moves as $H$ has. So the number of values divides $1 \cdot 2 \cdots n$.
:::

(Here a *value* is an expression too, with the letters in other places. For special numbers two of them may happen to agree.)

So with four letters $5$ or $7$ or $9$ values are impossible. And what is possible?

:::try every
Let $H$ be any subgroup of the moves of $n$ letters. Find an expression that is left unchanged by the moves of $H$ and by no others.
+++ A hint
First find an expression that every move except $1$ changes. Then make it even.
+++ Another hint
$x_1 + 2x_2 + 3x_3 + \dots$ is not a bad beginning, but sums of such expressions become too symmetric. Try a product of powers.
+++ Ours
Let $m = x_1x_2^2x_3^3 \cdots x_n^n$. Each move except $1$ makes another product of powers from it, since all exponents are different. Now add up the products $h(m)$ for all $h$ in $H$. If one applies a move of $H$ to this sum, the terms change places, and the sum stays as it is.

If a move $g$ leaves the sum as it is, it must take the term $m$ to one of the terms, $g(m) = h(m)$ with an $h$ in $H$. Then $h^{-1}g$ leaves $m$ alone, so it is $1$, and $g = h$ is in $H$.
:::

So asking for numbers of values is asking for indices of subgroups. For four letters there are all the numbers that divide $24$: $1, 2, 3, 4, 6, 8, 12, 24$.

## What is it good for?

Around 1770 Joseph-Louis Lagrange wanted to understand why one can solve equations of the third and fourth degree by formulas. His answer: because there are expressions with few values. Let $x_1, \dots, x_4$ be the four solutions of an equation of degree four. One does not know them. But take an expression that is made of the solutions by adding and multiplying and that no exchange of the letters changes. It can always be calculated from the coefficients, by adding and multiplying. The coefficients tell four such expressions at once: the sum $e_1$ of the four solutions, the sum $e_2$ of all products of two of them, the sum $e_3$ of all products of three, and the product $e_4$ of all four. For the three values of $x_1x_2 + x_3x_4$ one finds that their sum is $e_2$, that the sum of their products in pairs is $e_1e_3 - 4e_4$, and that their product is $e_1^2e_4 + e_3^2 - 4e_2e_4$. So one can write down the equation that has these three values as solutions. It is of degree *three*. Whoever can solve it has nearly won.

:::try cubic
Let $x_1, x_2, x_3, x_4$ be the solutions of $x^4 - 3x^2 + 1 = 0$. The coefficients say that $x_1 + x_2 + x_3 + x_4 = 0$, and that the sum of all six products of two solutions is $-3$. Show that the three values $x_1x_2 + x_3x_4$ and so on have the sum $-3$. Solve the equation, and calculate the three values.
+++ A hint
Put $y = x^2$.
+++ Ours
Each of the six products occurs in exactly one of the three values. So their sum is $-3$.

From $y^2 - 3y + 1 = 0$ follows $y = \frac{3 \pm \sqrt5}2$. Both are positive. Let $\pm s$ and $\pm t$ be the four solutions. Then $s^2t^2 = 1$, so $st = 1$ if $s$ and $t$ are positive, and $s^2 + t^2 = 3$. Pairing $s$ with $-s$ gives $-s^2 - t^2 = -3$. Pairing $s$ with $t$ gives $st + st = 2$, and pairing $s$ with $-t$ gives $-2$. The sum is $-3$. The solutions themselves need $\sqrt5$: they are $\frac{\pm1 \pm \sqrt5}2$. The three values are whole numbers.
:::

Then he turned to five letters. To bring down the degree in the same way, one would need an expression with fewer than five values that still tells something about the single solutions. He did not find a useful one. Was he only unlucky?

:::answer 0
**What does the index of a subgroup control?** A first answer, however rough: for an expression the index is the number of its values. What can such a number do?
:::

:::found
- The number of values of an expression, and why it is an index
- To each subgroup there is an expression
- Why a good expression makes an equation easier
:::

# Five letters
@ Why are three and four missing?

With five letters there are $120$ moves. The numbers $3$ and $4$ divide $120$. So counting does not forbid an expression with three or four values. But there is none.

:::try few
Suppose that an expression in five letters takes $m$ values. Each move of the letters also makes a move of the $m$ values: where the one stood, now another one stands. Let $m$ be $3$ or $4$. Why must there be a move of the letters, not $1$, that leaves *every* value in its place?
+++ A hint
How many moves do four things have?
+++ Ours
There are $120$ moves of the letters and at most $24$ of the values. So two different moves $g$ and $g'$ of the letters move the values in the same way. Then $g^{-1}g'$ is not $1$, and it leaves every value in its place.
:::

The moves of the letters that leave every value in its place are a subgroup $N$, and a special one. If $k$ is in it, then so is $gkg^{-1}$ for each $g$: undo $g$, change nothing among the values, do $g$ again. A subgroup with this property is called **normal**. And for five or more letters there are very few of those. [Apart from the smallest and the largest there is just one](A:grp.permutations.normal-subgroups-of-sn), the even moves, those made of an even number of exchanges.

:::try gap
Let $n \ge 5$. Show that an expression in $n$ letters with fewer than $n$ values takes only one or two values. Which expression takes two?
+++ A hint
If all even moves leave every value alone, how many moves of the values remain?
+++ Ours
Let there be $m < n$ values. The $m$ values have at most $1 \cdot 2 \cdots m$ moves, fewer than the $n$ letters have. So $N$ is not $\{1\}$. Then $N$ contains all even moves. So the subgroup $H$ of the moves that do not change the expression itself contains all even moves too. It is all, or half of all. So $m$ is $1$ or $2$.

Two values has the product of all differences, $(x_1 - x_2)(x_1 - x_3) \cdots (x_{n-1} - x_n)$, in which each pair occurs once. If two letters change places, only its sign changes.
:::

:::law Nothing between two and $n$
Let $n \ge 5$. An expression in $n$ letters takes one value, or two values, or at least $n$ values.
:::

With $n = 4$ this is false, as we have seen: $3$ lies between $2$ and $4$. That is why the equation of degree four can be brought down to degree three, and the one of degree five cannot be brought down in this way: an expression with three or four values does not exist, and one with a single value or with two says too little. (That there is no formula of any other kind either is a further theorem, and does not follow from this alone.)

What made this work? We knew only one number, the index $m$, and it gave us a *normal* subgroup. This is quite general, and has nothing to do with letters.

:::law Small index
Let $H$ be a subgroup of a group $G$, which may be infinite, and let its index $m$ be finite. Then $H$ contains a normal subgroup $N$ of $G$ whose index divides $1 \cdot 2 \cdots m$.
:::

:::try core
Prove it. Then conclude that an infinite group in which there is a subgroup of finite index $m \geq 2$ has a normal subgroup that is neither $\{1\}$ nor everything.
+++ A hint
An element $g$ takes the lot $xH$ to the lot $gxH$.
+++ Ours
Each $g$ moves the $m$ lots, and what $gg'$ does is what $g'$ and then $g$ do. Let $N$ be the set of the $g$ that leave each lot in its place. It is normal, as before. An element of $N$ leaves $H$ itself in its place, so $gH = H$, so $g$ is in $H$. Two elements $g$ and $g'$ move the lots in the same way exactly if $g^{-1}g'$ is in $N$. So the index of $N$ is the number of the moves of the lots that really occur. They form a subgroup of all $1 \cdot 2 \cdots m$ moves, so their number divides this.

If $G$ is infinite and $N$ has a finite index, $N$ is infinite, and so not $\{1\}$. It lies in $H$, which is not everything.
:::

So a small index leaves little room. Whoever has few lots can be seen in few moves, and if the group is large, much must be invisible.

:::read R:dev.grp.actions.n-factorial.small-index | When does a subgroup of small index force a normal one?
The same thought for finite groups, where one compares the number of elements with $1 \cdot 2 \cdots m$.
:::

## Six values

For five letters there are expressions with five values, for example $x_1$. Is there one with six? This is a surprise that Lagrange might have liked.

:::piece pentagons
:::

*Five letters stand in a circle. Neighbours are joined, and so are those who are not neighbours: a pentagon and a star. Press two letters, and they change places.* Below there are all figures that have occurred, where pentagon and star may also change their roles.

:::try six
How many ways are there to divide the ten pairs of five letters into two closed rounds of five? Write down an expression with six values.
+++ A hint
In how many ways can one put five letters in a circle, if turning and turning over do not count?
+++ Ours
There are $120$ ways to put the letters on the corners. Ten of them give the same pentagon, five turns and each of them turned over. So there are $12$ pentagons. The five pairs that do not occur in a pentagon form a round again, the star. A star is a pentagon too, with another order. So the twelve are six couples.

The expression
$$(x_1x_2 + x_2x_3 + x_3x_4 + x_4x_5 + x_5x_1)(x_1x_3 + x_3x_5 + x_5x_2 + x_2x_4 + x_4x_1)$$
is the product for the pentagon and the star. It has one value for each couple. Different couples give different expressions, because one can read off the two factors: they cannot be divided into factors any further, and a factor names its five pairs. (If such a sum were a product of two factors with letters in both, no letter could occur in both of them, since there are no squares. Then each letter of the one would be paired with each letter of the other. That makes $1 \cdot 4$ or $2 \cdot 3$ pairs, and not five. And a division into factors that cannot be divided is possible in only one way, up to numbers as factors.)
:::

So the $120$ moves of five letters also move *six* things, the couples. Different moves move them differently. For the moves that leave every couple in its place are a normal subgroup. If it were not $\{1\}$, it would contain all even moves, and then the couples would be moved in at most two ways. But one can get from one couple to each of the six. So five letters have a second picture, in which there are six.

With such an expression of six values one gets an equation of degree six for an equation of degree five. That does not look like progress. And yet it is useful. Let the equation have rational coefficients, and shift the solutions so that their sum is $0$. Let $A$ and $B$ be the two factors above, for the pentagon and for the star. Then $A + B$ is the coefficient $p$ of $x^3$, and so the six numbers $(A - B)^2 = p^2 - 4AB$ are the solutions of an equation of degree six with rational coefficients. If the equation of degree five cannot be divided into factors of smaller degree with rational coefficients, it can be solved by roots [exactly if this one has a rational solution](https://en.wikipedia.org/wiki/Quintic_function).

:::found
- For five letters no expression with three or four values
- From every finite index a normal subgroup
- Six couples of a pentagon and a star
:::

# Rooms
@ How many subgroups have the index $n$?

Turn the question round. Now the index is given, a number $n$, and we ask for all subgroups that have it. For this take the freest group with two letters. Its elements are the words in $a$, $b$, $a^{-1}$ and $b^{-1}$. A letter and its opposite, side by side, may be struck out, and otherwise there is no rule.

Such a subgroup looks like a house. There are $n$ rooms. In each room there are two doors that lead out, one with the sign $a$ and one with the sign $b$, and each room is entered by one door $a$ and by one door $b$. (A door may lead back into the same room.) A word is a way through the house. Read it from the right. For $a^{-1}$ go backwards through the door $a$ that leads into your room. Two words are multiplied by writing one after the other. You stand in the room $1$.

:::piece rooms
:::

*Change where the doors lead: choose a sign and press two rooms, and their doors change their goals.* The piece keeps a list of the houses with different ways.

:::try houses
Suppose that one can get from the room $1$ to every room. Let $H$ be the set of the words that lead from the room $1$ back to the room $1$. Show that $H$ is a subgroup of index $n$. Does each subgroup of index $n$ arise in this way?
+++ A hint
When do two words lead to the same room?
+++ Another hint
For the second question let the rooms be the lots.
+++ Ours
Read a word from the right. If $h$ and $h'$ lead from $1$ to $1$, so do $hh'$ and $h^{-1}$. Two words $g$ and $g'$ lead to the same room exactly if $g^{-1}g'$ leads from $1$ to $1$, that is, if $gH = g'H$. As one can get everywhere, there are as many lots as rooms.

Let a subgroup $H$ of index $n$ be given. Make a room for each lot $gH$. The door $a$ leads from $gH$ to $agH$, and the door $b$ to $bgH$. Let the lot $H$ be the room $1$. The word $g$ leads from there to $gH$, so all rooms are reached, and exactly the elements of $H$ lead back.
:::

So one has to count houses. And since doors are nothing but two moves of $n$ rooms, there are at most $(1 \cdot 2 \cdots n)^2$ of them. We write $n!$ for $1 \cdot 2 \cdots n$.

:::try count
Let $s_n$ be the number of the subgroups of index $n$. Show:
$$(n!)^2 = \sum_{k=1}^{n} s_k \cdot \frac{(n-1)!}{(n-k)!}\,\big((n-k)!\big)^2 .$$
Calculate $s_1, s_2, s_3$ and $s_4$.
+++ A hint
Take any two moves of $n$ rooms, also those with which one does not get everywhere. Let $k$ be the number of rooms that one can reach from the room $1$.
+++ Another hint
The $k$ reachable rooms make a house by themselves. How many ways are there to give names to its rooms other than $1$?
+++ Ours
A subgroup of index $k$ gives a house in which the room $1$ is fixed, and the others have no names yet. If they get the names $2, \dots, k$, there are $(k-1)!$ ways, and all are different, because each room is known by a word that leads there. In $n$ rooms one can give them names from $n - 1$ numbers, the first room any of $n - 1$, the next one any of $n - 2$, and so on. These are $\frac{(n-1)!}{(n-k)!}$ ways. The doors in the $n - k$ rooms that cannot be reached can lead as they like among one another: $\big((n-k)!\big)^2$ ways. Together that is the sum.

$n = 1$: $s_1 = 1$. $n = 2$: $4 = s_1 \cdot 1 \cdot 1 + s_2 \cdot 1$, so $s_2 = 3$. $n = 3$: $36 = s_1 \cdot 4 + s_2 \cdot 2 \cdot 1 + s_3 \cdot 2$, so $s_3 = 13$. $n = 4$: $576 = 36 \cdot 1 + 3 \cdot 3 \cdot 4 + 13 \cdot 6 + s_4 \cdot 6$, so $s_4 = 71$.
:::

:::law Only finitely many
A group that is generated by finitely many elements has for each $n \ge 1$ only finitely many subgroups of index $n$. With two generators there are at most $n \cdot n!$. The group of the words in two letters without rules has $1, 3, 13, 71$ for $n = 1, 2, 3, 4$.
:::

(For the bound: a subgroup of index $n$ has $(n-1)!$ houses with names, and there are at most $(n!)^2$ altogether. If there are rules, the lots make a house as before, and the house determines the subgroup. With $r$ generators there are at most $(n!)^r$ houses.)

This has a consequence that one does not expect. Take a group and a map $f$ from the group to itself with $f(xy) = f(x)f(y)$, which reaches every element. For finite groups such a map can send no two elements to the same place, for a reason of counting. For infinite groups this need not be so.

:::try onto
Let $G$ be generated by finitely many elements, and let $f$ be as above, with $f(k) = 1$. Show that $k$ lies in *every* subgroup of finite index.
+++ A hint
For a subgroup $H$ of index $n$ let $f^{-1}(H)$ be the set of all $x$ with $f(x)$ in $H$. What is its index?
+++ Another hint
How many subgroups of index $n$ are there? What does the map $H \mapsto f^{-1}(H)$ do to them?
+++ Ours
$f^{-1}(H)$ is a subgroup. $x$ and $y$ lie in the same lot of it exactly if $f(x)$ and $f(y)$ lie in the same lot of $H$. As $f$ reaches everything, there are $n$ lots here too.

Different $H$ give different $f^{-1}(H)$, since $H$ consists of the $f(x)$ with $x$ in $f^{-1}(H)$. So $H \mapsto f^{-1}(H)$ sends the *finitely many* subgroups of index $n$ to different ones, so it reaches each of them. So each subgroup of index $n$ is some $f^{-1}(H)$, and $k$ lies in it, because $f(k) = 1$ is in $H$.
:::

So if in a group with finitely many generators each element other than $1$ is missing in some subgroup of finite index, then a map $f$ of this kind never confuses two elements. [Words without rules](A:grp.free.residually-finite) in finitely many letters are such a group, and so are the whole numbers, for each number $k \ne 0$ is missing among the multiples of $|k| + 1$.

:::answer 1
**What does the index of a subgroup control?** A number that is only known to be finite has now said a lot. What follows from "finite index" alone, and what from "small index"?
:::

:::found
- A subgroup of index $n$ is a house with $n$ rooms
- $1, 3, 13, 71$, and a rule to go on
- If a group with finitely many generators is mapped onto itself, only what lies in all subgroups of finite index can be forgotten
:::

# Ways that come back
@ How much must one know to know all ways home?

Once more the words in two letters without rules, and a house with $n$ rooms, in which one gets everywhere. The words that lead from the room $1$ back to it are endlessly many. Can one describe them all with a few of them?

Mark some doors of the house *green*, just so many that one can walk from the room $1$ to every room along green doors, in one way only and without turning back. (Doors may also be used against their direction, for $a^{-1}$ and $b^{-1}$.) Such a green net is called a tree.

:::try tree
Show that a house in which one gets everywhere has such a green tree. How many green doors does it have, and how many doors are not green?
+++ A hint
Begin with the room $1$ alone. When can one add one more room?
+++ Ours
Let some rooms already be reached by green doors, each in one way. If they are not all, there is a door between a room that is reached and one that is not, because one gets everywhere. Colour it green. The new room is reached through this door only, and so in one way.

For each room other than the room $1$ one door has been coloured, so $n - 1$. There are $2n$ doors, $n$ with each letter. So $2n - (n - 1) = n + 1$ are not green.
:::

Now for each door that is not green there is a *round*: go from the room $1$ along green doors to its beginning, through it, and from its end along green doors back to the room $1$.

:::piece loops
:::

*Press the sign of a door that is not green, and see its round.* Take another house if you like.

:::try rounds
Show that each word that leads from the room $1$ back to the room $1$ is a product of rounds and undone rounds.
+++ A hint
Walk along the word. After each door go home along the green doors, and come back at once.
+++ Ours
Let the word lead through the rooms $1 = r_0, r_1, \dots, r_l = 1$. Between two steps, in the room $r_i$, insert the green way home and the green way back to $r_i$. That is nothing, for the two undo each other. Now the word is divided into pieces: from $1$ along green doors to $r_{i-1}$, through one door to $r_i$, and home. If the door is not green, this is its round, or the round undone. If it is green, the piece runs only along green doors and comes home. There is only one green way between two rooms without turning back, so everything can be struck out.
:::

:::try free
Show that between the $n + 1$ rounds there are no rules: a product of at least one round or undone round, in which no round stands next to itself undone, is not $1$.
+++ A hint
Each round passes a door that no other round passes. Can this step be struck out?
+++ Ours
Write down the product as a word in $a$ and $b$ and strike out what can be struck out. In each round the step through its own door, the one that is not green, has only green steps before and after it. Between the special steps of two neighbouring rounds there is a green way home and a green way out. Strike out in it what can be struck out. What is left is the green way from the end of the first door to the beginning of the second one, without turning back.

A special step cannot be struck out with a green one, for this must be the same door used backwards, and its door is not green. Can now a special step meet another one and be struck out with it? Then nothing would be between them, and the second would be the first one undone, so the second round would be the first round undone. That was excluded. So all special steps remain, and the word is not empty.
:::

:::law One more than the index
In the group of the words in two letters without rules let $H$ be a subgroup of the finite index $n$. Then $H$ is itself a group of words without rules, in $n + 1$ letters. With $r \ge 1$ letters instead of two there are $n(r - 1) + 1$.
:::

(With $r$ letters there are $rn$ doors, and $n - 1$ of them are green.) So with two or more letters, subgroups of large finite index are *larger* in one sense: they need more letters. The number of letters less one is multiplied by the index. For two letters, less one, this is $1 \cdot n$.

:::try even
Take all words of even length in two letters. Show that they are a subgroup of index $2$, and find three words from which they can all be made.
+++ Ours
The house has two rooms, and each door leads to the other room. Let the door $a$ from the room $1$ to the room $2$ be green. Three doors are left. Read from the right, their rounds are: out by $a$ and back by $a$, that is $aa$; out by $a$ and back by $b$, that is $ba$; out by $b$ and back through the green door, that is $a^{-1}b$.
:::

:::try rank
Let $G$ be any group that is generated by $r \geq 1$ elements, and $H$ a subgroup of the finite index $n$. Show that $H$ is generated by at most $n(r-1) + 1$ elements. Show that for an infinite index finitely many may not be enough: in the group of the words in $a$ and $b$ take those that contain as many $a$ as $a^{-1}$.
+++ A hint
For the first part make rooms from the lots of $H$. Which part of the reasoning still holds if there are rules?
+++ Another hint
For the second part look at the house: it is a line of rooms. How far does a finite number of words get?
+++ Ours
The rooms are the lots $gH$, and the $r$ generators are the doors. The green tree and the rounds are the same as before, and also the proof that each way home is a product of rounds. (Only that there are no rules between them is no longer certain.)

For the second part let a word lead to the room with the number (letters $a$) less (letters $a^{-1}$). The door $a$ leads from each room to the next one, and the door $b$ back into the same room. Suppose that finitely many words of $H$ were enough. Walking along each of them one gets only to finitely many rooms, let us say from $-s$ to $s$. Each of these words, and each of them undone, begins and ends in the room $0$. So all their products pass the doors $b$ only in these rooms, and striking out adds no new steps. But $a^{-s-1}\,b\,a^{s+1}$ is in $H$, nothing in it can be struck out, and it passes the door $b$ in the room $s + 1$.
:::

There is a strange consequence. In the group of the words in two letters a subgroup that is made of five letters without rules has either the index $4$, or an infinite one. One only has to count its letters, and one knows how thin it lies. (The number of letters is determined by the group: a group without rules in $r$ letters has $2^r - 1$ subgroups of index $2$. For in a house with two rooms the doors of each letter either exchange the two rooms or lead back into the same room, and the second must not happen for all letters.)

:::found
- For each house a green tree and $n + 1$ rounds
- A subgroup of index $n$ needs at most $n(r-1) + 1$ generators
- With an infinite index finitely many may not be enough
:::

# Every number is taken
@ Can one share out the numbers among a few rows?

The even numbers and the odd numbers share all whole numbers between them. One can divide the odd numbers once more. Then some numbers are taken in steps of $2$, some in steps of $4$, and again some in steps of $4$. A **row** with the step $m$ consists of all whole numbers that leave a certain remainder on division by $m$. It is a lot of the multiples of $m$, which have the index $m$ in the whole numbers.

:::piece cover
:::

*Take rows, until every number is taken.* First so that no number is taken twice. Then try it with steps that are all different.

:::try share
If finitely many rows with the steps $m_1, \dots, m_r$ take every number exactly once, then $\frac1{m_1} + \dots + \frac1{m_r} = 1$. Prove it. What can one say if some numbers are taken several times?
+++ Ours
Let $N$ be a common multiple of all steps. Among $N$ numbers in succession there are exactly $\frac N{m_i}$ from the row number $i$. Together these must be $N$.

If all are taken, some of them several times, the sum is larger than $1$. For then two rows have a number in common, and so also a number among each $N$ in succession.
:::

Each row takes a share, the inverse of its index. With this one sees at once that $\frac12 + \frac13 + \frac16 = 1$ might be possible. Try it. It does not work, for a row with the step $2$ and one with the step $3$ always meet, since $2$ and $3$ have no common divisor except $1$. Is there perhaps a better choice of different steps?

:::try largest
Rows with the steps $m_1, \dots, m_r$, at least two of them, take every number exactly once. Show that the largest step occurs at least *twice*.
+++ A hint
Let $m$ be the largest step, and suppose that it occurs once. Take a clock with $m$ hours and put a weight on the numbers: $x$ gets the arrow of length $1$ from the centre to the hour $x$. Add up the arrows.
+++ Another hint
What is the average of the arrows over a row with a smaller step $d$? Going on by $d$ turns the arrow by the same angle each time.
+++ Ours
As there are at least two rows, $m > 1$. Let $e(x)$ be the arrow of length $1$ to the hour $x$ on a clock with $m$ hours. Take $N$ numbers in succession, where $N$ is a common multiple of all steps.

In a row with the step $d < m$ the arrows are $e(c), e(c + d), e(c + 2d), \dots$, altogether $\frac Nd$, and after them it begins again from the front, because $N$ is a multiple of $m$. Turn all of them by $d$ hours. Then each becomes the next one, and the last one becomes the first. So the sum does not change if it is turned by $d$ hours. As $0 < d < m$, this is a real turn, and so the sum is $0$. In the same way the sum over all $N$ numbers is $0$.

In the one row with the step $m$ all arrows are equal, and there are $\frac Nm$. Their sum is not $0$. But the sums of all rows together must be the sum over all numbers. That is a contradiction.
:::

:::law The largest step
If finitely many rows, at least two, share all whole numbers so that each number is taken once, the largest step occurs at least twice.
:::

So with different steps it cannot be done without overlaps. *With* overlaps it can: take the numbers with the remainder $0$ on division by $2$, $0$ by $3$, $1$ by $4$, $3$ by $8$, $7$ by $12$ and $23$ by $24$.

:::try cover
Check that these six rows take every number.
+++ Ours
It is enough to look at $0$ to $23$, since all steps divide $24$. The even numbers and the multiples of $3$ are taken by the first two rows. There remain $1, 5, 7, 11, 13, 17, 19, 23$. The third row takes $1, 5, 13, 17$. The fourth takes $11$ and $19$, the fifth $7$ and $19$, and the last one $23$.
:::

Paul Erdős liked such systems of finitely many rows. Can the smallest step be as large as one likes, with all steps different? For a long time that was believed. In 2015 Bob Hough [showed](https://arxiv.org/abs/1307.0874) that it is not so. The smallest step is at most $10^{16}$, and later [others](https://arxiv.org/abs/1811.03547) came down to $616\,000$. A [new manuscript](https://arxiv.org/abs/2611.15110) of November 2026 gives $14\,000$. So from some size on it is impossible to take all numbers with finitely many rows whose steps are different, however large their number may be. (With infinitely many rows it is easy: go through the whole numbers one after the other, and take for each of them a row with a new, larger step.)

## In other groups

In any group let a lot of a subgroup of finite index have the inverse of this index as its *share*. If finitely many such lots cover the group, their shares have at least the sum $1$, and the sum is $1$ exactly if no element is taken twice. In a finite group one sees this by counting the elements. In an infinite group one counts something else. Let $D$ be what all the subgroups have in common. It has a finite index $N$ too, because a lot of $D$ is known if one knows in which lot of each of the finitely many subgroups it lies. A lot with the share $\frac1m$ consists of $\frac Nm$ lots of $D$, and there are $N$ of them in the whole group. This is a simple but strong tool.

:::try looks
A finite group $G$ has a subgroup $H$ that is not everything. For $g$ in $G$ the set $gHg^{-1}$ of all $ghg^{-1}$ is a subgroup too, the *look* of $H$ from $g$. Show that all looks of $H$ together are not the whole group.
+++ A hint
Let $m$ be the index of $H$. How many different looks can there be?
+++ Another hint
All looks contain the element $1$.
+++ Ours
If $g'$ lies in the lot $gH$, so $g' = gh$, then $g'Hg'^{-1} = ghHh^{-1}g^{-1} = gHg^{-1}$. So there are at most $m$ looks, one for each lot. Each has the share $\frac1m$ of the group. So together they could fill the group only if there are $m$ of them and no two have an element in common. But all contain $1$, and $m \geq 2$. So something is missing.
:::

So if $H$ is a subgroup of a *finite* group $G$, and each element of $G$ is $ghg^{-1}$ with some $h$ in $H$ and some $g$ in $G$, then $H$ is already everything. For infinite groups this can fail.

And infinite indices? We give a lot of a subgroup of infinite index the share $0$. That fits in the following sense: such lots alone never cover a group. (But for a cover in which both kinds occur, the sum can be $1$ although elements are taken twice. All whole numbers together are one lot with the share $1$, and one may add the row that consists of $0$ alone.)

:::try drop
A group is the union of finitely many lots of subgroups. Show that at least one of the subgroups has a finite index. Conclude: the plane is not the union of finitely many straight lines through the origin.
+++ A hint
Count how many *different* subgroups occur, and make their number smaller. Let $H$ be one of them, with infinite index.
+++ Another hint
Only finitely many lots of $H$ are used, so there is a lot $xH$ that is not used. By what is it covered?
+++ Ours
Suppose that all of them have infinite index. Among all such unions choose one with the smallest number of different subgroups. Let $H$ be one of them. Only finitely many lots of $H$ occur, and there are infinitely many. So some lot $xH$ does not occur. Two lots of $H$ have no element in common. So $xH$ is covered by the lots of the *other* subgroups. (So there are others.) Every other lot $yH$ is $yx^{-1} \cdot xH$, so it is covered by finitely many lots of the others too. So the lots of $H$ that occur can be replaced. Now one subgroup fewer is used, and that contradicts the choice.

The plane with addition is a group, and a line through the origin is a subgroup. Its lots are the lines parallel to it, infinitely many. So finitely many lines cannot cover the plane.
:::

:::found
- Finitely many rows that take each number exactly once have shares with the sum $\frac1{m_1} + \dots + \frac1{m_r} = 1$
- Their largest step occurs at least twice, by arrows on a clock
- The looks of a subgroup that is not everything never fill a finite group, and finitely many lots of infinite index never fill any group
:::

# The area of a cell
@ Can one see an index?

A piece in a fairy tale chess can jump by the vector $v$ or by the vector $w$, forwards or backwards, as often as it likes, on an endless board. Which squares does it reach? Let us put a point in the middle of each square. The points of the board are all pairs of whole numbers. The piece starts at $(0, 0)$. The points that are reached form a subgroup $L$.

:::piece cell
:::

*Pull the two vectors.* Points with the same number lie in the same lot of $L$. How many lots are there?

:::try area
Let $v$ and $w$ not lie on one line. Show that the number of lots is the number of whole points in the parallelogram with the sides $v$ and $w$, where of the border one counts only the two sides at the origin, without their far ends. Then show that this number is the *area* of the parallelogram.
+++ A hint
Every point of the plane is $sv + tw$. By a step of $L$ one can change $s$ and $t$ by whole numbers.
+++ Another hint
For the area take a very large square and fill it with moved copies of the parallelogram.
+++ Ours
Let $C$ be the parallelogram, with $0 \le s < 1$ and $0 \le t < 1$. From each whole point $sv + tw$ exactly one point of $C$ is reached by steps of $L$: subtract from $s$ and $t$ their whole parts. It is a whole point again. So each lot has exactly one point in $C$.

Move $C$ by all elements of $L$. The copies fill the plane without overlaps. As the elements of $L$ are whole vectors, each copy contains the same number $m$ of whole points. Let $c$ be the sum of the lengths of $v$ and $w$. Two points of $C$ never have a larger distance than $c$. Take a square with the side $R > 2c + 1$, with sides in the directions of the axes, and in its middle a smaller one with the side $R - 2c$. Let $k$ copies of $C$ lie completely in the large square. They cover the small one, because a copy that has a point in the small square does not reach the border of the large one.

These $k$ copies have the area $kF$, where $F$ is the area of $C$. So $kF$ lies between $(R - 2c)^2$ and $R^2$. And they contain $km$ whole points. A square with the side $S \geq 1$ contains at least $(S - 1)^2$ and at most $(S + 1)^2$ whole points. So $km$ lies between $(R - 2c - 1)^2$ and $(R + 1)^2$. If one divides by $R^2$ and lets $R$ grow, all four bounds come as near to $1$ as one likes. So $\frac{km}{kF}$ does too. But this is always $\frac mF$. So $m = F$.
:::

:::law The area of a cell
Let $v$ and $w$ be two whole vectors in the plane that do not lie on one line. The index of the subgroup that they generate in all whole vectors is the area of the parallelogram with the sides $v$ and $w$. For $v = (a, b)$ and $w = (c, d)$ it is $|ad - bc|$.
:::

(The formula for the area is the [determinant](A:lin.volume.eg-parallelogram).)

So the index can be seen and measured. A subgroup of the index $5$ has cells of the size $5$. If $v$ and $w$ are changed so that the same points are reached, the shape of the cell can change, but the area cannot.

:::try leaper
A knight jumps by $(1, 2)$ and by all vectors that come from it if one changes the signs or exchanges the two numbers, eight altogether. A *camel* jumps by $(1, 3)$ in the same way, a *zebra* by $(2, 3)$. In how many lots does the board fall for each of them?
+++ A hint
Which vectors can one make from $(1, 3)$ and $(3, 1)$, $(1, 3)$ and $(1, -3)$? Do the colours of the squares matter?
+++ Ours
From $(1, 2) + (1, -2) = (2, 0)$ and $(2, 1)$ the knight makes $(0, 1)$, so also $(1, 0)$, so everything: one lot.

The camel makes $(1, 3) + (1, -3) = (2, 0)$, and in the same way $(0, 2)$. With these $(1, 3)$ becomes $(1, 1)$. So it reaches all points with an even sum. It never reaches others, because each jump changes the sum by an even number. Two lots: it stays on its colour.

The zebra makes $(4, 0)$ from $(2, 3)$ and $(2, -3)$, and $(6, 0)$ from $(3, 2)$ and $(3, -2)$. So it makes $(2, 0)$, and in the same way $(0, 2)$. With these $(2, 3)$ becomes $(0, 1)$. So it reaches everything.
:::

How many subgroups of index $n$ are there in the board? For words in two letters there were $1, 3, 13, 71$. Now $a$ and $b$ may change places, and from $n = 3$ on there are fewer.

:::try sigma
Show that each subgroup of index $n$ of the whole vectors in the plane has exactly one pair of generators of the form $(d, 0)$ and $(k, e)$ with $de = n$ and $0 \le k < d$. How many are there for $n = 1, 2, 3, 4, 5, 6$, and for a prime?
+++ A hint
Let $(d, 0)$ be the first point of $L$ to the right of the origin on the horizontal axis. Let $e$ be the smallest height above the axis at which there are points of $L$.
+++ Ours
As the index is finite, some multiple of $(1, 0)$ is in $L$. So there is a smallest $d \geq 1$ with $(d, 0)$ in $L$, and then exactly the multiples of $d$ are on the axis. In the same way there is a smallest height $e \geq 1$, and the heights that occur are the multiples of $e$. At the height $e$ the points of $L$ have the distance $d$, so exactly one is $(k, e)$ with $0 \le k < d$. If a point of $L$ has the height $je$, subtract $j(k, e)$. A point on the axis remains. So these two generate $L$, the cell has the area $de$, and $de = n$. All three numbers are determined by $L$.

On the other hand each choice gives a subgroup of index $de = n$. For each divisor $d$ of $n$ there are $d$ choices of $k$. So the number is the *sum of the divisors* of $n$: $1, 3, 4, 7, 6, 12$. For a prime $p$ it is $p + 1$.
:::

:::law Sum of the divisors
The group of the whole vectors in the plane has exactly as many subgroups of index $n \geq 1$ as the sum of the divisors of $n$.
:::

:::answer 2
**What does the index of a subgroup control?** It was a number of values, a number of rooms, a share, and an area. What do these have in common? In which of these pictures would you explain it to a friend?
:::

:::found
- The index of a grid is the area of its cell
- The camel stays on its colour
- There are as many grids of index $n$ as the sum of the divisors of $n$
:::

# More points than lots
@ How does an index prove that something exists?

If there are more points than lots, two points lie in the same lot, and their difference lies in the subgroup. This is a very small thought. With it one can prove a theorem that is not small.

$$7 = 4 + 1 + 1 + 1, \qquad 15 = 9 + 4 + 1 + 1, \qquad 23 = 9 + 9 + 4 + 1 .$$

Three squares are not enough for these numbers. Are four always enough? Joseph-Louis Lagrange proved in 1770, the same year in which he counted values, that they are.

:::piece four
:::

*Choose a prime $p$, and go through the three steps.*

:::try seed
Let $p$ be an odd prime. Show that there are whole numbers $a$ and $b$ such that $p$ divides $a^2 + b^2 + 1$.
+++ A hint
How many remainders on division by $p$ do the numbers $a^2$ have? How many do the numbers $-1 - b^2$ have?
+++ Ours
$a$ and $a'$ have squares with the same remainder exactly if $p$ divides $(a - a')(a + a')$. So the numbers $0, 1, \dots, \frac{p-1}2$ have squares with different remainders. That is $\frac{p+1}2$ remainders. The numbers $-1 - b^2$ have just as many. Together these are $p + 1$, more than there are remainders. So one of the first is equal to one of the second, $a^2 \equiv -1 - b^2$.
:::

Now take the points $(x, y, z, w)$ of four whole numbers, and among them the subgroup $L$ of those for which $p$ divides both
$$z - (ax + by) \quad\text{and}\quad w - (bx - ay) .$$

:::try multiple
Show that the index of $L$ is $p^2$. Show that for each point of $L$ the number $x^2 + y^2 + z^2 + w^2$ is a multiple of $p$.
+++ Ours
Two points are in the same lot exactly if the two expressions have the same remainders for both. All $p \cdot p$ pairs of remainders occur, already for $x = y = 0$. So there are $p^2$ lots.

In $L$ we have, up to multiples of $p$, $z^2 + w^2 = (ax + by)^2 + (bx - ay)^2 = (a^2 + b^2)(x^2 + y^2)$, for the mixed terms cancel. So the sum of all four squares is $(1 + a^2 + b^2)(x^2 + y^2)$ up to multiples of $p$. The first bracket is divisible by $p$, by the choice of $a$ and $b$. So the sum is a multiple of $p$.
:::

:::try box
Find a point of $L$, not the origin, for which the sum of the four squares is smaller than $4p$.
+++ A hint
Take all points whose coordinates lie between $0$ and $s$, where $s$ is the largest whole number with $s^2 < p$. How many are there?
+++ Ours
There are $(s + 1)^4$ of them. As $(s+1)^2 \geq p$, and as a prime is not a square, $(s + 1)^2 > p$ and $(s+1)^4 > p^2$. So there are more points than lots. Two different ones lie in the same lot, and their difference is in $L$ and not the origin. Its coordinates lie between $-s$ and $s$, so each square is at most $s^2 < p$, and the sum is smaller than $4p$.
:::

So the sum is $p$, $2p$ or $3p$. If it is $p$, we have what we want. The two other cases can be repaired.

:::try repair
Let $x^2 + y^2 + z^2 + w^2 = 2p$. Find four squares with the sum $p$. Then do the same for $3p$, for $p > 3$.
+++ A hint
For $2p$: an even number of the four are odd. So they can be put into two pairs, so that the two in a pair are both even or both odd. Look at $\frac{x + y}2$ and $\frac{x - y}2$.
+++ Another hint
For $3p$: a square leaves $0$ or $1$ on division by $3$. So how many of the four are multiples of $3$? Use the identity
$$3(x^2 + y^2 + z^2 + w^2) = (x + y + z)^2 + (w + x - y)^2 + (w + y - z)^2 + (w + z - x)^2 .$$
+++ Ours
For $2p$ let $x, y$ be both even or both odd, and also $z, w$. Then
$$\left(\frac{x+y}2\right)^2 + \left(\frac{x-y}2\right)^2 + \left(\frac{z+w}2\right)^2 + \left(\frac{z-w}2\right)^2 = \frac{x^2 + y^2 + z^2 + w^2}2 = p ,$$
and all four are squares of whole numbers.

For $3p$ the sum is a multiple of $3$. So the number of those that are not multiples of $3$ is $0$ or $3$. If it were $0$, the sum would be a multiple of $9$, and $3$ would divide $p$. So it is $3$. Let $w$ be the multiple of $3$. Change the signs of $x, y, z$ so that all three leave $1$ on division by $3$. Then all four brackets on the right side of the identity are multiples of $3$. Divide the identity by $9$. On the left there is $\frac{3 \cdot 3p}9 = p$, and on the right there are four squares of whole numbers.
:::

:::law Four squares
Every prime is the sum of four squares of whole numbers, where $0$ is allowed.
:::

For $2 = 1 + 1 + 0 + 0$ and $3 = 1 + 1 + 1 + 0$ one sees it directly. And from the primes one gets to all whole numbers that are not negative. For $0$ and $1$ one sees it directly, and every other one is a product of primes. A product of two sums of four squares [is a sum of four squares again](A:nt.squares.euler-four).

Look at what the index has done. It said how many boxes there are, $p^2$. Everything else was to choose more than $p^2$ points that are close to one another. If two of them lie in one lot, their difference is in $L$, and it is short *because they are close*. *The smaller the index, the fewer points are needed, and the smaller is the box in which one finds enough of them.*

:::found
- With more points than lots, all in a small box, there is a short vector in the subgroup
- $p$, $2p$ or $3p$, and two repairs
- Every prime is a sum of four squares
:::

# Your turn
@ What does one number tell you?

## Four problems

:::try letters
**Six letters.** How many values do these expressions in six letters take: $x_1x_2x_3 + x_4x_5x_6$, then $x_1x_2 + x_3x_4 + x_5x_6$, then $x_1x_2 + x_2x_3 + x_3x_1$, and $x_1x_2 + x_2x_3 + x_3x_4 + x_4x_5 + x_5x_6 + x_6x_1$?
+++ A hint
There are $720$ moves. How many do not change the expression?
+++ Ours
*Two threes*: in each three the letters may change places, and the two threes too, $6 \cdot 6 \cdot 2 = 72$. So there are $10$ values.

*Three pairs*: in each pair the letters may change places, and the three pairs too, $2 \cdot 2 \cdot 2 \cdot 6 = 48$. So there are $15$.

*One triangle*: the three letters may change places, and the three others too, $36$. So there are $20$. That is the number of ways to choose three of six.

*A hexagon*: six turns, and each turned over, $12$. So there are $60$.
:::

:::try empty
**An empty cell.** Two whole vectors $v$ and $w$, not on one line, make a parallelogram that contains no whole points except its four corners. Show that its area is $1$. Show also: a triangle with whole corners that contains no other whole points, also not on its sides, has the area $\frac12$.
+++ Ours
In the half open cell, with only the two sides at the origin and without their far ends, the origin is the only whole point. So there is one lot, the index is $1$, and so is the area.

Move the triangle so that a corner is the origin, and let the other two be $v$ and $w$. The parallelogram with the sides $v$ and $w$ consists of the triangle and of a second one, which one gets from the first by the map $x \mapsto v + w - x$. This map takes whole points to whole points. So the second triangle has no other whole points either. So the parallelogram is empty and has the area $1$.
:::

:::try infinite
**No smallest one.** Let $G$ be an infinite group, and let $H$ have a finite index in $G$. Show that $H$ has an element other than $1$ in common with every infinite subgroup $K$ of $G$. Is it enough that the index is not finite but $H$ is infinite?
+++ A hint
In how many lots of $H$ can the elements of $K$ lie?
+++ Ours
$K$ has infinitely many elements, and there are finitely many lots. So there are two different elements $k$ and $k'$ of $K$ in the same lot of $H$. Then $k^{-1}k'$ is in $H$ and in $K$, and it is not $1$.

If the index is infinite, it is not enough that $H$ is infinite. In the plane of whole vectors the horizontal ones and the vertical ones are two infinite subgroups, and they have only the origin in common.
:::

:::try stretch
**Thin and yet near.** Show that a subgroup of index $n \geq 1$ of the whole vectors in the plane contains a vector $(x, y) \neq (0, 0)$ with $|x|$ and $|y|$ at most $\sqrt n$. Then find for each $n$ a subgroup of index $n$ that contains a vector of length $1$. And find for each square $n = s^2$ one in which no vector except the origin is shorter than $s$.
+++ A hint
Take the points with coordinates from $0$ to $s$, where $s$ is the largest whole number that is at most $\sqrt n$.
+++ Ours
There are $(s + 1)^2 > n$ points with coordinates from $0$ to $s$, and there are $n$ lots. Two different ones lie in the same lot, and their difference is in $L$. Its coordinates are at most $s \le \sqrt n$ in absolute value.

The subgroup that $(1, 0)$ and $(0, n)$ generate has the index $n$ and contains $(1, 0)$. The one that $(s, 0)$ and $(0, s)$ generate has the index $s^2$, and all its vectors are $s$ times whole vectors. So the index says that somewhere there is a vector which is not too long. It does not say that all are long.
:::

## Still open

**Twice the same index.** If the whole numbers are shared among finitely many rows, at least two, the largest step occurs at least twice. Marcel Herzog and Jochanan Schönheim asked in 1974 whether something like this is true in *every* group: if a group is shared out among finitely many lots of subgroups, at least two of them, so that each element is taken once, must two of the subgroups have the same index? It is known that it is enough to prove it for finite groups. For simple groups and for the groups of all moves of $n$ things Martino Garonzi and Leo Margolis [proved it in 2025](https://arxiv.org/abs/2509.25118). Two manuscripts of 2026 go further. Murali Menon proves it for all groups that are [solvable](https://arxiv.org/abs/2611.11002), that is, that can be taken apart into commutative ones step by step. Ali Uyar proves it for all finite groups whose number of elements has [at most five different prime divisors](https://doi.org/10.5281/zenodo.25139322). In general nobody knows.

**Odd steps.** Can one take all whole numbers with finitely many rows whose steps are all different, larger than $1$, and all *odd*? [Paul Erdős and John Selfridge asked this](https://www.erdosproblems.com/7). If there is such a system, the least common multiple of its steps [is divisible by $9$ or by $15$](https://arxiv.org/abs/1811.03547). A [new manuscript](https://arxiv.org/abs/2611.15110) of November 2026 proves that it is even divisible by $45$, and that the smallest step is at most $9$. A decision is missing.

:::answer 3
**What does the index of a subgroup control?** Give your answer for the last time. What does a small index force, what does a finite one, and what does the index not see?
:::

:::ours
**Our answer.** The index says in how many ways something looks different when the group moves it. So it is a count of values, of rooms, and of lots. If it is finite, it also says how much of the group a lot takes: the share is its inverse. For a subgroup of finite index among the whole points of the plane, the index is the area of a cell.

A small index leaves little room. The group moves few lots, and if it is larger than the group of all their moves, some move other than $1$ does not move them at all. So there is a normal subgroup other than $\{1\}$ inside the given one, and in five or more letters this forbids all expressions with three or four values. A finite index still brings a normal subgroup, there are only finitely many subgroups of each finite index if there are finitely many generators, and among more points than lots two are in the same one. For a finite index $n$ and $r \ge 1$ generators of the group, $n(r - 1) + 1$ generators are enough for the subgroup.

The index does not say how the lots lie. A grid of large index can have a very short vector, and two subgroups with the same index can be quite different.
:::

:::found
- $10$, $15$, $20$ and $60$ values with six letters
- An empty triangle has the area $\frac12$
- Short vectors from a small index, and two questions about sharing that are open
:::
