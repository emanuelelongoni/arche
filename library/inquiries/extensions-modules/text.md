title: Six screws
question: What remains when one has chosen as well as one can?
design: extensions-modules
needs: remainders; adding in groups; quotients of abelian groups
colour: #5e4b8b
form: chapters

# Six columns
@ How can a sixth of a turn fit into a column?

Balls are fixed to a tall column. Seen from above there are six **places** on a ring, numbered $0, 1, 2, 3, 4, 5$, and place $0$ follows after $5$. Over each place stand balls at equal distances. This distance is the same everywhere, and we call it one **step**. So over each place there is one ball on every step, and the column goes on for ever, upwards and downwards.

The column shall be **regular**: if one turns it by one place, one can lift it by some amount so that every ball comes to stand where a ball was. How much one has to lift is not said.

:::piece column
:::

*Choose a column. Then turn it by one place and lift it, until every ball covers a ball.* The rings show where the balls were, the full balls where they are now. Place $0$ is orange. We look slightly from above, so the pale balls at the back appear a little higher than they are.

:::try six
A turn by one place together with a lift by $c$ steps brings the column to itself. Show that $6c$ is a whole number.
+++ A hint
Do the same thing six times. What has happened to the places?
+++ Ours
After six times each place is back where it was, and the column is $6c$ higher. Every ball stands where a ball was. Over each place the balls have the distance $1$. So $6c$ is a whole number.
:::

So $c$ is one of the numbers $\frac a6$ with a whole number $a$. But for one and the same column many lifts are possible.

:::try again
Which other lifts belong to the same turn and the same column? How many different columns are there, if one does not mind which place is called $0$ and at which height it begins?
+++ A hint
Lift a ball by one whole step. What do you see?
+++ Another hint
Put a ball over place $0$ at height $0$. Where are all the others?
+++ Ours
If $c$ fits, then $c + n$ fits too for every integer $n$, because $n$ whole steps bring the column to itself. Nothing else fits: if $c$ and $c'$ fit, then turn by one place and lift by $c$, and take back the turn with the lift $c'$. The column is lifted by $c - c'$ and looks the same, so $c - c'$ is a whole number.

So the column determines $c$ up to whole steps, and $a = 6c$ up to multiples of $6$. Conversely $c$ determines the column. If one ball stands over place $0$ at height $0$, those over place $k$ stand at $k c$ plus whole numbers. So up to turning and lifting there are exactly six columns, one for each remainder of $a$ when it is divided by $6$.
:::

A turn with a lift is a **screw**. Let us write $x$ for the screw that leads one place on and climbs by $\frac a6$, and $e$ for the lift by one step without a turn. If one does $x$ six times, one has done $e$ exactly $a$ times. If we write the doing one after the other as addition, this is

$$6x = a\,e .$$

One may choose another screw that leads one place on, and these are the $x + ne$ with an integer $n$. Six times this screw is $(a + 6n)\,e$. *By choosing one can change $a$ by the multiples of $6$, and by nothing else.*

:::law Six columns
A regular column with six places has a remainder $a$ modulo $6$. It says: whoever goes once round with six equal screws has climbed $a$ steps, up to multiples of $6$. Two columns with the same remainder become the same after a turn and a lift.
:::

If $a = 0$, one can choose the screw that does not climb. Six times it is nothing at all. For the other five columns every choice climbs or falls. With $a = 1$ one can go up a sixth at each place, or down five sixths at each place. Or one goes up a sixth five times and then down five sixths, and is back at the same ball. One can choose where the disorder shall be, but it cannot be chosen away.

In crystals such columns occur. If the screw shall bring not only one column but the whole crystal to itself, a crystal that repeats in three independent directions, then only $2$, $3$, $4$ or $6$ places are possible, apart from the single place of a pure shift. The screws that really climb are written $2_1$, $3_1$, $3_2$, $4_1$, $4_2$, $4_3$ and $6_1$, $6_2$, $6_3$, $6_4$, $6_5$. These are [the eleven screw axes](https://en.wikipedia.org/wiki/Screw_axis) of the crystallographers. The small number is our remainder $a$, if the step is the smallest shift along the axis that brings the whole crystal to itself, and if one turns in the direction on which the crystallographers have agreed. For a single column in the crystal the smallest shift can be shorter.

:::answer 0
**What remains when one has chosen as well as one can?** For the column it was a number, or rather a remainder. Will something like this always remain? Write down what you suspect.
:::

# Left and right
@ When are two different columns nevertheless the same?

Put the column with $a = 1$ beside the one with $a = 5$. In the first a sixth of a turn climbs a sixth of a step. In the second it climbs five sixths. But as one may lift down by a whole step, in the second one can also say: it falls by a sixth.

:::try mirror
Show that the column $5$ is the mirror image of the column $1$. Which other pairs of mirror images are there among the six, and which columns are their own mirror image?
+++ A hint
In an upright mirror up remains up. What becomes of the direction in which one turns?
+++ Ours
In an upright mirror the numbers of the places run the other way round, and the heights remain. A screw that leads one place on and climbs $\frac a6$ becomes one that leads one place back and climbs $\frac a6$. Taken backwards it leads one place on and climbs $-\frac a6$. So $a$ becomes $-a$, which is $6 - a$.

The pairs are $1$ and $5$, and $2$ and $4$. The columns $0$ and $3$ are their own mirror images, because $-0 = 0$ and $-3$ has the remainder $3$.
:::

:::try upside
Somebody turns the column upside down. Does a column $1$ become a column $5$?
+++ A hint
Now two things are reversed.
+++ Ours
No. If one looks at the column from the other end, up and down are exchanged, and so are the two directions in which one can turn. The climb becomes $-\frac a6$ for a place *back*, and this is $\frac a6$ for a place on. So $a$ remains. This is why one can say of a screw that it is a right-handed screw without saying which end is the upper one.
:::

There are such pairs in nature. [Quartz](https://en.wikipedia.org/wiki/Quartz) crystals occur in two kinds that are mirror images of each other, although the building blocks are not left or right. The groups of their motions contain the screws $3_1$ in one kind and $3_2$ in the other.

Now forget the balls. We only keep the turns with a lift that bring a column to itself, and how one adds them. They are the pairs of a turn and a lift that fits it: the turn leads $k$ places on, and the lift is $\frac{ka}6$ plus a whole number. Call this group $E_a$. In it lie the whole steps, and they form a group like the whole numbers.

:::piece motions
:::

*Choose the number $m$ of places and the column $a$. Then press the motions.* You see how often one has to repeat the pressed one until nothing has moved, if this ever happens. On the right all balls are pushed to one side, so that only their heights can be seen. The ring shows the places from above. A line leads from each place to the place of the next higher ball. If several stand equally high, it leads to the first of them that one meets going on.

:::try pure
A column has $m$ places and the number $a$. How many turns *without* a lift bring it to itself, if one counts the turn by $0$ places too?
+++ A hint
The turn by $k$ places fits the lifts $\frac{ka}m$ plus a whole number. When is $0$ among them?
+++ Another hint
Let $g$ be the greatest common divisor of $a$ and $m$. When does $m$ divide $ka$?
+++ Ours
The turn by $k$ places does it exactly if $\frac{ka}m$ is a whole number, that is, if $m$ divides $ka$. Let $g$ be the greatest common divisor of $a$ and $m$, with $g = m$ if $a = 0$. Write $a = g a'$ and $m = g m'$. Then $m$ divides $ka$ exactly if $m'$ divides $k a'$, and as $m'$ and $a'$ are **coprime**, which means that their greatest common divisor is $1$, exactly if $m'$ divides $k$. Among the numbers from $0$ to $m - 1$ there are $g$ multiples of $m'$. So there are $g$ such turns.
:::

For six places we get $6, 1, 2, 3, 2, 1$ for $a = 0, 1, 2, 3, 4, 5$. So $E_1$ and $E_2$ are really different: in $E_2$ there is a half turn, and if one does it twice, nothing has happened. In $E_1$ no motion except the one that does nothing ever comes back to the beginning.

:::try side
Look at the column from far away, from the side, and only at the heights at which there are balls. What do you see? Can one tell from this whether the column is $1$ or $5$?
+++ A hint
The heights are the numbers $\frac{ka}m + n$. Which is the smallest one above $0$?
+++ Ours
The heights are $\frac{ka + nm}m$ with whole numbers $k$ and $n$. The numbers $ka + nm$ are just the multiples of $g$, [the greatest common divisor](A:nt.division.linear-equation). So the heights are the multiples of $\frac gm$, and at each of them stand $g$ balls. For $a = 1$ and $a = 5$ both times $g = 1$. From the side one cannot tell a column from its mirror image, and in general one only sees $g$.
:::

Mirror images have the same group: one only has to take $x' = -x$ for the new screw. But the same group can also occur without a mirror. With *eight* places the only pure turn of the columns $1$ and $3$ is the one that does nothing. So a motion is known by its lift, and in both columns the lifts are all multiples of $\frac18$. Both groups are like the group of these multiples. These columns are not mirror images of each other, since $-1$ is $7$.

:::law The same steps, the same group
Let $a$ and $b$ be the numbers of two columns with $m$ places. A **matching** of the two groups of motions is [an isomorphism](A:grp.homs.isomorphic-groups) that sends the whole steps of the first exactly onto the whole steps of the second. There is a matching exactly if there is a number $v$ coprime to $m$ such that $a$ and $vb$ have the same remainder modulo $m$.
:::

:::try match
Prove the law.
+++ A hint
A matching sends $e$ to $e$ or to $-e$. Where can it send $x$? Think of the place first.
+++ Another hint
If $x$ goes to the element $v y + n e$, where $y$ is the screw of the second column, then $6x$, or rather $m x$, goes to $m$ times this.
+++ Ours
Let $x$ and $y$ be the screws, so $m x = a e$ and $m y = b e$. Suppose that there is a matching. The steps go to the steps, so $e$ goes to $\varepsilon e$ with $\varepsilon = 1$ or $\varepsilon = -1$. Let $x$ go to $v y + n e$. Up to steps every motion of the first column is a multiple of $x$. So up to steps every motion of the second column is a multiple of $v y$. This means that every place is reached if one always goes on by $v$ places, so $v$ and $m$ are coprime. Now $m x = a e$ goes to $m(v y + n e) = (vb + mn)\,e$, and also to $\varepsilon a e$. So $\varepsilon a$ and $vb$ have the same remainder, and $a$ and $\varepsilon v b$ too. The number $\varepsilon v$ is coprime to $m$ too.

Conversely let $a = v b + m n$. Send $e$ to $e$ and $x$ to $v y + n e$. So $kx + le$ is to go to $k(vy + ne) + le$. Does this depend on how a motion is written in this form? If $kx + le = 0$, the place says that $k = qm$ with an integer $q$, and the height says that $qa + l = 0$. Then the image is $q(vb + mn)\,e + le = (qa + l)\,e = 0$. So the image depends only on the motion, and sums go to sums. As $v$ and $m$ are coprime, every place is reached, and with the steps every motion. If a motion $k x + l e$ goes to $0$, then $kv$ is a multiple of $m$, so $k$ is one, and $k x + l e$ is a multiple of $e$. But $e$ goes to $e$, so the motion is $0$.
:::

Only the remainder of $v$ modulo $m$ matters. For six places it is $1$ or $5$, and so two columns with matching groups are equal or mirror images. With eight places it is $1$, $3$, $5$ or $7$, and the four columns $1, 3, 5, 7$ have one group. There is a simpler way to see whether two groups match.

:::try turns
Show that the groups of two columns with $m$ places match exactly if both columns have equally many pure turns.
+++ A hint
The number of pure turns is the greatest common divisor $g$ with $m$. One direction can be read off the law.
+++ Another hint
Write $a = g a'$, $b = g b'$ and $m = g m'$. First find $w$ such that $a'$ and $w b'$ have the same remainder modulo $m'$. Then change $w$ by a multiple of $m'$, until it is coprime to $m$ too.
+++ Ours
A matching sends pure turns to elements that come back to the beginning after some repetitions. These are again the pure turns. So their numbers are equal.

Conversely let $g$ be the same for both. Then $a'$ and $b'$ are coprime to $m'$. So [there are integers $u$ and $z$](A:nt.division.linear-equation) with $u b' + z m' = 1$, and $u b'$ and $1$ have the same remainder modulo $m'$. Put $w = a' u$. Then $w b'$ and $a'$ have the same remainder. Both $a'$ and $u$ are coprime to $m'$, so $w$ is too. Let $t$ be the product of the prime numbers that divide $m$, but neither $m'$ nor $w$, with $t = 1$ if there are none, and put $v = w + t m'$. A prime number $p$ that divides $m$ does not divide $v$: if $p$ divides $m'$, it divides $t m'$ and not $w$. If $p$ divides $w$, it divides neither $t$ nor $m'$. If it divides neither $m'$ nor $w$, it divides $t$ and not $w$. So $v$ and $m$ are coprime, and $a = g a'$ and $v b = g v b'$ have the same remainder modulo $g m' = m$. Now use the law.
:::

:::read R:dev.mod.glue.one-rule.sixfold-is-two | What do you get if you add to the integers a new number $x$ with $6x=2$?
There the groups of all six columns are found and named.
:::

What distinguishes the columns $1$ and $3$ with eight places? Not the group, and not a mirror, but *which* motion is called the turn to the next place. Set both in the piece above and look at the ring: in the column $1$ one sees an octagon, in the column $3$ a star.

:::found
Two columns can differ although their groups are alike. A column is more than its group: it also says what a step is, and where each motion leads.
:::

# Ten ones are one ten
@ Can one choose the digits so that one never has to carry?

Whoever adds $27$ and $35$ says: seven and five are twelve, write two, *carry one*. Where does the one come from? And must it be?

Think of the whole numbers as a column with ten places. A place is a last digit, and one step is one ten. The number $1$ is a screw that leads one place on, and ten times this screw is one step. *Ten ones are one ten:* this is $10 x = 1\,e$, the column with $m = 10$ and $a = 1$.

To write numbers one chooses for each place one number that stands there. We are used to $0, 1, 2, \dots, 9$. But $9$ and $-1$ stand at the same place, and so do $4$ and $14$. With $-1$ in place of $9$ one would write $29$ as three tens and the digit $-1$. Whoever says "a quarter *to* nine" does something like this, and so did the Romans with their $IX$.

Let a **choice** contain exactly one number for each of the ten places. If one adds two chosen numbers, the sum stands at some place, and there another number may have been chosen. The difference between the sum and the chosen one is a multiple of $10$. This is the **carry**. For $7 + 5 = 12$ it is $12 - 2 = 10$, the one ten that one means by "carry one". If it is $0$, nothing is carried.

:::piece digits
:::

*Change the choice by pressing the digits.* A press turns $7$ into $-3$, the next one $-3$ into $17$, and the third brings back the $7$. In the table stands a square for each of the $100$ pairs, light if nothing is carried and dark if there is a carry. Make the dark part as small as you can.

:::try usual
With the usual digits $45$ of the $100$ pairs have a carry. Explain this number without counting squares.
+++ A hint
For which $j$ is $i + j \ge 10$?
+++ Ours
For the digit $i$ these are the $i$ digits $j$ from $10 - i$ to $9$. So there are $0 + 1 + 2 + \dots + 9 = 45$ pairs.
:::

:::try never
Show that with no choice of the ten numbers all carries are $0$.
+++ A hint
Suppose that the sum of any two chosen numbers is chosen. How many numbers have then been chosen?
+++ Another hint
At place $1$ a number $d$ different from $0$ has been chosen. What about $d + d$, and $d + d + d$?
+++ Ours
If nothing were carried, the sum of two chosen numbers would always be a chosen number. At place $1$ the chosen number is $d \ne 0$. Then $d + d$, $d + d + d$ and so on would all be chosen. These are infinitely many numbers, and only ten have been chosen.
:::

It cannot be avoided. But how many carries *must* there be? The answer has long been known, and it is astonishingly simple. The following proof is in [a paper by Diaconis, Shao and Soundararajan](https://arxiv.org/abs/1309.0434).

:::try least
Ten different numbers are chosen, and $c$ of them are greater than $0$. Let them be $y_1 < y_2 < \dots < y_c$. Show: among the pairs of two such numbers there are at least $1 + 2 + \dots + c$ whose sum has not been chosen. We count $(y, z)$ and $(z, y)$ as two pairs.
+++ A hint
Begin with the largest, $y_c$. What about $y_c + y_1$, $y_c + y_2$, up to $y_c + y_c$?
+++ Another hint
The $c$ sums $y_i + y_1, \dots, y_i + y_c$ are different from each other and larger than $y_i$. How many chosen numbers are larger than $y_i$?
+++ Ours
Fix $y_i$. The $c$ sums $y_i + y_1, \dots, y_i + y_c$ are different, and all of them are larger than $y_i$. Of the chosen numbers only $c - i$ are larger than $y_i$. So at most $c - i$ of the sums have been chosen, and at least $i$ have not. For $i = 1, \dots, c$ together these are at least $1 + 2 + \dots + c$.
:::

:::try twentyfive
Conclude that each choice of ten digits has at least $25$ carries, and find a choice with exactly $25$.
+++ A hint
For the numbers below $0$ the same holds. At most one of the ten is $0$.
+++ Ours
There is a carry exactly if the sum has not been chosen. Change all signs, and the last task also speaks about the numbers below $0$. Let $c$ of the chosen numbers be above $0$ and $d$ below. Then $c + d$ is $9$ or $10$. In pairs of two numbers above $0$ there are at least $\frac{c(c + 1)}2$ carries, and in pairs of two numbers below $0$ at least $\frac{d(d + 1)}2$. For $c + d = 9$ the sum is smallest if $c$ and $d$ are as equal as possible, $5$ and $4$. This gives $15 + 10 = 25$. If $c + d = 10$, it is at least $15 + 15 = 30$.

Take $-4, -3, \dots, 4, 5$. There is a carry if the sum is above $5$ or below $-4$. Above $5$ are $1 + 2 + 3 + 4 + 5 = 15$ pairs, below $-4$ there are $1 + 2 + 3 + 4 = 10$. Together these are $25$.
:::

With such digits one carries in a quarter of the cases, and with the usual ones in almost half. But something is the same for all choices.

:::try sum
Let $s$ be the number chosen for place $1$. Add $s$ to each of the ten chosen numbers, one after the other, and add up the ten carries. Show that the result is $10 s$. What follows for the number of tens that have been carried altogether?
+++ A hint
A carry is $s + z - w$, where $w$ is the number chosen for the place of $s + z$. If $z$ runs through all chosen numbers, what does $w$ do?
+++ Ours
If $z$ runs through all ten chosen numbers, the place of $s + z$ runs through all places, and so $w$ runs through all chosen numbers too, only in another order. In the sum of all $s + z - w$ the $z$ and the $w$ cancel. What remains is $10 s$.

These are $s$ tens. As $s$ stands at place $1$, it is $1$ or $11$ or $-9$ and so on. So the number of the tens that are carried has the remainder $1$ modulo $10$, *whatever has been chosen*.
:::

With the usual digits there is a single carry when one adds $1$: at $9 + 1$. With the digits from $-4$ to $5$ it is at $5 + 1$. One can move the disorder, one can cut it into pieces, but one cannot remove it. The sum always betrays the column.

:::law What no choice changes
Let $m$ places on a ring be given, and for each place a chosen element over it. Let $s$ be chosen for place $1$. If one adds $s$ to each chosen element, the sum of all $m$ carries is $m s$. If one chooses differently, it changes only by $m$ times a step. For the column with the number $a$ it is $a$ steps, up to multiples of $m$.
:::

So we need not try all choices, and there are infinitely many of them. One row of the table is enough, for any choice, and we know what the best choice cannot remove.

:::answer 1
**What remains when one has chosen as well as one can?** You know a number that no choice changes, and you know that at least $25$ carries remain. What would you answer now? Are these two things the same?
:::

# Two columns in one
@ Can one add two ways of climbing?

Put two columns with six places side by side, with the numbers $a$ and $b$. Now make a third one. Over each place it has balls at all heights that are the sum of a height of the first and a height of the second column over this place.

:::piece adding
:::

Let us call a column **flat** if its number is $0$: all its balls stand at whole heights. *Set both columns so that the third one is flat.* Below them stands how the third one climbs.

:::try numbers
Show that the third column is regular again, and find its number. What happens if one takes the same column six times?
+++ A hint
Turn all three by one place at the same time.
+++ Ours
Turn all by one place and lift the first by $\frac a6$ and the second by $\frac b6$. Both look the same as before, so the third one, lifted by $\frac{a + b}6$, does too. Over each place the heights of the third are one height plus the whole numbers, so there is one ball on each step. Its number is $a + b$, taken modulo $6$. Six times the same column gives $6a$, and this has the remainder $0$. *Six equal columns make a flat one, whatever they were.*
:::

So the six columns form a clock. The flat one is its zero, and the mirror image of a column is what one must add to get the flat one.

Does this also work for carries, where nobody has drawn a column? Let us say in general what we have been doing. There is an abelian group $E$, and in it lies a subgroup $A$, the **steps**. The **places** are the elements of $C = E/A$. Let there be finitely many places. A **choice** takes one element $s(c)$ of $E$ over each place $c$. The **carry** is

$$f(c, d) = s(c) + s(d) - s(c + d) ,$$

and it is a step. All carries together form a **table**. With the usual digits $E$ consists of the whole numbers, $A$ of the multiples of $10$, the places are the ten last digits, and $s(7) = 7$, $f(7, 5) = 7 + 5 - 2 = 10$.

:::try table
Show that $f(c, d) = f(d, c)$ and

$$f(c, d) + f(c + d, u) = f(d, u) + f(c, d + u) .$$

What does the second rule say about adding three digits in a column?
+++ A hint
Write down what $s(c) + s(d) + s(u)$ is if one adds from the left, and what it is if one adds from the right.
+++ Ours
The first is clear, because $E$ is abelian. For the second, both sides are $s(c) + s(d) + s(u) - s(c + d + u)$: on the left $s(c + d)$ appears once with minus and once with plus, on the right $s(d + u)$. It says that the sum of all carries is the same, whether one begins adding at the top or at the bottom.
:::

:::try back
Conversely, let a table $f$ of steps with both rules be given for places $C$ and steps $A$. Build a group from it that has this table for some choice.
+++ A hint
Its elements shall be pairs: a step and a place. How would you add $27 = (2, 7)$ and $35 = (3, 5)$, if the steps are counted as tens?
+++ Another hint
Put $(p, c) + (q, d) = (p + q + f(c, d),\ c + d)$. First think of a table with $f(0, 0) = 0$. Then $(0, 0)$ does nothing, and $(p, 0)$ is the copy of the step $p$. For the general case find out what the second rule with two zeros says about $f(0, d)$.
+++ Ours
Add pairs by $(p, c) + (q, d) = (p + q + f(c, d),\ c + d)$. The second rule says that one may put the brackets as one likes, and the first that the order does not matter.

If one puts $c = d = 0$ into the second rule, one gets $f(0, 0) + f(0, u) = f(0, u) + f(0, u)$, so $f(0, u) = f(0, 0)$ for every $u$. Call this $n$. Then $(-n, 0)$ does nothing: $(-n, 0) + (q, d) = (-n + q + n, d)$. And $(p, c)$ is taken back by $(-n - p - f(c, -c),\ -c)$. So this is an abelian group. The pairs $(p - n, 0)$ form a copy of $A$, since $(p - n, 0) + (q - n, 0) = (p + q - n, 0)$. The places are the second entries. Choose $s(c) = (0, c)$. Then $s(c) + s(d) = (f(c, d), c + d)$. This is $s(c + d)$ plus the step $(f(c, d) - n, 0)$, which is the copy of $f(c, d)$.
:::

And if one begins with a group $E$ and the table of a choice $s$? Then send $(p, c)$ to $p + s(c)$. Every element of $E$ is hit exactly once: its place gives $c$, and $p$ is what is left when $s(c)$ is taken away. By the definition of the carry, sums go to sums. The copy $(p - n, 0)$ of the step $p$ goes to $p - n + s(0)$, and this is $p$, since $s(0) = f(0, 0) = n$. So one gets back the old group with its steps, its places and its choice. *A table is as good as a group with its steps and places, together with a choice.* If one chooses other elements, $s(c) + t(c)$ with steps $t(c)$, the table changes by

$$t(c) + t(d) - t(c + d) .$$

A table of this form is called **free**. It comes from choosing only. If the table of a choice $s$ is free, then $s(c) - t(c)$ is a choice without any carry, because the steps $t(c)$ take away exactly what was carried.

Tables can be added, square by square, and free tables remain free. So we may add the *ways* in which places can stand on steps, as we have added the columns. Two tables mean the same way if their difference is free. *What remains when one has chosen is a table up to free tables.* These classes form a group. It is called $\operatorname{Ext}(C, A)$.

For six places on a ring and steps like the whole numbers these classes are our six columns. For let any table be given. In the group that belongs to it take an element $x$ over place $1$. Then $6x$ is a step $ae$. Choose $kx$ over place $k$, for $k$ from $0$ to $5$. The carry of $i$ and $j$ is $0$ if $i + j < 6$ and $ae$ otherwise. So the given table differs only by a free one from this table, which we call $f_a$. With $x + ne$ in place of $x$ one gets $f_{a + 6n}$, so $a$ may be taken from $0$ to $5$. Two of these six tables do not differ by a free one, because adding a free table changes the sum of the row of place $1$ by a multiple of $6$. And $f_a + f_b = f_{a + b}$, so adding the classes is adding the numbers $a$. So $\operatorname{Ext}(\mathbb Z/6, \mathbb Z)$ is a clock with six hours, and the flat column stands at $0$.

:::read R:dev.mod.glue.sum.where-did-they-go | Can one add two ways of sticking modules together?
There $E$ with its steps and places is called an extension of $C$ by $A$. Two of them are added without tables, by pairs over the same place, and one sees where the elements of finite order go.
:::

Six equal columns were flat. Is this always so? For ten places and any table of steps, are ten copies of the table free? There is a proof in one line that would be hard to guess. The idea is to give to each place the sum of its own row.

:::try rows
Let there be $n$ places, and let $f$ be a table. Show that $n f$ is free.
+++ A hint
Everybody adds up their own row: $t(c)$ is the sum of all $f(c, u)$.
+++ Another hint
Add the second rule over all $n$ places $u$.
+++ Ours
Let $t(c)$ be the sum of $f(c, u)$ over all places $u$. Add the rule $f(c, d) + f(c + d, u) = f(d, u) + f(c, d + u)$ over all $u$. On the left one gets $n f(c, d) + t(c + d)$. On the right the first summands give $t(d)$. In the second ones $d + u$ runs through all places when $u$ does, so they give $t(c)$. So

$$n f(c, d) = t(c) + t(d) - t(c + d) .$$
:::

:::law As many copies as places
Let there be $n$ places. Then $n$ times each table is free. If in addition each step is $n$ times exactly one step, then the table itself is free, and one can choose without a carry.
:::

The second sentence follows from the first: divide $t(c)$ by $n$. In other words: *if one can divide each step by the number of places in exactly one way, nothing remains.*

:::try clock
On a clock with $36$ hours let the steps be the multiples of $4$, so the places are the remainders $0, 1, 2, 3$. Choose one hour over each place so that nothing is ever carried. How does the law find it?
+++ A hint
The chosen hours must form a group with four elements.
+++ Ours
Choose $0, 9, 18, 27$. Their remainders modulo $4$ are $0, 1, 2, 3$, and the sum of two of them is again one of them. There are nine steps, and four times a step runs through all nine, as $4$ and $9$ are coprime. So one can divide by $4$ among the steps. With the hours $0, 1, 2, 3$ the sum of the row of place $1$ is the only carry, $1 + 3 = 4$. To divide it by $4$ we may not take $1$, for this is no step. We need a multiple of $4$ whose fourfold is $4$ on the clock. This is $28$, because $4 \cdot 28 = 112 = 4 + 3 \cdot 36$. Then $1 - 28 = -27$, and this is the hour $9$.
:::

And if one cannot divide in this way? Then something can remain, but it need not: the flat column has a perfect choice. For any of our columns with $m$ places one can leave the group $E$ and allow all lifts, not only those that bring the column to itself. Now one may choose over each place the pure turn, and nothing is carried. But the turn by $k$ places brings balls to balls only if $\frac{ka}m$ is a whole number. The lifts that fit differ from $\frac{ka}m$ by whole steps. *What remains is what whole steps cannot repair.*

# Two ninths
@ Can one come close to a perfect choice without there being one?

At least $25$ carries among $100$ pairs: we have proved this by looking at the largest number. In a clock there is no largest number. Take the numbers modulo $100$, still with the multiples of $10$ as steps. A sum may now run once round and perhaps meet a chosen number from the other side. Can one choose the ten numbers so that only five carries are left, or one?

First let us see whether a perfect choice exists at all.

:::try hundred
Show that on the clock with $100$ hours, with the multiples of $10$ as steps, there is no choice without a carry.
+++ A hint
Add the number chosen for place $1$ ten times.
+++ Ours
Let $s$ be chosen for place $1$. Without any carry the chosen numbers would be closed under addition, and $10 s$ would be the number chosen for place $0$. For the same reason the number $z$ chosen for place $0$ satisfies $z + z = z$, so it is $0$. But $s = 1 + 10 k$, and $10 s = 10 + 100 k$ is the hour $10$, not $0$.
:::

Somebody has made a clumsy choice, and in a few of the pairs a carry occurs. We cannot see whether it could be avoided. But we can let the places **vote**. If nothing is ever carried, then $s(c) = s(c + u) - s(u)$ for each place $u$. So each $u$ has an opinion on what should be chosen over $c$. If only few pairs have a carry, most of them should agree.

An example: in a flat column with $24$ places let the pure turn be chosen over each place, only over place $2$ a turn that is one step too high. What should stand over place $5$? The place $u = 4$ says $s(9) - s(4)$, a pure turn. Only $u = 2$ and the place $u$ with $5 + u = 2$ say something else. And over place $2$ itself almost all others say: a pure turn.

:::piece vote
:::

Here a flat column with $24$ places is cut open and laid out in rows. A full dot shows the height that has been chosen over a place, and on the thick line it is a pure turn. *Spoil the choice by pressing other dots, then let the places vote.* The share of the pairs with a carry is given. Up to which share is the vote always right?

Let there be $n$ places, and let $\delta$ be the share of the $n^2$ pairs $(c, d)$ with a carry different from $0$. If a place or a list is chosen *by chance*, here and later, each one is equally likely. If one chooses several times, the choices are independent, and the same one may come again.

:::try agree
Fix a place $c$. Choose places $u$ and $v$ by chance, independently of each other. Show that $u$ and $v$ have the same opinion on $c$ with a chance of at least $1 - 2\delta$.
+++ A hint
The same opinion means $s(c + u) + s(v) = s(c + v) + s(u)$. What stands over the place $c + u + v$?
+++ Another hint
If the pair $(c + u, v)$ has no carry, then the left side is $s(c + u + v)$. If $u$ and $v$ run through all places, what does this pair do?
+++ Ours
If the pair $(c + u, v)$ has no carry, then $s(c + u) + s(v) = s(c + u + v)$. If $(c + v, u)$ has none, then $s(c + v) + s(u)$ is the same. Then both opinions agree. When $(u, v)$ runs through all pairs, so does $(c + u, v)$, and so does $(c + v, u)$. So each of the two conditions fails for a share $\delta$ of the pairs, and at least one fails for a share of at most $2 \delta$.
:::

:::try majority
Now let $\delta < \frac29$. Show that for each place $c$ there is one opinion that more than two thirds of the places have.
+++ A hint
Let $p$ be the share of the most frequent opinion. How large can the chance be that two places agree?
+++ Another hint
First show $p > \frac59$. Then the others have the share $1 - p$, and even if they all agree, two of them meet only with the chance $(1 - p)^2$.
+++ Ours
By the last task two places agree with a chance of more than $1 - \frac49 = \frac59$. Let $p$ be the share of the most frequent opinion. If $u$ has some opinion, then $v$ shares it with a chance of at most $p$. So $p > \frac59$, and this is more than $\frac12$.

Two places agree if both have the most frequent opinion, with the chance $p^2$, or if both have the same other opinion, with a chance of at most $(1 - p)^2$. So $p^2 + (1 - p)^2 > \frac59$. For $p = \frac23$ the left side is $\frac49 + \frac19 = \frac59$, and it grows with $p$ for $p > \frac12$. So $p > \frac23$.
:::

Let $r(c)$ be this opinion, that is, the value that $s(c + u) - s(u)$ has for more than two thirds of the $u$. It stands over $c$. So $r$ is a new choice.

:::try perfect
Show that the choice $r$ has no carry at all.
+++ A hint
You want $r(c) + r(d) = r(c + d)$. Look for *one* place $u$ whose opinions on three things are the right ones.
+++ Another hint
From $u$ one goes to $d + u$, and from there to $c + d + u$.
+++ Ours
Choose $u$ by chance. With a chance of less than $\frac13$ each of the following three fails:

$$\begin{aligned} r(d) &= s(d + u) - s(u) ,\\ r(c) &= s(c + (d + u)) - s(d + u) ,\\ r(c + d) &= s(c + d + u) - s(u) . \end{aligned}$$

In the second line $d + u$ runs through all places when $u$ does. Together the three chances of failing are less than $1$. So there is a $u$ for which all three lines are true. Add the first two: $r(c) + r(d) = s(c + d + u) - s(u) = r(c + d)$.
:::

:::law Two ninths, or none at all
Let there be finitely many places. If some choice has carries in less than $\frac29$ of all pairs, then there is a choice without any carry, and the places find it by voting.
:::

Read it the other way round. *If a perfect choice is impossible, every choice has carries in at least two ninths of the pairs.* The best choice has no carry at all, or carries in at least two ninths of the pairs. On the clock with $100$ hours each choice has at least $23$ carries, for $22$ would be less than $\frac29$ of $100$.

The step of the proof in which three failures of less than a third are added looks wasteful. But the number $\frac29$ cannot be replaced by a larger one, as an example with three places shows.

:::try sharp
Take three places in the whole numbers, with the multiples of $3$ as steps, and choose $-1, 0, 1$. How many of the nine pairs have a carry? What do the places vote?
+++ A hint
Only $1 + 1$ and $(-1) + (-1)$ leave the choice.
+++ Ours
Two of nine pairs have a carry, a share of exactly $\frac29$. A choice without a carry does not exist: the number chosen for place $1$ is not $0$, and with it all its infinitely many positive multiples would have to be among the three chosen numbers. For place $1$ the opinions are $s(1) - s(0) = 1$, $s(-1) - s(1) = -2$, since the place $1 + 1$ is that of $-1$, and $s(0) - s(-1) = 1$. So exactly two thirds are for $1$. For place $-1$ it is the same with $-1$. The vote elects the old choice, and nothing is repaired.

In the piece with $24$ places a perfect choice exists, and still the vote can fail at exactly two ninths. Choose the heights $0, 1, -1$ again and again, eight times. There is a carry exactly if both places leave the remainder $1$ modulo $3$, or both the remainder $2$. These are $2 \cdot 8^2 = 128$ of $576$ pairs, exactly two ninths. If $c$ is a multiple of $3$, all $24$ places vote for the old height $0$. For every other place exactly two thirds vote for the old height. So nothing changes.
:::

This theorem comes from computer science. A program is supposed to calculate a function with $h(x + y) = h(x) + h(y)$, and one wants to find out whether it does so by trying a few pairs. Blum, Luby and Rubinfeld asked this in 1990, and in a paper that appeared in 2008 two of them, with Ben-Or and Coppersmith, proved the theorem for all finite groups, not only abelian ones. That it says something about digits was noticed by Diaconis, Shao and Soundararajan, in the paper that also has the proof with the largest number.

:::answer 2
**What remains when one has chosen as well as one can?** One could think that it is a matter of degree, and that a good choice comes closer and closer to a perfect one. What do you say now?
:::

# Seven ribbons
@ When does nothing remain, although nobody can divide?

Footprints in the sand: left, right, left, right. Let the pattern go on for ever in both directions. It can be moved along by one full pace, from left foot to left foot. And something else brings it to itself: move it by *half* a pace and reflect it in the line along which one walks. If one does this **glide** twice, one has moved by one pace.

$$2g = e$$

This is a column with two places. The places are now "as it was" and "reflected". The rule could also be $2g = 0$. Then there is a pure reflection in the line of the walk, as in the print of somebody who jumps with both feet. Footprints of a walker and of a jumper are the columns $2_1$ and $2_0$.

A **ribbon** is a pattern between two parallel lines, not empty, that a shift along these lines brings to itself, and among the shifts there is a smallest one, $e$. What else can bring a ribbon to itself? Besides the shifts and the reflection in the long line, with or without a shift, there are the reflections in upright lines and the half turns about points of the long line.

:::piece ribbon
:::

At first somebody hops on one foot. *Choose which motions your ribbon shall have.* Only the shape and the place of the prints count, not their colours, the line in the middle or the marks. The others follow. The marks $0$ and $\frac14$ and the names of the motions are measured in the step with which the ribbon begins. If a shift by half of it fits too, the new step is only half as long, and the marks stay where they are. How many kinds of ribbons can you find?

Let the ribbon lie along the $x$-axis and let $e$ be the shift by $1$. Of all heights $y$ that occur in the pattern take the least upper and the greatest lower bound, and lay the axis halfway between them. Then every motion of the ribbon is of the form

$$(x, y) \mapsto (\pm x + p,\ \pm y) .$$

For a motion first undone, then $e$, then the motion again, is a shift that brings the pattern to itself. As the pattern lies between two lines, this shift goes along them. So the motion sends the direction of the ribbon to itself or to its opposite, and the heights to heights in the same or in the reversed order. It keeps the two bounds or exchanges them, and so the line halfway between them stays.

The two signs are the place of the motion. There are at most four places: *nothing*, *long* (the sign of $y$ changes), *upright* (the sign of $x$ changes), and *half turn* (both change). The steps are the shifts by whole numbers. The motions need no longer commute: we shall see that an upright mirror turns the steps round. So we write them one after the other as products, and $e^{-1}$ is the shift back.

:::try long
Let the ribbon have motions over the place "long". Show that by choosing one gets either the pure reflection $y \mapsto -y$ or the glide by $\frac12$, and never both.
+++ A hint
Do the motion twice.
+++ Ours
Let $g$ be $(x, y) \mapsto (x + p, -y)$. Twice this is the shift by $2p$, so $2p$ is a whole number. By shifting back by whole steps we can bring $p$ to $0$ or to $\frac12$. If both occurred, then one after the other they would give the shift by $\frac12$, and $e$ would not be the smallest one.
:::

So over "long" a remainder modulo $2$ remains, as for any column with two places. Now for the upright mirrors. Will something remain there?

:::try upright
Let the ribbon have a motion over the place "upright". What is it if one does it twice? Compare with the last task.
+++ A hint
$(x, y) \mapsto (-x + p, y)$, and once more.
+++ Ours
Twice it is $x \mapsto -(-x + p) + p = x$. So *each* motion over "upright" is undone by itself, whatever has been chosen. It is the reflection in the line $x = \frac p2$. A half turn $(x, y) \mapsto (-x + p, -y)$ is undone by itself too. Its centre is the point $(\frac p2, 0)$.
:::

One can see the reason without calculating. Let $h$ be a motion over "upright" and $h^2$ the step that comes out. A step $e^n$ is turned round by an upright mirror: doing $h$, then $e^n$, then $h$ backwards gives $e^{-n}$. But $h^2$ commutes with $h$. So the step $h^2$ is equal to its own reverse, and among the shifts only the one by $0$ is. *If the steps are like the whole numbers, a motion turns them round, and twice this motion is a step, then it is the step $0$.* For the screws a turn leaves the steps as they are. This is why there something can remain.

:::read R:dev.grp.sections.cocycle.square-roots | What does a section fail by?
There a table is written down for places that may turn the steps round.
:::

Is everything fine as soon as *some* places turn the steps round? Let all four places occur, and over "long" a glide by $\frac12$.

:::try both
Choose an upright mirror $h$ and a half turn $k$ of this ribbon. Each of them is undone by itself. Show that nevertheless one cannot choose one motion over each place so that the four chosen ones are closed under doing one after the other.
+++ A hint
What does one get if one does $h$ and then $k$?
+++ Ours
The mirror changes the sign of $x$, and the half turn changes both signs. So one after the other they change only the sign of $y$, and the place is "long". This is a glide by $\frac12$ plus a whole number. Twice a glide is a shift by an odd number of steps and not nothing. If the four chosen motions were closed, the chosen one over "long", done twice, would be chosen too. It lies over "nothing", so it would be a shift $e^n$ with $n$ odd. With it $e^{2n}, e^{3n}$ and so on would be chosen, and these are more than four.
:::

So the remainder over "long" stays, although two of the four places turn the steps round. One place alone does not tell what remains for all together.

:::try seven
Show that there are exactly seven kinds of ribbons, if one counts by their motions and does not mind where on the line the pattern begins and how long a step is.
+++ A hint
Which sets of places can occur? If two of the three places besides "nothing" occur, so does the last.
+++ Another hint
If there is an upright mirror, lay the origin in it.
+++ Ours
The places that occur are closed under doing one after the other. So the possible sets are: only *nothing*; *nothing* with one of the three others; or all four.

*Only nothing:* the motions are the steps. One kind.

*With long:* one can choose the pure reflection or the glide by $\frac12$. All other motions follow by steps. Two kinds.

*With upright:* choose the origin on a mirror. Then all motions are the $x \mapsto \pm x + n$ with whole numbers $n$. One kind.

*With the half turn:* choose the origin at the centre of one. One kind.

*All four:* choose the origin on an upright mirror. Over "long" there is the pure reflection or the glide by $\frac12$. The half turns follow, as upright mirror and long motion one after the other. Two kinds.

Together $1 + 2 + 1 + 1 + 2 = 7$. They are really different: they differ in the set of places, or in whether there is a pure reflection in the long line. And all seven occur: put a mark without any symmetry on the paper, and with it all its images under the motions of the list. If the mark is small enough and lies neither on a mirror nor on the centre of a half turn, no images overlap and no further motion fits.
:::

:::law Seven ribbons
Up to the place of the origin and the length of the step there are seven kinds of ribbons. The only thing that a choice cannot remove is whether twice a motion over "long" is an even or an odd number of steps.
:::

In the plane one has two steps that are independent. Two such patterns count as the same kind if an affine change of coordinates carries the group of motions of the one to that of the other. For the lengths of the two steps and the angle between them are not to matter. Then there are $17$ kinds. In space the crystallographers Fedorov and Schoenflies found $230$ kinds [at the beginning of the 1890s](https://en.wikipedia.org/wiki/Space_group), if one counts in the same way, but keeps mirror images apart. In both cases one first asks which places there are and how they turn the steps, and then what remains when one has chosen.

# Halving for ever
@ If one can choose well as far as one likes, can one choose well for ever?

A game. Think of a whole number. Every day you get either $1$ coin or none, and then half of what you have is taken away. If your number is odd at this moment, it cannot be halved, and you have lost. The gifts are known beforehand. *Which number do you begin with?* You may also begin with debts.

:::piece halving
:::

*Choose a list of gifts and a first number. How many days do you last?* Try to last for eight days with each list.

Let $d_1, d_2, d_3, \dots$ be the gifts, each $0$ or $1$, and $b_0$ the first number. Then on day $k$

$$2 b_k = b_{k - 1} + d_k .$$

:::try days
Show that for each number $n$ of days there are first numbers with which one lasts for $n$ days, and find all of them.
+++ A hint
Begin on the last day.
+++ Another hint
Express $b_0$ by $b_1$, then $b_1$ by $b_2$.
+++ Ours
From the rule $b_{k - 1} = 2 b_k - d_k$. So one can choose $b_n$ freely and calculate back. This gives

$$b_0 = 2^n b_n - (d_1 + 2 d_2 + 4 d_3 + \dots + 2^{n - 1} d_n) .$$

So the good first numbers are those that have the same remainder modulo $2^n$ as $-(d_1 + 2 d_2 + \dots + 2^{n - 1} d_n)$. With every other number one fails on one of the $n$ days, because each step of the calculation is forced.
:::

With each day every second good number is lost. But infinitely many always remain. Is there one that is good for all days?

:::try ever
Show: there is a first number with which one lasts for ever exactly if the gifts are, from some day on, always $0$ or always $1$.
+++ A hint
Put $N = -b_0$. What do $d_1, d_2, \dots, d_n$ say about $N$?
+++ Another hint
First let $N \ge 0$ and let $2^n$ be larger than $N$. Then let $N < 0$. For $N = -1$ the number $2^n - 1$ has the same remainder, and it is $1 + 2 + 4 + \dots + 2^{n - 1}$. All gifts are $1$.
+++ Ours
Let $b_0$ be good for ever, and $N = -b_0$. Put $D_n = d_1 + 2 d_2 + \dots + 2^{n - 1} d_n$. This is a number from $0$ to $2^n - 1$, and by the last task $D_n$ and $N$ have the same remainder modulo $2^n$.

If $N \ge 0$, then for all $n$ with $2^n > N$ we get $D_n = N$. So $D_n$ does not change any more, and from there on all gifts are $0$.

If $N < 0$, then for all $n$ with $2^n \ge -N$ we get $D_n = 2^n + N$. So $D_{n + 1} - D_n = 2^{n + 1} - 2^n = 2^n$, and this says $d_{n + 1} = 1$. From there on all gifts are $1$.

Conversely, if from day $n + 1$ on all gifts are $0$, choose $b_n = 0$. It remains $0$ for ever. If they are all $1$, choose $b_n = 1$, for $\frac{1 + 1}2 = 1$. In both cases calculate back to $b_0$.
:::

So with the gifts $1, 0, 1, 0, 1, 0, \dots$ one can last as long as one likes, and not for ever. For any number of days there is a good beginning. Every single day has a good answer, any thousand days have a common one, and all days together have none.

:::try third
Let the gifts be $1, 0, 1, 0, \dots$ and allow fractions. With which first number does one have the same again after two days?
+++ A hint
After two days $b_0$ has become $\frac{b_0 + 1}4$.
+++ Ours
From $4 b_0 = b_0 + 1$ one gets $b_0 = \frac13$. Then $b_1 = \frac23$ and $b_2 = \frac13$ again. If one may divide, one can choose well for ever. But $\frac13$ is not a whole number.
:::

The same game is hidden in a group. Its places do not lie on a ring but on a line: they are all fractions $\frac n{2^k}$ with whole numbers $n$ and $k \ge 0$. Over $\frac1{2^k}$ we put an element $x_k$ with a height that the gifts decide. Take pairs of a place and a height, and let

$$e = (0, 1) , \qquad x_k = \left( \frac1{2^k},\ \frac{D_k}{2^k} \right) , \qquad D_k = d_1 + 2 d_2 + \dots + 2^{k - 1} d_k .$$

Let $E$ consist of all $n x_k + l e$ with whole numbers $n$ and $l$. The steps are the multiples of $e$.

:::try places
Show that $2 x_k = x_{k - 1} + d_k e$ for $k \ge 1$, where $x_0 = (1, 0)$. Conclude that $E$ is a group, and that two elements over the same place differ by a step.
+++ A hint
$D_k = D_{k - 1} + 2^{k - 1} d_k$.
+++ Another hint
Two elements $n x_j + l e$ and $n' x_k + l' e$ with $j \le k$ can both be written with $x_k$.
+++ Ours
$2 x_k = \left( \frac1{2^{k - 1}}, \frac{D_{k - 1} + 2^{k - 1} d_k}{2^{k - 1}} \right)$, and this is $x_{k - 1} + d_k e$. So $x_{k - 1}$ is $2 x_k$ minus a step, and in the same way each $x_j$ with $j \le k$ is a multiple of $x_k$ plus a step. Two elements of $E$ can therefore be written as $n x_k + l e$ and $n' x_k + l' e$ with the same $k$. Their sum and their difference are in $E$. If they stand over the same place, then $\frac n{2^k} = \frac{n'}{2^k}$, so $n = n'$, and they differ by $(l - l')\, e$.
:::

:::try hidden
Show that in $E$ there is a choice without any carry exactly if one can last for ever in the game with these gifts.
+++ A hint
Over $\frac1{2^k}$ one can only choose $y_k = x_k - b_k e$ with a whole number $b_k$. What must hold for $y_k$ and $y_{k - 1}$?
+++ Ours
Let a choice without a carry be given, and let $y_k = x_k - b_k e$ be the chosen element over $\frac1{2^k}$. As $\frac1{2^k} + \frac1{2^k} = \frac1{2^{k - 1}}$, we have $2 y_k = y_{k - 1}$. Put in, this is $x_{k - 1} + d_k e - 2 b_k e = x_{k - 1} - b_{k - 1} e$, and that says $2 b_k = b_{k - 1} + d_k$. So $b_0$ is a first number with which one lasts for ever.

Conversely let the $b_k$ be given. Then $2 y_k = y_{k - 1}$ for all $k$. Choose $n y_k$ over $\frac n{2^k}$. This does not depend on how the fraction is written, because $2 n y_k = n y_{k - 1}$. And the sum of two chosen elements is chosen: write both with the same $k$.
:::

So for the gifts $1, 0, 1, 0, \dots$ there is no choice without a carry. If one looks only at the multiples of one place $\frac1{2^k}$, there always is one: choose any element over $\frac1{2^k}$ and take its multiples. Nothing remains over the multiples of any single place, and yet something remains over all places together.

:::law As far as you like, and not for ever
There is an abelian group with the whole numbers as steps in which a choice without any carry exists over the multiples of each single place, but not over all places.
:::

And this shows how special the theorem with the two ninths is. It needs a vote, and for a vote one must be able to count the places. Of infinitely many pairs we have not even said what a share should be.

# What stays
@ Where does one meet a remainder of all choices?

You have three tools now. *Go once round, and look where you arrive.* *Let everybody add up their row.* *Let the places vote.* In the following problems nobody says which one is needed.

:::try helix
The most common coil in proteins, the [alpha helix](https://en.wikipedia.org/wiki/Alpha_helix), has $3.6$ building blocks for each turn. From one block to the next one turns by $100$ degrees and climbs by always the same amount. Let us take these numbers as exact. After how many blocks does one stand exactly above the first one? Describe the coil as a column: how many places does it have, and which number $a$?
+++ A hint
$100$ degrees are $\frac5{18}$ of a turn.
+++ Another hint
The number $a$ belongs to the screw that leads *one* place on. This is not the way to the next block. How often must one go to the next block to be one place further?
+++ Ours
After $k$ blocks one has turned by $\frac{5k}{18}$. This is a whole number for the first time at $k = 18$, after $5$ turns. So there are $18$ places, and a step is as high as $18$ blocks. On each step there is one block over each place, because $5$ and $18$ are coprime.

To the next block one goes $5$ places on and climbs $\frac1{18}$ of a step. We look for $k$ such that $5k$ has the remainder $1$ modulo $18$. This is $k = 11$, for $55 = 3 \cdot 18 + 1$. So the screw to the next place climbs $\frac{11}{18}$, and $a = 11$. We have gone once round and looked where we arrive. The numbers $a = 11$ and $a = 1$ have the same group, and $v = 5$ or $v = 11$ leads from one to the other: $5 \cdot 11$ has the remainder $1$.
:::

:::try fifths
Think of a piano whose keyboard goes on for ever in both directions, and let each key be higher than the one before by the same amount. An octave has $12$ keys, and each of these has its own name. The names repeat from octave to octave. A fifth goes $7$ keys up. Arrange the twelve names on a ring once as neighbours on the keyboard, going up, and once so that a fifth leads from each to the next. Over each name the keys stand one octave above the other, and an octave is one step. Which columns are these? Are they mirror images?
+++ A hint
How many octaves does one climb if one goes once round?
+++ Ours
On the first ring one key further is one place on, and it climbs $\frac1{12}$ of an octave. Twelve keys are one octave, so $a = 1$.

On the second ring a fifth is one place on and climbs $\frac7{12}$. Twelve fifths are $84$ keys, and these are seven octaves. So $a = 7$.

They are not mirror images, since $-1$ has the remainder $11$. But $7 = 7 \cdot 1$, and $7$ and $12$ are coprime. So the groups can be matched, and this must be so, for it is both times the group of all intervals. Only the names stand in another order.
:::

:::try liar
Someone answers questions about a linear rule: for each of the $1024$ lists $x$ of ten zeros and ones they say a value $h(x)$, which is $0$ or $1$. If all is well, $h(x + y) = h(x) + h(y)$, where one calculates modulo $2$ everywhere. You find that this is false for at most a tenth of all pairs $(x, y)$. Show that there is exactly one linear rule that agrees with $h$ in more than two thirds of all lists, and say how one finds its value at a list $x$ from questions chosen by chance, with an error as unlikely as one likes, although $h(x)$ itself may be false.
+++ A hint
Regard the list as a place and $0$ and $1$ as steps. Then $(h(x), x)$ is a choice.
+++ Another hint
Ask for $h(x + u)$ and $h(u)$ for some $u$ taken by chance. To compare the rule with $h$, count the pairs $(x, u)$.
+++ Ours
Take the pairs of a value and a list as the group, with the values as steps. The choice $s(x) = (h(x), x)$ has a carry exactly for the pairs where the law is false. This is a share of at most $\frac1{10}$, and that is less than $\frac29$. So the vote gives a choice $r(x) = (\ell(x), x)$ without a carry, and $\ell$ is linear. For each $x$ the value $\ell(x)$ is what more than two thirds of all $u$ give as $h(x + u) - h(u)$. So take some $u$ by chance and ask for $h(x + u)$ and $h(u)$. One such pair of questions misleads with a chance of less than $\frac13$. Repeat this an odd number $N$ of times, each time with a new $u$ independent of the others, and take the more frequent answer. Let $q < \frac13$ be the chance that one pair misleads, and let $S$ be the number of the misleading ones. Its mean is $Nq$. What is the mean of $(S - Nq)^2$? Write $S - Nq$ as a sum of $N$ parts, one for each pair: $1 - q$ if it misleads and $-q$ if not. Each part has the mean $0$. As the pairs are independent, the product of two different parts has the mean $0$ too. So only the $N$ squares remain, and each has the mean $q(1-q)^2 + (1-q)q^2 = q(1-q) \le \frac14$. Together this is at most $\frac N4$. The answer is false only if $S$ is above $\frac N2$. Then $(S - Nq)^2$ is above $\frac{N^2}{36}$. So the chance of this is at most $\frac N4 : \frac{N^2}{36} = \frac9N$. It becomes as small as one likes, but this argument never makes it $0$.

Now to the number of lists in which $h$ and $\ell$ differ. If $h(x) \ne \ell(x)$, then for more than two thirds of the $u$ we have $h(x) \ne h(x + u) - h(u)$, so the pair $(x, u)$ is false. If the share of such $x$ is $q$, then $\frac23 q$ is at most $\frac1{10}$. So $q$ is at most $\frac3{20}$, and $\ell$ agrees with $h$ in at least $85$ of $100$ lists.

Two different linear rules differ in exactly half of all lists, since their difference is a linear rule that is not always $0$. Say it is $1$ at the list $v$. Then it has different values at $x$ and at $x + v$ for every $x$. So the lists fall into pairs, and it is $0$ for one of each pair and $1$ for the other. So another rule than $\ell$ agrees with $h$ in at most $\frac12 + \frac3{20} = \frac{13}{20}$ of the lists, and this is less than two thirds.
:::

:::try gear
The places are the remainders modulo $m$, and the steps are the remainders modulo $n$. A table gives a step $f(c, d)$ for each pair $(c, d)$ of places and obeys the two rules. Show: if $m$ and $n$ are coprime, then every such table is free. And if they have a common divisor greater than $1$, there is a table that is not free.
+++ A hint
For the first half: everybody adds up their row.
+++ Another hint
For the second half take a column with $m$ places whose steps are counted only modulo $n$.
+++ Ours
There are $m$ places. By the law about the copies $m f$ is free. If $m$ and $n$ are coprime, then each number modulo $n$ is $m$ times exactly one number, and so $f$ itself is free.

Let $g > 1$ divide both. Take the column with the rule $m x = e$ and let $n e$ count as $0$. Its places are the $m$ remainders, its steps the numbers modulo $n$. If there were a choice without a carry, the element over place $1$ would be $x + k e$, and $m$ times it would be $0$. But $m (x + k e) = (1 + m k)\,e$. For this to be $0$, $n$ would have to divide $1 + m k$. Then $g$ would divide $1 + mk$ and $mk$, and so $1$.
:::

## Still open

We know exactly how few carries are possible for one digit in the whole numbers: $\left\lfloor \frac{b^2}4 \right\rfloor$ for the base $b$, with the same proof as for ten. What about *pairs* of digits, that is, about adding points of the plane, if one chooses one point for each of the $b^2$ pairs of remainders? If one takes the best digits in both coordinates, then for large $b$ about $\frac9{16}$ of all pairs have no carry. Diaconis, Shao and Soundararajan conjectured [in 2013](https://arxiv.org/abs/1309.0434) that for large $b$ one cannot do better.

But one can. Begin with $b = 4$ and the $16$ points with coordinates from $-1$ to $2$. Of the $256$ pairs $144$ have no carry. Now replace the point $(2, -1)$ by $(-2, -1)$ and the point $(-1, 2)$ by $(-1, -2)$. The remainders are the same, and now $150$ pairs have no carry. For one digit in base four the best share is $\frac34$, so with the best digits in both coordinates one does not get beyond $144$. For large $b$ choose from each class of remainders a point for which $x^2 + xy + y^2$ is smallest. Divided by $b$, these points fill a hexagon instead of a square, the one where $2x + y$, $x + 2y$ and $x - y$ lie between $-1$ and $1$. With $u = 2x + y$ and $v = x + 2y$ the share of the pairs without a carry comes as close as one likes to

$$\frac69 \int_0^1 \!\! \int_0^u \bigl( (2 - u)(2 - v) - (1 - v)^2 \bigr)\, dv\, du = \frac7{12} ,$$

and this is more than $\frac9{16}$. The integral adds up how much the hexagon and its shifted copy have in common, for a sixth of all shifts.

Why is this so? Compare a point where $x^2 + xy + y^2$ is smallest with its neighbours, shifted by $\pm(1, 0)$, $\pm(0, 1)$ and $\pm(1, -1)$, after division by $b$. This gives $|2x + y| \le 1$, $|x + 2y| \le 1$ and $|x - y| \le 1$, and that is the hexagon. The map to $(u, v)$ has the determinant $3$, and the image $H$ of the hexagon is given by $|u|, |v|, |u - v| \le 1$. This is a square of area $4$ without two triangles of area $\frac12$, so its area is $3$, and the hexagon has the area $1$. Every point of the plane has a shifted copy, by whole numbers, for which $x^2 + xy + y^2$ is smallest. So the shifted hexagons cover the plane, and as their area is $1$, they overlap only at their edges. So only for points on the edge there is something to choose, and for large $b$ their share goes to $0$. The points chosen are a finer and finer grid in the hexagon. So the share of the pairs whose sum is chosen too tends to the share of all pairs of points of $H$ whose sum lies in $H$.

As $H$ is symmetric about $0$, this is the area of the common part of $H$ and $H$ shifted by $(u, v)$, added up over all $(u, v)$ in $H$ and divided by $3 \cdot 3 = 9$. The map $(u, v) \mapsto (u - v, u)$ sends $H$ to itself. If one applies it again and again, it leads through six equal parts of $H$, and one of them is $0 \le v \le u \le 1$. There the two squares have a rectangle with the sides $2 - u$ and $2 - v$ in common, and two triangles with legs $1 - v$ are cut off from it. This gives the integral. The inner one is $3u - 2u^2 + \frac{u^3}6$, the outer one $\frac78$, and $\frac69 \cdot \frac78 = \frac7{12}$.

Because this contradicts a conjecture in print, we had a computer check a proof of the share $\frac7{12}$ step by step, with the definitions of that paper. It differs from the proof here in two places: how one sees which points are chosen, and the order of integration. In December 2026 we found no earlier example of this kind.

Is there something better than the hexagon? There is not much room: as the same paper reports, Shao has shown that for large $b$ the share cannot be larger than about $0.59$, and $\frac7{12}$ is about $0.583$.

One can ask the same for every abelian group $E$ with steps $A$, if there are finitely many places: which share of carries is the least, over all choices? In the whole numbers it is $\frac14$ for the multiples of $2$ and $\frac29$ for the multiples of $3$. So it is not enough to know the group. One must also know what a step is.

:::answer 3
**What remains when one has chosen as well as one can?** Write your last answer. Try to say in it what is counted, what may be changed, and what it means that nothing remains.
:::

:::ours
What remains is a class: a table of carries, where two tables count as the same if one gets from one to the other by choosing. No single carry must remain. To make the carry of $c$ and $d$ vanish, choose $0$ over place $0$ if one of the two is place $0$. Otherwise $c + d$ is a third place, different from both, and one chooses $s(c) + s(d)$ over it, even if it is place $0$. What stays is what the whole table says.

For $m$ places on a ring it is the step $mx$, up to $m$ times a step, where $x$ is any motion to place $1$. If the steps are like the whole numbers, this is one remainder modulo $m$. One finds it by going round once and looking where one arrives. It can be $a = 1$ and $a = 5$ for the same group, as with a screw and its mirror image. Such remainders can be added, and as many copies as there are places always give $0$. If one can divide each step by the number of places in exactly one way, nothing remains. Over an upright mirror of a ribbon nothing remains either, because it turns the steps round.

For finitely many places it is not a matter of degree. Either a perfect choice exists, or every choice has carries in at least two ninths of the pairs. For infinitely many places we have not said what a share should be. There something else can happen: in the game of halving there is a perfect choice for the multiples of each single place, so for any finite number of places together, and none for all.

And the carry that one learns at school is not a weakness of our digits. Ten ones are one ten, and this one ten is what remains.
:::
