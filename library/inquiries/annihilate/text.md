title: Nothing new
question: Which polynomial equations does an operator satisfy?
design: annihilate
needs: matrices and their products, bases and dimension, determinant, polynomials and division with remainder, permutations and their signs, derivatives, complete metric spaces
colour: #6d2e0c
form: chapters

# The knight on the keys
@ Must there be a rule?

A knight stands on the keys of a telephone.
$$\begin{array}{|c|c|c|}\hline 1 & 2 & 3\\ \hline 4 & 5 & 6\\ \hline 7 & 8 & 9\\ \hline & 0 & \\ \hline\end{array}$$
It moves as in chess: two keys in one direction and one to the side. It types the number on which it starts, and then each number on which it lands. From $1$ it can go to $6$ or to $8$, so it can type $167$, but not $123$.

:::piece keypad
:::

*Type a number with the knight.* The list below the keys says how many numbers with one digit, with two digits and so on it can type. *What comes after $1256$?*

:::try nextknight
How does one get the next number in the list without writing down all the numbers that the knight can type?
+++ A hint
Count separately for each key: how many numbers of the given length begin there?
+++ Ours
Write on each key how many numbers of length $m$ begin there. For $m = 1$ there is a $1$ on every key. A number of length $m + 1$ that begins on a key $k$ goes on with a number of length $m$ from a key that one can reach from $k$. So the new number on $k$ is the sum of the old numbers on the keys that can be reached from $k$. Ten small additions give the next step. After $1256$ comes $2848$.
:::

This is a calculation with ten numbers. But if one looks at the list alone, there seems to be a shorter way:
$$10,\; 20,\; 46,\; 104,\; 240,\; 544,\; 1256,\; 2848,\; \dots$$

:::try shortway
From the second number on, each number of this list can be calculated from the number two places before it and the number four places before it, always in the same way. Find out how.
+++ A hint
Look for two numbers $c$ and $d$ with $544 = 104c + 20d$ and $1256 = 240c + 46d$.
+++ Ours
From the two equations one gets $c = 6$ and $d = -4$. Indeed $6 \cdot 104 - 4 \cdot 20 = 544$, $6 \cdot 240 - 4 \cdot 46 = 1256$ and $6 \cdot 544 - 4 \cdot 104 = 2848$.

The first number does not fit, since $6 \cdot 46 - 4 \cdot 10 = 236$ and not $240$. The key $5$ is to blame. From it the knight cannot move, so that it contributes to numbers with one digit and never again. With $9$ in the place of $10$ the rule holds from the beginning.
:::

*Why* does it work? So far it is only an observation on eight numbers.

:::try whyknight
Prove the rule $a_{m} = 6a_{m-2} - 4a_{m-4}$ for all $m \ge 6$. Use that many keys play the same part.
+++ A hint
The keys $1, 3, 7, 9$ always carry the same number, and so do $2, 8$, and so do $4, 6$. So four numbers are enough.
+++ Ours
Leave out the key $5$, which does not count from $m = 2$ on. Let $x$ stand on the corners $1, 3, 7, 9$, let $y$ stand on $2, 8$, let $z$ stand on $4, 6$, and $w$ on $0$. One step makes of them
$$x' = y + z, \qquad y' = 2x, \qquad z' = 2x + w, \qquad w' = 2z .$$
After two steps
$$x'' = y' + z' = 4x + w, \qquad w'' = 2z' = 4x + 2w .$$
So $x$ and $w$ go on by themselves if one takes two steps at a time. Then $x'''' = 4x'' + w'' = 4x'' + 4x + 2w$. Here one can replace $w$ by $x'' - 4x$, and gets $x'''' = 6x'' - 4x$. In the same way $w'''' = 4x'' + 2w'' = 16x + 4w + 2w'' = 6w'' - 4w$, because $16x = 4w'' - 8w$. Now $y$ and $z$ are $2x$ and $2x + w$ from the step before, so for them the same rule holds from the second step on. Written out, it also holds on the first: with $x = y = z = w = 1$ the numbers on the key $2$ are $1, 2, 4, 10, 20$, and those on the key $4$ are $1, 3, 6, 16, 32$, and $6 \cdot 4 - 4 = 20$ and $6 \cdot 6 - 4 = 32$. The sum over all nine keys obeys the rule as well.
:::

That was a stroke of luck: the keys are so symmetric that ten numbers shrink to four. Now take away the luck. Let any arrows be drawn between ten keys, without any order, and count the walks. Is there still a rule?

Yes. The reason is so simple that one almost misses it. The ten numbers on the keys are *one* vector $v$ in a space of dimension $10$. A step is a linear map $T$, which makes the vector $Tv$, then $T^2v$, and so on. Whatever $T$ does, it stays in this space.

:::try eleven
Let $T$ be any linear map of a space of dimension $n$ to itself, and $v$ any vector in it. Show that for some $k \le n$ there are numbers $c_1, \dots, c_k$ with
$$T^{m+k}v = c_1T^{m+k-1}v + \dots + c_kT^mv \qquad \text{for all } m \ge 0 .$$
+++ A hint
How many vectors are there in the list $v, Tv, T^2v, \dots, T^nv$?
+++ Ours
The list $v, Tv, \dots, T^nv$ has $n + 1$ vectors, so it is linearly dependent. Then one of them is a combination of those before it: go through the list until this happens for the first time. (If already $v = 0$, there is nothing to calculate. All vectors are $0$, and any numbers will do.) So for some $k$ with $1 \le k \le n$
$$T^kv = c_1T^{k-1}v + \dots + c_kv .$$
Apply $T^m$ on both sides. This is allowed because $T^m$ is linear, and it is the claim.
:::

So the numbers on ten keys must obey a rule of length at most $10$, from one key as well as in the sum. After ten steps nothing new comes. *Every* walk on *every* net of ten places, every population with ten ages, every calculation that takes the same linear step with ten numbers again and again lives by a rule of this kind.

A linear map from a space to itself is called an *operator*. One can add operators, multiply them by numbers, and apply one after the other. So an operator can be put into a polynomial: for $f = t^2 - 5t + 6$ one takes $f(T) = T^2 - 5T + 6$, where $6$ stands for the map that multiplies all vectors by $6$. The rule above says $f(T)v = 0$ for the polynomial $f = t^k - c_1t^{k-1} - \dots - c_k$.

:::try alltogether
In this rule the numbers $c_i$ may depend on $v$. Show that there is also one polynomial $f \ne 0$ with $f(T)v = 0$ for all vectors $v$ of the space together. Which degree is certainly enough?
+++ A hint
The operators themselves can be added and scaled. Which dimension does this space have?
+++ Another hint
Or: what do the rules for the vectors of a basis have to do with the rule you want?
+++ Ours
In a basis an operator is a table with $n^2$ numbers. So the operators form a space of dimension $n^2$, and the $n^2 + 1$ operators $1, T, T^2, \dots, T^{n^2}$ are dependent. That gives a polynomial of degree at most $n^2$.

Another way: each vector $e_i$ of a basis has a polynomial $f_i \ne 0$ with $f_i(T)e_i = 0$. The product $f$ of these $n$ polynomials makes all $e_i$ zero, because polynomials in the same operator can be applied in any order. So $f(T) = 0$. Again one gets a degree of at most $n \cdot n$.
:::

Both ways lead to $n^2$, and for ten keys that is $100$. A single vector needs only $10$. Is $100$ the truth, or have we been careless?

:::answer 0
A first answer, however rough. **Which polynomial equations does an operator satisfy?**
:::

:::found
- Numbers that a linear step on $n$ places makes again and again obey a rule of length at most $n$
- An operator can be put into a polynomial
- In finite dimension every operator makes some polynomial zero
:::

# Listening
@ How long must one listen to know everything?

Behind a wall stands a machine. Every second it gives a sign, $0$ or $1$. We know nothing about it except that it works with a rule. We calculate modulo $2$, so $1 + 1 = 0$, and each sign is a sum of certain earlier ones: say, the one three seconds ago plus the one a second ago.

:::piece listen
:::

*Press the boxes to change what has been heard.* The piece looks for the shortest rule that explains the eight signs. *Can you find eight signs that no rule shorter than eight explains?*

:::try longest
Which list of eight signs needs a rule of length eight? What do you expect from eight signs thrown with a coin?
+++ Ours
Seven times $0$, and then $1$. A rule of length $7$ would calculate the eighth sign as a sum of some of the first seven, and that is $0$. The same is true for shorter rules. If one throws a coin, the shortest rule usually has a length of about four, half of what was heard. That is no discovery about the coin. A rule of length four has four numbers that one can choose and four signs to begin with, so there is enough freedom to explain nearly anything.
:::

So a rule means something only if it is much shorter than what it explains. To say this exactly one has to know all the rules that a list obeys.

Let $a = (a_0, a_1, a_2, \dots)$ be a list of numbers from some field. Let $S$ move the list by one place: $Sa = (a_1, a_2, a_3, \dots)$. This is an operator on the space of all lists. Then a rule
$$a_{m+k} = c_1a_{m+k-1} + \dots + c_ka_m \quad \text{for all } m \ge 0$$
is nothing but $f(S)a = 0$, with $f = t^k - c_1t^{k-1} - \dots - c_k$. We call $f$ a *rule* of $a$, and $k$ its *length*. The highest coefficient of $f$ is $1$. The list $0, 0, 0, \dots$ also has the rule $f = 1$ of length $0$.

:::law The shortest rule knows the others
If a list has a rule, let $f$ be one of the shortest length. Then the rules of the list are exactly the multiples $gf$, where $g$ is a polynomial with the highest coefficient $1$. In particular there is only one shortest rule.
:::

:::try divide
Prove this.
+++ A hint
Divide another rule $h$ by $f$ with remainder.
+++ Ours
If $f(S)a = 0$, then also $g(S)f(S)a = 0$, so multiples are rules. Conversely let $h$ be a rule. Division gives $h = gf + r$, where $r$ is $0$ or has a smaller degree than $f$. Put $S$ in and apply it to $a$: from $h(S)a = 0$ and $f(S)a = 0$ comes $r(S)a = 0$. If $r$ were not $0$, one could divide it by its highest coefficient, and it would be a shorter rule than $f$. So $r = 0$.
:::

The same proof holds for one operator and one vector, and for all vectors together. The shortest polynomial with $f(T) = 0$ is called [the *minimal polynomial*](A:lin.annihilate.equation) of $T$.

:::try sixandfour
A list repeats every $6$ seconds, and it also repeats every $4$ seconds. Show by dividing that it repeats every $2$ seconds. And a list of real numbers that obeys Fibonacci's rule $a_{m+2} = a_{m+1} + a_m$ and is periodic, what does it look like?
+++ A hint
The rules are $t^6 - 1$ and $t^4 - 1$. Both are multiples of the shortest one.
+++ Another hint
For the second list: what are the roots of $t^2 - t - 1$? Can such a number be a root of $t^p - 1$?
+++ Ours
The shortest rule divides $t^6 - 1$ and $t^4 - 1$. So it also divides
$$(t^6 - 1) - t^2(t^4 - 1) = t^2 - 1 .$$
Hence $t^2 - 1$ is a rule, and the list repeats every $2$ seconds.

For the second list let $f$ be the shortest rule. It divides $t^2 - t - 1$ and $t^p - 1$ for some $p \ge 1$. If $f$ is not constant, it has a root, and this is a real number, because $t^2 - t - 1$ has the real roots $\frac{1 \pm \sqrt5}2$. But their absolute values are about $1.618$ and $0.618$, and a root of $t^p - 1$ has the absolute value $1$. So $f = 1$, and the list is $0, 0, 0, \dots$
:::

Now to the question of how long one must listen. We do not know the rule, but suppose that we know a bound for its length.

:::law Twice as long as the rule
Two lists of numbers from a field each have a rule of length at most $n$, perhaps different rules. If their first $2n$ numbers agree, then the lists are equal.
:::

:::try twice
Prove it, and show that $2n - 1$ numbers are not enough for any $n \ge 1$.
+++ A hint
Let $f$ be a rule of $a$, and $g$ a rule of $b$. Which rule does $a - b$ have?
+++ Another hint
For the second part begin both lists with $0, \dots, 0, 1, 0, \dots, 0$.
+++ Ours
We have $f(S)g(S)a = g(S)f(S)a = 0$ and $f(S)g(S)b = 0$. So the difference $a - b$ has the rule $fg$, whose length is at most $2n$. The first $2n$ numbers of $a - b$ are $0$. Then the rule makes all others $0$ as well.

For the second part let the first $2n - 1$ numbers of both lists be $n - 1$ zeros, then $1$, then $n - 1$ zeros. The first list goes on with zeros only. Its rule is $a_{m+n} = 0$. The second repeats every $n$ places, and its rule is $b_{m+n} = b_m$. Its next number is $1$.
:::

So whoever hears $2n$ signs knows everything that will ever come, if the rule is not longer than $n$. One has to look only for the shortest rule that fits. If its length is at most $n$, it is the right one.

## Twenty boxes

One can build a device from twenty boxes, each with a $0$ or a $1$. In each step it adds the signs in two of the boxes modulo $2$, moves all of them by one box, gives out the one that falls out at the end, and puts the sum in at the beginning. With the rule
$$a_{m+20} = a_{m+3} + a_m$$
and any beginning except twenty zeros, it takes $1048575$ steps until the device is back where it began. That is $2^{20} - 1$, so all possible fillings of the boxes occur, except zeros only. The list looks as if a coin had been thrown a million times.

:::try secret
Somebody adds this list, sign by sign and modulo $2$, to a secret message, and sends the sum. The receiver has the same device, and adds the same list again. A spy knows that the message begins with a greeting, and so knows its first forty signs. What does the spy know?
+++ Ours
All. The message plus the sent signs is the list of the device. So the spy knows forty signs of the list, and by the law, with $n = 20$, there is only one list with a rule of length at most $20$ that begins with them. To find it one has to solve twenty equations for the twenty unknown numbers $c_1, \dots, c_{20}$, or to do it more cleverly.
:::

The more clever way is what the piece above does. It takes one sign after the other and repairs the rule each time it predicts wrongly. Elwyn Berlekamp found it for codes that correct errors, and [James Massey](https://en.wikipedia.org/wiki/Berlekamp%E2%80%93Massey_algorithm) saw in 1969 that it finds the shortest device of boxes. Good devices for secret messages therefore do not send out a list with a short rule. A million signs that look like chance can be one short sentence, said slowly.

## Solving equations by listening

What does one get if one knows the rule of an operator? For example the solution of equations. Let $T$ be an operator that can be inverted, on a space of dimension $n$, and let $b$ be a vector. We want $x$ with $Tx = b$.

:::try solve
Suppose one has found numbers with $c_0b + c_1Tb + \dots + c_kT^kb = 0$ and $c_0 \ne 0$. Write down $x$. And why can one always have $c_0 \ne 0$?
+++ Ours
Bring $b$ to one side and take $T$ out:
$$b = T\Bigl(-\frac{1}{c_0}\bigl(c_1b + c_2Tb + \dots + c_kT^{k-1}b\bigr)\Bigr) .$$
The bracket is $x$. If $c_0 = 0$, then $T(c_1b + \dots + c_kT^{k-1}b) = 0$, and since $T$ can be inverted, the bracket is $0$. So one has a shorter relation. Go on until the first number is not $0$. This happens at the latest when only one number is left, because the numbers are not all $0$, provided that $b \neq 0$. For $b = 0$ take $x = 0$.
:::

This looks more laborious than the usual way. But think of an equation with a million unknowns, in which each line contains only ten of them. The table has $10^{12}$ places, almost all of them with zeros. If one adds lines to one another, as one learns it at school, the zeros soon disappear, and no memory is large enough. But to calculate $Tb$ from $b$ takes only ten million multiplications. So one calculates $b, Tb, T^2b, \dots$ and never touches the table. And one need not even keep these vectors in order to find the rule. It is enough to listen at one place, or at a sum of places with chosen weights: one number at each step, and twice as many as the rule is long. Doug Wiedemann made [a method](https://www.csd.uwo.ca/~mmorenom/CS424/Ressources/WIEDEMANN-IEEE-1986.pdf) of this in $1986$. The weights are chosen by chance. If the field is large, the rule of the one place is then very probably that of the whole vector, and one can test at the end whether $Tx = b$.

:::found
- All rules of a list are multiples of the shortest one
- A list with a rule of length at most $n$ is known from $2n$ numbers, and not from fewer
- A relation among $b, Tb, T^2b, \dots$ solves the equation $Tx = b$
:::

# Cut out and put in
@ Can one read a rule off the arrows?

For one vector a rule of length $n$ was enough. For all vectors together we only have $n^2$. Let us look at two places. The table
$$A = \begin{pmatrix} a & b\\ c & d\end{pmatrix}$$
belongs to a net with two points and four arrows. The arrow from point $1$ to itself has the weight $a$, that from $1$ to $2$ the weight $b$, and so on.

:::try twobytwo
Find a relation between $A^2$, $A$ and $1$. Here one step less than expected is enough.
+++ A hint
Calculate $A^2$. In which way does the lower left entry of $A^2$ depend on $c$?
+++ Ours
We have
$$A^2 = \begin{pmatrix} a^2 + bc & (a+d)b\\ (a+d)c & d^2 + bc\end{pmatrix} .$$
Away from the diagonal this is $(a + d)A$. On the diagonal $a^2 + bc - (a+d)a = bc - ad$, and also $d^2 + bc - (a+d)d = bc - ad$. So
$$A^2 - (a + d)A + (ad - bc) = 0 .$$
:::

Three things occur here. Look at them in the net: $a$ and $d$ are the loops at one point, $bc$ is the loop from $1$ to $2$ and back, and $ad$ are two loops that do not touch each other. This can be said for every net.

Let $A$ be a table with $n$ rows and $n$ columns. For us it is a net with $n$ points and an arrow from $i$ to $j$ with the weight $a_{ij}$, for each $i$ and $j$. A *walk* of $m$ steps goes along $m$ arrows, one after the other. Its weight is the product of the weights of its arrows, and a walk with $0$ steps has the weight $1$. By the definition of the product of tables, the entry of $A^m$ in row $i$ and column $j$ is the sum of the weights of all walks with $m$ steps from $i$ to $j$. A *loop* is a closed walk that visits no point twice before it returns, and it does not matter where one begins. Now let $c_k$ be the following sum. Take each set of loops that have no points in common and together have exactly $k$ points. Multiply the weights of all arrows in it, and take this with a minus sign if the number of loops is odd. Add over all such sets. For $k = 0$ there is only the empty set, and $c_0 = 1$.

:::law Walks and loops
For every table $A$ with $n$ rows and $n$ columns and entries from a commutative ring
$$A^n + c_1A^{n-1} + c_2A^{n-2} + \dots + c_{n-1}A + c_n = 0 .$$
:::

So the length $n$ is enough for all vectors together, and one can read the rule off the net. The theorem is named after [Arthur Cayley and William Rowan Hamilton](A:lin.charpoly.cayley-hamilton). Usually one says it with a determinant.

:::try sameasdet
Show that $t^n + c_1t^{n-1} + \dots + c_n$ is the determinant of $t - A$.
+++ A hint
A permutation consists of cycles. A cycle of length $l$ has the sign $(-1)^{l-1}$.
+++ Ours
The determinant is a sum over all permutations of the $n$ points. For each permutation one multiplies the entries at $(i, \sigma(i))$ and the sign. A point $i$ with $\sigma(i) = i$ gives $t - a_{ii}$, and there one can choose $t$ or $-a_{ii}$. Another point gives $-a_{i\sigma(i)}$. If one has chosen $t$ at $n - k$ points, the others form disjoint loops on $k$ points, where a chosen $-a_{ii}$ is a loop with one point. The product has the sign $(-1)^k$ from the minus signs and, for each loop of length $l$, the sign $(-1)^{l-1}$. Together that is $(-1)^k(-1)^{k - s} = (-1)^s$, where $s$ is the number of loops. So the coefficient of $t^{n-k}$ is $c_k$.
:::

Now to the proof. It uses no determinant, and no calculation at all. Take the entry of the sum in row $i$ and column $j$. It is a sum over *pairs*: a walk from $i$ to $j$ with $n - k$ steps, and a set of disjoint loops with $k$ points in all. Each pair has a weight, the product over all arrows of both, and a sign, which is minus if the number of loops is odd. We must show that everything cancels.

So for each pair one needs a partner with the same arrows and the opposite sign. It has one loop more or one loop less. Go along the walk, and stop as soon as something happens.

:::piece loops
:::

*Press the point where it happens first.* The walk is drawn with thin arrows and begins at the ring, the loops are thick. Then a loop changes from one side to the other. *Press the same point again, and everything is as before.*

:::try happens
Say exactly what can happen for the first time when one goes along the walk, and what one does then. Why must something happen?
+++ A hint
How many points does the walk visit if one counts repetitions, and how many points lie on the loops?
+++ Ours
Two things can happen. Either one comes to a point $p$ that lies on one of the loops. The starting point counts too. Then one puts this loop into the walk: the walk goes round it once from $p$ to $p$ and then continues as before. Or one comes to a point $p$ at which the walk has been before. Then one cuts the piece of the walk between the two visits out and makes it a loop. It is a loop because no other point has been repeated so far, and it is disjoint from the other loops because until now the walk has met none.

Both cannot happen at the same moment. If $p$ lay on a loop and the walk had been at $p$ before, something would have happened there already.

Something must happen, since the walk with its $n - k$ steps visits $n - k + 1$ points, counted with repetitions, and there are $k$ points on the loops. Together that is $n + 1$, and the net has only $n$ points.
:::

:::try partner
Finish the proof. Which pairs arise, and what is the partner of the partner?
+++ Ours
All arrows are kept, only their distribution changes. So the product of the weights stays the same. The walk still goes from $i$ to $j$. If a loop with $l$ points changes sides, the walk has $l$ steps more or less, and the loops have $l$ points less or more, so that the numbers still add up to $n$. The number of loops changes by one, so the sign is reversed.

And the partner of the partner is the first pair. If a loop has been put in at $p$, then up to $p$ nothing has changed. Behind $p$ the walk now runs through the points of the loop. They were not on the way to $p$, or something would have happened before. They do not lie on other loops either. So the first thing that happens is the return to $p$, and the loop is cut out again. Conversely, if one has cut out a loop at $p$, then the walk now meets this loop at $p$, and before that nothing happens, as before. So it is put in again.

The pairs therefore fall into twos, each of which has the sum $0$.
:::

This proof is due to [Howard Straubing](https://doi.org/10.1016/0012-365X(83)90164-4), $1983$. It shows without a further word that the theorem holds for whole numbers, for the hours of a clock and for polynomials as entries. Division never occurs, and that the ring is commutative was needed only to say "the product of the weights" without an order. This freedom will soon be worth a lot.

:::read R:dev.lin.annihilate.own.four-zeros | Why does an operator satisfy its own polynomial?
There the same theorem is proved with the determinant, and one sees why it is not enough to write $\det(A - A) = 0$.
:::

:::try nineteen
For the knight without the key $5$ one has nine points. An arrow from $i$ to $j$ of weight $1$ stands for each possible move. Find $c_1$, $c_2$ and $c_3$.
+++ A hint
No move leads from a key to itself. A loop with three points would be a triangle.
+++ Ours
There are no loops with one point, so $c_1 = 0$. Loops with two points go to a neighbour and back. There is one for each pair of keys that are a knight's move apart. The $20$ possible moves make $10$ such pairs, so $c_2 = -10$. For three points one would need a triangle, or a loop with one point. On a chessboard the knight changes the colour of its field with each move, so there is no closed way with an odd number of steps, and $c_3 = 0$.

The rule of length nine therefore begins with $t^9 - 10t^7$, and all other coefficients at even powers of $t$ are $0$ too. It is $t^4 - 6t^2 + 4$ times $t^5 - 4t^3 + 4t$. The rule for the sum over all keys was shorter because it knows less.
:::

## The sum of the diagonal

The same exchange proves one more thing. The *trace* $\operatorname{tr}A$ is the sum of the diagonal. The trace of $A^m$ is the sum of the weights of all closed walks with $m$ steps, where the starting point counts.

:::law Newton's formulas
Let $A$ be a table with $n$ rows and $n$ columns over a commutative ring. Put $c_k = 0$ for $k > n$. For each $m \ge 1$
$$\operatorname{tr}(A^m) + c_1\operatorname{tr}(A^{m-1}) + \dots + c_{m-1}\operatorname{tr}(A) + m\,c_m = 0 .$$
:::

:::try newton
Prove this with the same exchange. Which pairs have no partner?
+++ A hint
Now take pairs of a closed walk with $m - k \ge 1$ steps and loops with $k$ points. What if the first thing that happens is that the walk returns to its beginning?
+++ Ours
Take all pairs of a closed walk with $m - k \ge 1$ steps, with its starting point, and a set of disjoint loops on $k$ points, for $k = 0, \dots, m - 1$. The sum over all of them is the left side without the last term. Go along the walk from its starting point as before. Something always happens, since at the latest at its end the walk is at a point that it has seen. Again put in or cut out.

There is one exception. If the walk visits no point twice before its end and meets none of the loops, then it is itself a loop, and if one cuts it out, no step is left. These pairs have no partner. In all other cases the exchange works as before, the starting point stays the same, and the partner of the partner is the first pair. So the other pairs cancel.

What do the pairs without a partner look like? The walk and the loops together form a set of disjoint loops with $m$ points, and one of these points is marked, the start of the walk. Conversely each such set with a marked point is one of these pairs. There are $m$ ways to mark a point, and the sign is that of one loop less. So the rest has the sum $-m\,c_m$.
:::

So if one may divide by $1, 2, \dots, n$, then the numbers $\operatorname{tr}A, \operatorname{tr}A^2, \dots, \operatorname{tr}A^n$ determine all coefficients $c_k$. In particular: *if these traces are all zero, then $c_1 = \dots = c_n = 0$ and $A^n = 0$.*

:::answer 1
**Which polynomial equations does an operator satisfy?** What do you say now? Which equation is there always, and how do all the others come from the shortest one?
:::

:::found
- Every table with $n$ rows satisfies an equation of degree $n$, whose coefficients are sums over disjoint loops
- The proof is an exchange: cut out a loop, or put one in
- The same exchange gives Newton's formulas for the traces of the powers
:::

# The mean of the two before
@ What does the equation reveal about the operator?

A number stands on each face of a cube. In one step every number is replaced by the mean of the numbers on the four neighbouring faces. The opposite face does not count.

:::piece cube
:::

*Press a face to add $1$ to its number. Then take steps.* Everything becomes more and more equal. But what is hidden in it?

:::try third
Compare the numbers on one face after the first, second and third step. How does the third come from the first and the second? Prove it.
+++ A hint
Let $S$ be the sum of all six numbers, and $s$ the sum of the numbers on the face and on the opposite face.
+++ Another hint
What happens to $s$ in one step?
+++ Ours
The third number is the mean of the first and the second. The four neighbours of a face are all faces except itself and the opposite one. So after one step the number is $\frac{S - s}4$, on the face and on its opposite. So $s$ becomes $\frac{S-s}2$. The sum $S$ stays, as each number is given to four faces, a quarter to each.

Do it again: the number becomes $\frac14\bigl(S - \frac{S-s}2\bigr) = \frac{S + s}8$, and $s$ becomes $\frac{S+s}4$. Once more: $\frac14\bigl(S - \frac{S+s}4\bigr) = \frac{3S - s}{16}$. And this is
$$\frac12\Bigl(\frac{S-s}4 + \frac{S+s}8\Bigr) .$$
:::

If $T$ is the operator of one step, then $T^3 = \frac12(T^2 + T)$. So from the first step on, each state is the mean of the two before it. On six faces one would have expected a rule of length six, and here is one of length three:
$$T^3 - \tfrac12T^2 - \tfrac12T = T\,(T - 1)\,\bigl(T + \tfrac12\bigr) = 0 .$$

Now a single face. Take the mean of the last two numbers again and again: after $0$ and $1$ come $\frac12$, $\frac34$, $\frac58$, and so on. Each new step goes back by half of the one before. So the walk ends at a third of the way from the second number back to the first. If $x_1$ and $x_2$ are the numbers after one and after two steps, then everything ends at $\frac{x_1 + 2x_2}3$. In the language of operators: $\frac13(T + 2T^2)$ is the operator that calculates the end in one go.

:::try end
Calculate $\frac13(T + 2T^2)$ with the formulas from the last task. What does it do with six numbers?
+++ Ours
$\frac13\bigl(\frac{S - s}4 + \frac{S+s}4\bigr) = \frac S6$. It puts the mean of all six numbers on every face.
:::

This is one of three operators of this kind. Press *Take it apart* in the piece to see all three. Every state of the cube is a sum of three states. The first has the same number everywhere, and a step does not change it. In the second, opposite faces have opposite numbers, and a step makes it zero at once. In the third, opposite faces have the same number and the sum is $0$, and a step multiplies it by $-\frac12$. These are the three roots of the equation, $1$, $0$ and $-\frac12$. The equation alone knows this. One does not need the cube for it.

:::law Different roots take the space apart
Let $T$ be an operator on a space $V$ over a field, of any dimension, and suppose
$$(T - \lambda_1)(T - \lambda_2)\cdots(T - \lambda_k) = 0$$
with different numbers $\lambda_1, \dots, \lambda_k$ of the field, $k \ge 1$. Let $P_i$ be the product of all $\frac{T - \lambda_j}{\lambda_i - \lambda_j}$ with $j \ne i$. Then every vector is
$$v = P_1v + P_2v + \dots + P_kv, \qquad T(P_iv) = \lambda_iP_iv ,$$
and there is no other way to write $v$ as a sum $v_1 + \dots + v_k$ with $Tv_i = \lambda_iv_i$. For all $m \ge 0$
$$T^m = \lambda_1^mP_1 + \lambda_2^mP_2 + \dots + \lambda_k^mP_k .$$
:::

:::try lagrange
Prove it.
+++ A hint
Look first at the polynomials $p_i(t)$, the product of all $\frac{t - \lambda_j}{\lambda_i - \lambda_j}$ with $j \ne i$. Which values do they have at $\lambda_1, \dots, \lambda_k$? What is their sum?
+++ Ours
We have $p_i(\lambda_i) = 1$ and $p_i(\lambda_j) = 0$ for $j \ne i$. So $p_1 + \dots + p_k - 1$ is zero at the $k$ different places $\lambda_1, \dots, \lambda_k$. But its degree is at most $k - 1$, so it is the polynomial $0$. Put $T$ in: $P_1 + \dots + P_k = 1$. That is the first equation.

$(T - \lambda_i)P_i$ is, up to a number, the product of all $T - \lambda_j$, and so it is $0$. That is the second.

Now let $v = v_1 + \dots + v_k$ with $Tv_i = \lambda_iv_i$. A polynomial in $T$ multiplies $v_i$ by its value at $\lambda_i$. So $P_iv_j = p_i(\lambda_j)v_j$ is $v_i$ for $j = i$ and $0$ for $j \neq i$. Hence $P_iv = v_i$, and there is only one way. If one applies $T$ to the first equation $m$ times, one gets the last one.
:::

:::try thousand
What does the cube look like after $1000$ steps? How far is it from being equal everywhere?
+++ Ours
$T^{1000} = P_1 + \bigl(\frac12\bigr)^{1000}P_{-1/2}$, where $P_1$ gives the mean of all six. The part with the root $0$ has disappeared. The third part has kept its form and has shrunk by a factor with about three hundred zeros behind the point. But it is not zero. If it was there at the beginning, it is there for ever.
:::

So the shortest polynomial is not just a formula for calculating high powers. Its roots are the numbers by which $T$ can multiply a vector, and it hands over the tools that cut the space into the parts where it does so. One gets each part as a polynomial in $T$, without solving any equation for vectors.

:::try swap
On all real functions of one variable let $T$ replace $f(x)$ by $f(-x)$. Which equation does $T$ satisfy, and into which parts does it cut the functions? Then let $T$ replace $f(x)$ by $f(1 - \frac1x)$, on the functions that are defined for all real $x$ except $0$ and $1$. Which equation do you find now?
+++ A hint
Carry out the second step twice, then three times.
+++ Ours
In the first case $T^2 = 1$, so $(T - 1)(T + 1) = 0$. With the roots $1$ and $-1$ one gets $P_1 = \frac{T+1}2$ and $P_{-1} = \frac{1 - T}2$. Each function is the sum of the even function $\frac{f(x) + f(-x)}2$ and the odd function $\frac{f(x) - f(-x)}2$.

In the second case put $1 - \frac1x$ in for $x$ in $1 - \frac 1x$. This gives $1 - \frac{x}{x - 1} = \frac{-1}{x-1} = \frac1{1-x}$. Once more gives $1 - \frac{x}{x-1}$ for the inner step, that is, $1 - (1 - x) = x$. So $T^3 = 1$. The polynomial $t^3 - 1$ has over the real numbers only the root $1$. Over the complex numbers it has three different roots, and complex functions are cut into three parts. In any case $\frac{1 + T + T^2}3$ projects onto the functions that do not notice the exchange.
:::

If a root occurs twice, the space need not fall apart.

:::try shear
Let $T = \begin{pmatrix} 1 & 1\\ 0 & 1\end{pmatrix}$. Find its shortest equation. What are its powers? Compare with $T^m = \lambda_1^mP_1 + \dots$
+++ Ours
$(T - 1)^2 = 0$, but $T - 1 \ne 0$. So the shortest polynomial is $(t-1)^2$. With $N = T - 1$ and $N^2 = 0$ one gets $T^m = (1 + N)^m = 1 + mN$. So the factor $m$ appears, which does not occur in a sum of powers $\lambda^m$ with fixed coefficients. A vector that is multiplied by $1$ must satisfy $Nv = 0$, so it lies on one line. So the plane is not a sum of such parts.
:::

:::read R:dev.lin.annihilate.equation.one-more-than-itself | What does one equation tell about an operator?
There one starts from $T^2 = T + 1$ and nothing else, and finds the inverse of $T$ and all numbers by which it can stretch a vector.
:::

:::found
- On the faces of a cube every state is the mean of the two before, from the third step on
- An equation with different roots cuts the space into parts, and the cutting tools are polynomials in the operator
- With a double root this can fail
:::

# In every order
@ Which equations do all tables satisfy together?

The equation of a table depends on the table. Its coefficients are made of the entries. Is there also an equation that is the same for all tables with $n$ rows, with no knowledge of the entries?

:::try onlyone
Show that there is no polynomial $f \ne 0$ in one variable with $f(A) = 0$ for all real tables with $n$ rows and columns, $n \ge 1$.
+++ Ours
Take tables with the number $\lambda$ on the diagonal and zeros elsewhere. For them $f(A)$ has $f(\lambda)$ on the diagonal. So $f(\lambda) = 0$ for all real $\lambda$. But a polynomial that is not $0$ has only finitely many roots.
:::

With one table it does not work. With two tables there is something new, namely their order. For numbers $ab - ba = 0$ always holds, so for $n = 1$ there is such an equation. For $n = 2$ the tables $AB$ and $BA$ can be different. But they are not different in every possible way.

:::try hall
Let $A$, $B$, $C$ be tables with two rows and columns over a field. Put $X = AB - BA$. Show that $X^2C = CX^2$.
+++ A hint
What is the trace of $X$? And what does the equation of $X$ look like then?
+++ Ours
The traces of $AB$ and $BA$ are equal, because both are the sum of all products $a_{ij}b_{ji}$. So $\operatorname{tr}X = 0$. The equation $X^2 - (\operatorname{tr}X)X + \det X = 0$ becomes $X^2 = -\det X$. So $X^2$ is a multiple of $1$, and that commutes with everything.
:::

So $(AB - BA)^2C - C(AB - BA)^2 = 0$ is an equation that holds for *all* triples of tables with two rows. It has five factors in each product. Can one do with fewer?

Look at the simplest of these equations again, $ab - ba = 0$. One multiplies two things in both orders, once with plus and once with minus. For $k$ tables there are $k!$ orders. Let
$$S_k(A_1, \dots, A_k) = \sum_\sigma \pm A_{\sigma(1)}A_{\sigma(2)}\cdots A_{\sigma(k)}$$
be the sum over all orders, with the sign $+$ if one reaches the order from the first one by an even number of exchanges of two tables, and with $-$ if the number is odd. So $S_2(A, B) = AB - BA$, and $S_3$ has six terms.

:::piece orders
:::

*Choose the size of the tables and their number.* The piece takes tables with small whole numbers by chance, multiplies them in every order and adds. *For which numbers does the sum vanish?*

:::try guess
What do you suspect? And if $S_k$ is zero for all tables of a size, what about $S_{k+1}$?
+++ Ours
For one row it is zero from $k = 2$ on, for two rows from $k = 4$, for three rows from $k = 6$. So the suspicion is $S_{2n} = 0$ for $n$ rows.

If one sorts the orders in $S_{k+1}$ by the first table, one gets
$$S_{k+1}(A_1, \dots, A_{k+1}) = \sum_i \pm A_i\,S_k(\text{the others}) .$$
So if $S_k$ is always zero, then $S_{k+1}$ is too.
:::

That there is some $k$ with this property is easy to see. $S_k$ is linear in each of its tables, and it is zero if two of them are equal, because then the orders cancel in pairs. The tables with $n$ rows form a space of dimension $n^2$. If one takes $n^2 + 1$ of them, one is a combination of the others, and the sum becomes $0$. That is $5$ for two rows, and $10$ for three. The truth is $4$ and $6$.

:::try four
Show that $S_4 = 0$ for tables with two rows. Start by calculating $S_4(1, B, C, D)$.
+++ A hint
The table $1$ can stand in each of the four places. What remains, and with which sign?
+++ Another hint
The space of these tables has dimension $4$, and it has a basis that contains $1$.
+++ Ours
In $S_4(1, B, C, D)$ the $1$ can be left out of each product. If it stands in the first, second, third or fourth place, the remaining sum is $S_3(B, C, D)$ with the sign $+, -, +, -$. Together that is $0$.

Now choose a basis $1, X, Y, Z$ of the tables with two rows. Write $A, B, C, D$ in this basis and multiply out. Terms in which a table of the basis occurs twice are zero. In all others $1, X, Y, Z$ occur in some order, and up to a sign that is $S_4(1, X, Y, Z) = 0$.
:::

This trick works for $n = 2$ because $4$ is just the dimension. For $n = 3$ one would have $9$ instead of $6$. The general theorem was proved in $1950$ by Shimshon Amitsur and Jacob Levitzki, by a long calculation. We take a way that Shmuel Rosset found in $1976$, and on it we meet everything from [the net with the loops](A:lin.charpoly.cayley-hamilton) again.

:::law The sum over all orders
For any $2n$ tables with $n$ rows and $n$ columns and entries from a commutative ring $S_{2n}(A_1, \dots, A_{2n}) = 0$.
:::

The idea is to let the signs come from the calculation itself. Invent new letters $e_1, \dots, e_{2n}$ which commute with all numbers and for which
$$e_ie_j = -e_je_i, \qquad e_ie_i = 0 .$$
A product of different letters can be sorted, and each exchange of neighbours costs a minus sign. [Such a calculation](A:lin.exterior.power) has no contradictions: the $2^{2n}$ sorted products of different letters are linearly independent. Now let the $A_i$ have rational entries, and put all tables into one:
$$X = A_1e_1 + A_2e_2 + \dots + A_{2n}e_{2n} .$$
This is one table with $n$ rows, whose entries are sums of letters with coefficients.

:::try power
Calculate $X^2$ for two tables, and then $X^{2n}$ in general. Why do we have to show $X^{2n} = 0$?
+++ Ours
$(A_1e_1 + A_2e_2)^2 = A_1A_2e_1e_2 + A_2A_1e_2e_1 = (A_1A_2 - A_2A_1)e_1e_2$. In $X^{2n}$ each letter can occur only once, so all of them must occur, in some order. If one sorts the letters, one gets exactly the sign of the order. So
$$X^{2n} = S_{2n}(A_1, \dots, A_{2n})\;e_1e_2\cdots e_{2n} .$$
Since $e_1 \cdots e_{2n} \ne 0$, the sum over all orders is zero exactly if $X^{2n} = 0$.
:::

The entries of $X$ do not commute, so our theorem on walks and loops says nothing about $X$. But the entries of $Y = X^2$ do.

:::try even
Why? And show that $\operatorname{tr}(Y^k) = 0$ for all $k \ge 1$.
+++ A hint
How often must one exchange neighbours in order to bring $e_1e_2$ past $e_3e_4$?
+++ Another hint
In $X^{2k}$ each product of $2k$ different letters has a sum $S_{2k}$ in front of it. Move the last table in each product of this sum to the front. What does the trace say, and what does the sign say?
+++ Ours
The entries of $Y$ are sums of products of two letters. To bring a pair past a pair one needs four exchanges, so an even number. So the entries of $Y$ commute with each other, and they lie in a commutative ring $R$, consisting of sums of products with an even number of letters.

In $Y^k = X^{2k}$ there stands in front of each sorted product of $2k$ different letters a sum $S_{2k}$ of the $2k$ tables with these numbers. So it is enough to see that $\operatorname{tr}S_{2k}(B_1, \dots, B_{2k}) = 0$. The trace of a product does not change if the last factor is brought to the front. But for $2k$ factors this takes $2k - 1$ exchanges, so an odd number. So the orders fall into pairs. The order $\sigma$ and the one that arises from it by this move have the same trace and opposite signs. More exactly: the move maps all orders one to one onto all orders and reverses the sign, so the sum of the traces equals its own negative, and it is $0$.
:::

Now everything is there. $Y$ is a table with $n$ rows over the commutative ring $R$, in which one can divide by whole numbers. The traces of all its powers are zero. By Newton's formulas $c_1 = \dots = c_n = 0$, and the theorem on walks and loops says $Y^n = 0$. But $Y^n = X^{2n}$. That proves the law for rational entries.

:::try otherrings
How does one get from rational entries to a clock with $6$ hours, or to any commutative ring?
+++ Ours
Each entry of $S_{2n}(A_1, \dots, A_{2n})$ is a polynomial with whole coefficients in the $2n \cdot n^2$ entries of the tables. We have shown that it has the value $0$ for all rational numbers. A polynomial over an infinite field that is $0$ everywhere has only coefficients $0$. So one gets $0$ in every commutative ring.
:::

:::try staircase
Show that one factor less is not enough: find $2n - 1$ tables with $n$ rows for which $S_{2n-1}$ is not zero.
+++ A hint
Let $E_{ij}$ have a $1$ in row $i$ and column $j$ and zeros elsewhere. When is a product of such tables not zero?
+++ Another hint
Think of arrows. Find $2n - 1$ arrows that can be walked through in only one order.
+++ Ours
$E_{ij}$ is a net with the single arrow from $i$ to $j$. A product of such tables is not zero exactly if the arrows form a walk in the given order. Take
$$E_{11},\, E_{12},\, E_{22},\, E_{23},\, \dots,\, E_{n-1,n},\, E_{nn} .$$
These are $2n - 1$ arrows, and they can only be used in this order: at each point one must first go round the loop, because one never returns. So of all $(2n-1)!$ products only one is different from zero, and $S_{2n-1} = E_{1n}$.
:::

So the number of factors from which on the sum over all orders vanishes measures the size of the tables. Somebody who only sees how the tables are multiplied, and never the entries, can find out from it how many rows they have.

## Two operators that nearly commute

The trick with the traces has a second use, for only two operators. Physicists look for quantities that commute with the operator of the energy, since these do not change in time. Sometimes one finds a pair $A$, $B$ for which $AB - BA$ is not zero but at least commutes with $A$.

:::try jacobson
Let $A$ and $B$ be tables with $n$ rows over the rational, real or complex numbers, $C = AB - BA$ and $AC = CA$. Show that $C^n = 0$.
+++ A hint
Find for each $k \ge 1$ a table $D$ with $C^k = AD - DA$.
+++ Ours
Since $C$ commutes with $A$, we have
$$C^k = C^{k-1}(AB - BA) = A(C^{k-1}B) - (C^{k-1}B)A .$$
So $\operatorname{tr}(C^k) = 0$ for all $k \ge 1$. By Newton's formulas all $c_k$ of $C$ are zero, and so $C^n = 0$.
:::

So such a $C$ is never $1$, and never a rotation. It can only be something whose powers die out. The same argument shows why the pair of place and momentum in quantum physics, with $AB - BA = c \cdot 1$ and $c \ne 0$, needs a space of infinite dimension.

:::read R:dev.lin.annihilate.nilpotent.hundredth-power | What do the powers of a nilpotent matrix show?
There one sees what is special about operators whose powers die out, and why the traces do not suffice when one calculates modulo a prime.
:::

:::answer 2
**Which polynomial equations does an operator satisfy?** Say now also what is the same for all operators on a space of dimension $n$, and how one can tell the dimension by it.
:::

:::found
- For two rows the square of $AB - BA$ commutes with everything
- The signed sum over all orders of $2n$ tables with $n$ rows is always zero, and for $2n - 1$ tables it is not
- If $AB - BA$ commutes with $A$, then its powers die out
:::

# One for everybody
@ What remains in infinite dimension?

So far one thing was behind everything: in a space of dimension $n$ there is no room for $n + 1$ independent vectors. What remains without this?

Let $D$ be the operator that takes the derivative, on all real polynomials. For $v = x^3 - 5x$ one has $D^4v = 0$. So each polynomial is killed by a power of $D$. But there is no power that kills all of them, and [no other polynomial in $D$](A:lin.annihilate.false-vector-by-vector) does so either. Everybody has an equation, and there is none for everybody.

Is it always like this in infinite dimension? No. The operator that replaces $f(x)$ by $f(-x)$ has $T^2 = 1$. What makes the difference? For $D$ the lengths of the rules grow beyond every bound. That is the only thing that can go wrong.

:::law A bound is enough
Let $T$ be an operator on a space $V$ over a field, of any dimension, and let $d \ge 1$. Suppose that for each vector $v$ there is a polynomial $f \ne 0$ of degree at most $d$, which may depend on $v$, with $f(T)v = 0$. Then there is one polynomial $f \ne 0$ of degree at most $d$ with $f(T)v = 0$ for all $v$.
:::

:::try bound
Prove it. In [a space of finite dimension](A:lin.annihilate.vector) that $T$ keeps, there is always a vector whose shortest polynomial is that of all vectors.
+++ A hint
Choose a vector $v$ whose shortest polynomial has the largest degree that occurs. Then take any other vector $w$.
+++ Another hint
Which space contains $v$ and $w$ and is kept by $T$? Is its dimension finite?
+++ Ours
Each vector $v$ has a shortest polynomial $\mu_v$ with the highest coefficient $1$, and all its degrees are at most $d$. Choose $v$ so that the degree of $\mu_v$ is as large as possible. We show that $\mu_v(T)w = 0$ for each $w$.

Let $W$ be the space of all combinations of $v, Tv, T^2v, \dots$ and $w, Tw, T^2w, \dots$ It is kept by $T$. Because of the rules its dimension is at most $2d$. So there is a vector $u$ in $W$ whose polynomial $\mu_u$ kills all of $W$. Then it kills $v$, and so it is a multiple of $\mu_v$. But its degree is not larger than that of $\mu_v$. Hence $\mu_u = \mu_v$, and $\mu_v(T)w = 0$.
:::

This idea is due to Irving Kaplansky. For the derivative on polynomials the bound is missing. But there is another kind of order that can come to help.

## A different zero at each place

Take a list of numbers and write below it the differences of neighbours, below that their differences, and so on. For a list such as $0, 1, 4, 9, 16, \dots$ the third row is zero. In general: if the values of a polynomial of degree $d$ stand in the first row, then row $d + 1$ below it is zero everywhere.

Now be more modest. We do not demand that a whole row is zero. We demand only that *below each place somewhere* there is a zero, and it may lie at a different depth for each place.

:::piece differences
:::

*Move the numbers in the places $0$, $2$, $4$ and $6$ as you like.* The numbers between them are chosen so that under each of the first places a zero stands, one row deeper each time.

:::try discrete
Show that in this way one can get lists that are not values of a polynomial, although under each place there is a zero in some row.
+++ A hint
Which entries of the first row does the number in row $k + 1$ under the place $k$ depend on?
+++ Ours
The number in row $r$ under the place $k$ depends on $a_k, a_{k+1}, \dots, a_{k+r}$, and $a_{k+r}$ occurs in it with the coefficient $1$. Demand a zero in row $k + 1$ under the place $k$, for each $k \ge 0$. This demand fixes $a_{2k+1}$ if the earlier numbers are known. For $k = 0, 1, 2, \dots$ these are the odd places, each once. So all numbers in even places are free. Choose for example $a_{2k} = 2k \cdot (2k-1) \cdots 2 \cdot 1$. This grows faster than any polynomial.
:::

So for lists the order at each single place is worth nothing for the whole. And now the same question for functions on the line. Let $f$ be a real function that has derivatives of every order. Suppose that at each place $x$ some derivative is zero, the third at one place, the hundredth at another:
$$\text{for each } x \text{ there is an } n \text{ with } f^{(n)}(x) = 0 .$$
Again everybody has an equation. There are more places than for lists, and one could think that there is still more freedom.

:::law Some derivative is zero everywhere
Let $f$ be a real function on the whole line that has derivatives of every order. If for each real $x$ there is an $n \ge 0$ with $f^{(n)}(x) = 0$, then $f$ is a polynomial.
:::

[Ernest Corominas and Ferran Sunyer i Balaguer](https://ar5iv.labs.arxiv.org/html/0704.3232) proved this in $1954$. What is behind it is that the line has no holes. The exact form in which we need it is [a theorem of René Baire](A:top.baire.nested): *if a closed set $X$ of real numbers that is not empty is the union of closed sets $X_0, X_1, X_2, \dots$, then one of them contains all points of $X$ that lie in some open interval $(a, b)$, and there are such points.*

Call a place *quiet* if there is an open interval around it in which $f$ is equal to a polynomial. Let $X$ be the set of all places that are not quiet. We have to show that it is empty.

:::try glue
Show first: if all places of an open interval are quiet, then $f$ is one single polynomial on this interval.
+++ A hint
If two polynomials agree on an interval, then they are equal.
+++ Ours
Let $c$ be a place in the interval, and $p$ the polynomial that agrees with $f$ near $c$. Let $e$ be the largest number, or $\infty$, for which $f = p$ on $[c, e)$. If $e$ lay inside the interval, then $e$ would be quiet, so $f$ would be equal to a polynomial $q$ around $e$. To the left of $e$ both $p$ and $q$ agree with $f$ on a small interval, so $p = q$, and $f = p$ also a little beyond $e$. That contradicts the choice of $e$. To the left of $c$ it is the same.
:::

:::try alone
Show that $X$ has no lonely points: if $x$ lies in $X$, then each open interval around $x$ contains further points of $X$.
+++ A hint
Otherwise $f$ is a polynomial to the left of $x$ and a polynomial to the right of it. Think of the function that is $x^3$ on the right and $-x^3$ on the left. What is wrong with it?
+++ Ours
Suppose that in $(x - r, x + r)$ only $x$ itself is not quiet. By the last task $f$ is a polynomial on $(x - r, x)$ and a polynomial on $(x, x + r)$. Let $N$ be larger than both degrees. Then $f^{(N)} = 0$ on both sides, and since $f^{(N)}$ is continuous, also at $x$. A function whose derivative of order $N$ is zero on an interval is a polynomial there. So $x$ would be quiet.

In the example the third derivative jumps from $-6$ to $6$. So this function does not have derivatives of every order.
:::

Suppose now that $X$ is not empty. It is closed, because around a quiet place all places are quiet. Let $X_n$ be the set of all $x$ in $X$ with $f^{(n)}(x) = 0$. Each of these sets is closed, and by assumption they cover $X$. So by Baire there are an $n$ and an interval $(a, b)$ that contains points of $X$, and $f^{(n)} = 0$ at all points of $X$ in $(a, b)$.

:::try higher
Show that at these points all higher derivatives are zero too.
+++ A hint
Points of $X$ are never alone.
+++ Ours
Let $x$ be such a point. There are other points $x_1, x_2, \dots$ of $X$ in $(a, b)$ that tend to $x$. At all of them $f^{(n)}$ is zero. So the quotients $\frac{f^{(n)}(x_i) - f^{(n)}(x)}{x_i - x}$ are zero, and their limit is $f^{(n+1)}(x)$. So $f^{(n+1)}$ is zero at all points of $X$ in $(a, b)$. Go on in this way.
:::

:::try gaps
Finish the proof: show that $f^{(n)} = 0$ on all of $(a, b)$. Why is that a contradiction?
+++ A hint
Let $y$ be a quiet place in $(a, b)$. Go from $y$ towards a point of $X$ until you meet the first one.
+++ Ours
Let $y$ be a quiet place in $(a, b)$. There is a point of $X$ in $(a, b)$, say to the right of $y$. Since $X$ is closed, there is a first one, and we call it $c$. All places from $y$ to $c$, without $c$, are quiet. So on $[y, c)$ the function $f$ is a polynomial. Let $m$ be its degree. If $m \ge n$, then $f^{(m)}$ would be a constant different from $0$ on $[y, c)$, and so also at $c$, because $f^{(m)}$ is continuous. But at $c$ all derivatives from order $n$ on are zero. So $m < n$ or $f = 0$ there, and in both cases $f^{(n)}(y) = 0$. If the point of $X$ lies to the left of $y$, the argument is the same.

So $f^{(n)}$ is zero on all of $(a, b)$, and $f$ is a polynomial on $(a, b)$. Then all places in $(a, b)$ are quiet. But there were points of $X$ among them.
:::

So $X$ is empty, all places are quiet, and by the first of these tasks $f$ is one polynomial on the whole line. The lists had no Baire. There one could let the depth of the zeros grow step by step. On the line there is no next place, and so there is no way to put it off.

:::found
- If the lengths of the rules of all vectors are bounded, there is one rule for all
- For lists of numbers a zero below each place says nothing about the whole
- A function with derivatives of every order that has a zero derivative at each place is a polynomial
:::

# Your turn
@ Where would you look for an equation?

## Four problems

:::try golden
**The dimension betrays itself.** An operator $T$ on a space of finite dimension over the *rational* numbers satisfies $T^2 = T + 1$. Show that the dimension is even. Is this also true over the real numbers?
+++ A hint
Let $v \ne 0$. Can $Tv$ be a rational multiple of $v$?
+++ Another hint
Take a plane that is spanned by $v$ and $Tv$. Then choose a vector outside of it.
+++ Ours
If $Tv = \lambda v$ with $v \ne 0$, then $\lambda^2 = \lambda + 1$, and this equation has no rational solution, since $5$ is not the square of a fraction. So $v$ and $Tv$ are independent for each $v \ne 0$. They span a plane $E_v$, which is kept by $T$ because of $T(Tv) = Tv + v$.

Suppose $U$ is a sum of some such planes, kept by $T$, and not the whole space. Choose $w$ outside $U$. The intersection of $U$ and $E_w$ is kept by $T$. It is not all of $E_w$. If it were a line, $T$ would multiply its vectors by a rational number, which is impossible. So it is $0$, and $U + E_w$ has dimension $\dim U + 2$. In this way one fills the space with planes.

Over the real numbers it is not true. On the line let $T$ multiply by $\frac{1 + \sqrt5}2$.
:::

:::try onechange
**A single change.** Let $u$ and $v$ be two columns with $n$ numbers, both not $0$, and $A = uv^{\mathsf T}$, so that $a_{ij} = u_iv_j$. Find the shortest equation of $A$ for $n \ge 2$, and with it the inverse of $1 + A$. When is there none? How can one use this if one has solved a large system of equations and then a single coefficient in it changes?
+++ A hint
Calculate $A^2 = u(v^{\mathsf T}u)v^{\mathsf T}$. The bracket is a number.
+++ Ours
With the number $s = v^{\mathsf T}u = u_1v_1 + \dots + u_nv_n$ one has $A^2 = sA$. So $t^2 - st$ is a rule. A shorter one would be $A = \lambda$, a multiple of $1$. For $n \ge 2$ this is impossible, because all rows of $A$ are multiples of one row, and $A \neq 0$.

Try $1 + xA$ for the inverse:
$$(1 + A)(1 + xA) = 1 + (1 + x + xs)A .$$
For $s \ne -1$ take $x = -\frac{1}{1 + s}$. For $s = -1$ one has $(1 + A)u = u + su = 0$, so $1 + A$ has no inverse.

If a table $M$ that can be inverted changes by $h$ in row $i$ and column $j$, it becomes $M + h\,e_ie_j^{\mathsf T} = M(1 + uv^{\mathsf T})$ with $u = h\,M^{-1}e_i$ and $v = e_j$. The inverse of the bracket is known, so the new inverse is $M^{-1} - \frac{1}{1 + s}\,uv^{\mathsf T}M^{-1}$, where $s = h$ times the entry of $M^{-1}$ in row $j$ and column $i$. That costs about $n^2$ steps, much less than beginning again.
:::

:::try dominoes
**Floors.** In how many ways can one cover a floor of width $3$ and length $m$ with dominoes of size $2 \times 1$? For $m = 0, 2, 4$ there are $1$, $3$ and $11$ ways. Find the rule. Then show that for each width $w$ the numbers obey a rule of length at most $2^w$.
+++ A hint
Lay the floor column by column. What does one have to know about the columns laid so far?
+++ Ours
*Width $3$.* For odd $m$ the number of cells is odd, so there is no way. Let $m \geq 4$ be even, and look at the first place where one can cut the floor straight across without cutting a domino. The first piece has an even length. For length $2$ there are $3$ such pieces. For each even length from $4$ on there are $2$: a domino stands across at the beginning and one at the end, on the same side, and all others lie lengthwise. Let $a_m$ be the number of ways. Then
$$a_m = 3a_{m-2} + 2a_{m-4} + 2a_{m-6} + \dots + 2a_0 .$$
Subtract the same equation for $m - 2$. For $m \ge 4$ one gets $a_m - a_{m-2} = 3a_{m-2} - a_{m-4}$, so $a_m = 4a_{m-2} - a_{m-4}$. This gives $1, 3, 11, 41, 153, \dots$

*Any width.* Lay the dominoes so that a column is finished before the next one begins. Then all one has to know is which cells of the next column are already covered by dominoes that stick out. That is a set of rows, and there are $2^w$ of them. For two such sets $P$ and $Q$ let $M_{PQ}$ be the number of ways to finish a column in which $P$ is already covered, so that $Q$ sticks out into the next one. A covering of length $m$ is a walk with $m$ steps from the empty set to the empty set. So the number is an entry of $M^m$, and $M$ has $2^w$ rows. By the law on walks and loops there is a rule of length $2^w$.
:::

:::try swapped
**The other way round.** Let $A$ and $B$ be tables, $A$ with $m$ rows and $n$ columns, $B$ with $n$ rows and $m$ columns. Suppose $f(AB) = 0$. Which equation does $BA$ satisfy? Show by an example that in general one cannot take $f$ itself.
+++ A hint
$B(AB)^kA = (BA)^{k+1}$.
+++ Ours
From the hint $B\,f(AB)\,A = g(BA)$ with $g(t) = t\,f(t)$. So $BA\cdot f(BA) = 0$. For the example let $A = \begin{pmatrix} 1 & 0\end{pmatrix}$ and $B = \begin{pmatrix} 0\\ 1\end{pmatrix}$. Then $AB = 0$ satisfies the equation $t$, but $BA = \begin{pmatrix} 0 & 0\\ 1 & 0\end{pmatrix}$ is not zero. Its square is.

So the shortest polynomials of $AB$ and of $BA$ are equal, or one of them is $t$ times the other.
:::

## Still open

**What do tables with three rows have in common?** For tables with two rows over the rational numbers one knows all equations that they satisfy together. [Vesselin Drensky showed](https://arxiv.org/abs/2007.13634) that they all follow from two: from the sum over the orders of four tables, and from the fact that $(AB - BA)^2$ commutes with everything. For three rows a finite list must exist too. That was proved by Alexander Kemer in $1987$. But [nobody has been able](https://arxiv.org/abs/2007.13634) to write one down.

**Can one make zero?** Somebody gives you a few tables with whole numbers. Can one multiply them in some order, with repetitions, so that the product is $0$? For a single table one has only to look at one power, namely the one with as many factors as there are rows. For several tables with three rows it has been known since $1970$ that no method can decide this in all cases. In November $2026$ [four authors announced a proof](https://arxiv.org/abs/2611.06562) that there is none even for tables with two rows. It was a few weeks old when this was written. *So one table has an equation that tells everything, and a handful of tables can hide any riddle.*

:::answer 3
**Which polynomial equations does an operator satisfy?** Answer for the last time. Say which equation is always there, what the shortest one tells, and what is left when the dimension is not finite.
:::

:::ours
**Our answer.** On a space of dimension $n$ each vector must repeat itself: after at most $n$ steps nothing new comes. Hence every operator satisfies an equation. One of degree $n$ can be read off its table, by adding over sets of loops, and it holds because loops can be cut out of walks and put in again.

All equations of an operator are multiples of the shortest one. The shortest one has as its roots in the field exactly the numbers by which the operator can multiply a vector. If it is a product of different linear factors, the space falls apart into the parts where this happens, and the operator itself supplies the tools for it. From twice as many numbers as the rule is long one can find it by listening.

Some equations hold for all operators on a space of dimension $n$ together. The sum over all orders of $2n$ of them, with signs, is always zero, and with one operator less it is not.

In infinite dimension there need not be an equation, even if every vector has one. If the lengths of these are bounded, there is one for all. And sometimes something else takes the place of the bound: for smooth functions it is the line, which has no holes.
:::

:::found
- Walks in a finite net are counted by a rule, and one can read it off the loops
- $2n$ numbers betray a rule of length at most $n$
- Cayley and Hamilton's theorem and Newton's formulas, by one exchange
- The tools that cut a space apart, from an equation with different roots
- The signed sum over all orders, and why it vanishes for $2n$ tables with $n$ rows
- When an equation for each vector gives one for all
:::
