title: Fair turns
question: How much does the order matter?
design: nilpotent
needs: groups, orders of elements, normal subgroups and quotients; polynomials; proofs by induction
colour: #3d4a99
form: chapters

# Who goes first?
@ What does the order of turns leave behind?

Two people share eight things. They take turns, and each time the one whose turn it is takes the best thing that is still there. The things are worth $8, 7, 6, 5, 4, 3, 2, 1$.

If they simply alternate, the one who begins gets $8 + 6 + 4 + 2 = 20$, and the other one $16$. The first is ahead in each of the four rounds. There are better ways to take turns.

:::piece share
:::

*Press a turn to give it to the other person. Let each have four turns, and make the two sums equal. There are several ways. Then change the prices to the squares $64, 49, 36, \dots, 1$, and try to be fair for both lists with one and the same order.*

For four things worth $4, 3, 2, 1$ the order $a\,b\,b\,a$ is fair, since $4 + 1 = 3 + 2$. And it does not matter how much the things are worth exactly, as long as the prices fall evenly.

:::try even
Let there be $n$ turns, as many for $a$ as for $b$. The thing at the turn $i$ is worth $s - di$, with fixed numbers $s$ and $d \ne 0$. Show that the order is fair exactly if the numbers of the turns of $a$ have the same sum as those of $b$. So one order that is fair for one such list is fair for all of them.
+++ Ours
Let $a$ have $m$ turns, and let their numbers have the sum $A$. Then $a$ gets $ms - dA$. In the same way $b$ gets $ms - dB$. As $d \ne 0$, the two are equal exactly if $A = B$. In this condition $s$ and $d$ no longer occur.
:::

So, with equally many turns, being fair for evenly falling prices is a property of the order alone. It can be seen without any prices. Write the order as a word in the letters $a$ and $b$, and count the **pairs**: how often does an $a$ stand somewhere before a $b$? The two letters need not be neighbours. In $a\,b\,b\,a$ there are $2$ such pairs, and there are also $2$ pairs in which a $b$ stands before an $a$.

:::try pairs
A word has $p$ letters $a$ and $q$ letters $b$. Show that the numbers of the places of the $a$ have the sum
$$\frac{p(p+1)}2 + (\text{the number of pairs with } b \text{ before } a) .$$
What does "fair" mean for the pairs, if $p = q$?
+++ A hint
How many letters stand before the third $a$?
+++ Ours
The place of a letter is $1$ plus the number of letters before it. Before the $k$th $a$ there stand $k - 1$ letters $a$ and some letters $b$. So its place is $k$ plus the number of $b$ before it. The sum over all $a$ is $1 + 2 + \dots + p$ plus the number of pairs with $b$ before $a$.

For the letters $b$ the same holds, with the pairs in which $a$ stands before $b$. If $p = q$, the first parts are equal. So the order is fair exactly if there are as many pairs "$a$ before $b$" as pairs "$b$ before $a$".
:::

Each two letters $a$ and $b$ form a pair of one kind or the other. So together there are $pq$ pairs. For eight turns this is $16$, and a fair order has $8$ of each kind.

Now somebody looks at a word and tells you only how many $a$ it has and how many $b$. All that the order did is lost. If they tell you the number of pairs as well, a bit of the order is there again. How much?

:::answer 0
**How much does the order matter?** Two people do the same things in different orders. What would you count, if you wanted to measure how different the two orders are?
:::

:::found
If one counts only letters, the order is invisible. The number of pairs "$a$ before $b$" is the first thing that sees it. If both have equally many turns, an order is fair for evenly falling prices exactly if the two kinds of pairs balance.
:::

# Two swaps at once
@ What can one still change if the pairs are counted?

Exchange two neighbours in a word: $a\,b$ becomes $b\,a$. One pair "$a$ before $b$" is lost, and all others stay. So a single exchange is always noticed. But two exchanges can cancel each other: make $a\,b$ to $b\,a$ in one place and $b\,a$ to $a\,b$ in another. The numbers of letters and of pairs are the same as before.

:::piece swaps
:::

*Press the arrow between two neighbouring letters to exchange them. Reach the lower word. Each exchange costs or brings one pair, and the balance may never be more than one away from the beginning.*

Can one reach *every* word with the same numbers in this way? One would expect some word with the right numbers to lie out of reach.

:::law Three numbers
Let two words in $a$ and $b$ have the same number of $a$, the same number of $b$ and the same number of pairs "$a$ before $b$". Then one gets from one to the other by steps of the following kind: a neighbouring $a\,b$ becomes $b\,a$, and then a neighbouring $b\,a$ becomes $a\,b$, or the other way round.
:::

:::try list
Describe a word by a list: for each $b$, from left to right, write down how many $a$ stand before it. Which lists occur? What does an exchange of neighbours do to the list, and where in the list is the number of pairs?
+++ Ours
If the word has $p$ letters $a$ and $q$ letters $b$, the list has $q$ entries, they lie between $0$ and $p$, and they never fall from left to right. Each such list belongs to exactly one word.

If $a\,b$ becomes $b\,a$, one $a$ fewer stands before this $b$: an entry is lowered by one. If $b\,a$ becomes $a\,b$, an entry is raised by one. Each entry may be changed in this way as long as the list still never falls and stays between $0$ and $p$.

The number of pairs is the sum of the entries.
:::

:::try swaps
Prove the law. The numbers $p$, $q$ and the sum of the list are given.
+++ A hint
Take from the poor and give to the rich: lower a small entry and raise a large one. When does this come to an end?
+++ Another hint
Take the first entry that is not $0$ and the last entry that is not $p$.
+++ Ours
Let $n_i$ be the first entry that is not $0$, and $n_j$ the last one that is not $p$. If $i < j$, lower $n_i$ by one and raise $n_j$ by one. This is allowed: before $n_i$ there are only zeros, and after $n_j$ only entries $p$. It is one step of the law.

The sum stays the same, and the sum of the squares grows, since $(x - 1)^2 + (y + 1)^2 > x^2 + y^2$ for $x \le y$. There are only finitely many lists, so after some steps there is no such $i < j$ any more. Then the list is $0, \dots, 0, r, p, \dots, p$ with at most one entry $r$ that is neither $0$ nor $p$. There is only one list of this kind with $q$ entries and the given sum.

So both words can be carried to the same word. Each step can be undone by a step of the same kind. So one gets from the first word to the last one, and from there back to the second.
:::

## How much is forgotten

There are $2^n$ words of length $n$. How many different triples of numbers do they have?

:::try triples
Show that a word with $p$ letters $a$ and $q$ letters $b$ can have each number of pairs from $0$ to $pq$. Find the number of triples for the words of length $n$. How many are there for $n = 8$?
+++ A hint
For the sum use $\binom{n+1}3 = \sum_{p} p(n - p)$, or add up by hand for $n = 8$.
+++ Ours
From $b \dots b\,a \dots a$ with $0$ pairs one gets to $a \dots a\,b \dots b$ with $pq$ pairs by exchanges of neighbours, each of which brings one pair. So each number in between occurs, and there are $pq + 1$. The sum over all $p$ from $0$ to $n$, with $q = n - p$, is
$$\sum_{p=0}^n \bigl(p(n - p) + 1\bigr) = \binom{n+1}3 + n + 1 .$$
For $n = 8$ this is $84 + 9 = 93$. There are $256$ words.
:::

For long words the triples are a vanishing part. $\binom{n+1}3 + n + 1$ grows like $\frac{n^3}6$, and $2^n$ leaves every power of $n$ behind. So the three numbers forget nearly everything about the order.

:::found
Words with the same three numbers are connected by double exchanges. So counting pairs sees each single exchange of two different neighbours, but no double one that is balanced.
:::

# Longer pieces
@ Which orders are alike, however closely one looks?

With the squares as prices $a\,b\,b\,a\,a\,b\,b\,a$ is no longer fair. The pairs balance, but something else does not.

Instead of pairs, count longer **pieces**. The piece $a\,b\,b$ occurs in a word as often as one can choose an $a$, a later $b$ and a still later $b$. Letters may be left out in between. In $a\,b\,b\,a$ the piece $a\,b\,b$ occurs once, and in $b\,a\,a\,b$ it does not occur. So here are two words that agree in all pieces with one and with two letters, but not in all pieces with three.

:::piece ledger
:::

*Press a letter to change it. The table counts every piece with one, two or three letters in both words. The line above it also looks at pieces with four letters. Find two different words with four letters whose pieces with one and two letters agree. Then look for two words that also agree in all pieces with three letters. For this you need more letters.*

Let us say that two words **agree up to length $k$** if each piece with at most $k$ letters occurs equally often in both.

## All counts in one expression

There is a neat way to carry all these numbers at once. Replace each $a$ of the word by $1 + a$ and each $b$ by $1 + b$, and multiply out, but *do not change the order of the letters*. So $ab$ and $ba$ are two different products. For example
$$(1 + a)(1 + b)(1 + b) = 1 + a + 2b + 2ab + bb + abb .$$

:::try expression
Why does the number before each product of letters say how often this piece occurs in the word?
+++ Ours
Multiplying out means that one chooses either the $1$ or the letter from each factor. Those from which the letter is taken form a piece of the word, in the right order. So each way in which the piece $abb$ occurs in the word gives the product $abb$ once.
:::

Let us write $[w]$ for this expression. If one writes the word $v$ behind the word $u$, the expressions are multiplied: $[uv] = [u] \cdot [v]$. This is all that we need.

:::try inside
Let $u$ and $v$ agree up to length $k$. Show that $x\,u\,y$ and $x\,v\,y$ agree up to length $k$, whatever words one puts for $x$ and $y$.
+++ Ours
The difference $[u] - [v]$ contains only products with more than $k$ letters. Then this is also true for $[xuy] - [xvy] = [x]\bigl([u] - [v]\bigr)[y]$, since multiplying does not make any product shorter.
:::

## Taking turns at taking turns

In the order $a\,b$ the first person has an advantage. To balance it, one takes $b\,a$ next. This gives $a\,b\,b\,a$. Has the first person still a small advantage? Then let the roles be exchanged once more in the next four turns: $a\,b\,b\,a\;b\,a\,a\,b$. And so on. So we take turns at taking turns.

Let $U_0 = a$ and $V_0 = b$, and
$$U_{k+1} = U_kV_k, \qquad V_{k+1} = V_kU_k .$$
Then $U_1 = a\,b$, $U_2 = a\,b\,b\,a$, $U_3 = a\,b\,b\,a\,b\,a\,a\,b$. The word $V_k$ is always $U_k$ with the letters exchanged.

:::try rounds
Show that $U_k$ and $V_k$ agree up to length $k$.
+++ A hint
Let $D = [U_k] - [V_k]$. Express $[U_k][V_k] - [V_k][U_k]$ with the help of $D$ and $[V_k]$ alone.
+++ Another hint
Each expression $[w]$ begins with $1$.
+++ Ours
For $k = 0$ there is only the empty piece, and it occurs once in each word. Suppose that $U_k$ and $V_k$ agree up to length $k$. Write $V$ for $[V_k]$, and $[U_k] = V + D$. In $D$ there are only products with at least $k + 1$ letters. Now
$$(V + D)V - V(V + D) = DV - VD = D(V - 1) - (V - 1)D .$$
In $V - 1$ each product has at least one letter. So on the right each has at least $k + 2$. This says that $U_{k+1}$ and $V_{k+1}$ agree up to length $k + 1$.
:::

The two products $V \cdot V$ cancel, and so does the $1$ in $V$. *Each round makes the difference one letter longer.* And there it can be seen, for they do not agree any further.

:::try exact
Show that for $k \ge 1$ the piece $a\,b\,b \cdots b$ with $k$ letters $b$ does not occur equally often in $U_k$ and $V_k$.
+++ A hint
Look at the formula $D(V - 1) - (V - 1)D$. Can the second part contain a product $abb \cdots b$? It would need a product with only the letter $b$ in $D$.
+++ Ours
For $k = 1$ the piece $ab$ occurs once in $ab$ and not in $ba$. Let $k \ge 1$, let $c_k$ be the number before $ab^k$ in $D = [U_k] - [V_k]$, and suppose $c_k \ne 0$.

For $k \ge 1$ both words have the same number $2^{k-1}$ of letters $b$. So pieces that consist only of $b$ occur equally often, and $D$ contains no product of letters $b$ alone. So in $(V - 1)D$ the product $ab^{k+1}$ does not occur: its last factor would have to be made of letters $b$ alone, since the first factor has at least the letter $a$.

In $D(V - 1)$ it arises only as $ab^k \cdot b$, for in $D$ all products have at least $k + 1$ letters. So $c_{k+1} = c_k \cdot 2^{k-1}$, and this is not $0$.
:::

:::law Fair for many prices
Let $k \ge 1$, let $2^k$ things be shared in the order $U_k$, and let the thing at the turn $i$ be worth $P(i)$, with a polynomial $P$ of degree at most $k - 1$. Then both get the same.
:::

For $k = 3$ the prices may be squares. The turns of $a$ are $1, 4, 6, 7$ and those of $b$ are $2, 3, 5, 8$, and
$$1 + 16 + 36 + 49 = 102 = 4 + 9 + 25 + 64 .$$

:::try prices
Prove the law.
+++ A hint
How many pieces with $j + 1$ letters end in a given $a$ at the place $i$?
+++ Another hint
Each polynomial of degree at most $k - 1$ is a sum of numbers times $\binom{x-1}0, \binom{x-1}1, \dots, \binom{x-1}{k-1}$.
+++ Ours
Before the place $i$ there are $i - 1$ letters. So $\binom{i-1}j$ pieces with $j + 1$ letters end there. Add this up over all places $i$ at which $U_k$ has an $a$. The sum is the number of all pieces of $U_k$ with $j + 1$ letters that end in $a$. For $j \le k - 1$ these are as many in $V_k$. But in $V_k$ the letter $a$ stands where $U_k$ has a $b$. So
$$\sum_{i \text{ with } a} \binom{i-1}j = \sum_{i \text{ with } b} \binom{i-1}j \qquad (0 \le j \le k - 1) .$$
The polynomial $\binom{x-1}j$ has the degree $j$. So one can write each $P$ of degree at most $k - 1$ as a sum of multiples of these. One begins with the highest power and takes away the right multiple each time.
:::

Eugène Prouhet studied this division of the positive integers in $1851$. The endless word $a\,b\,b\,a\,b\,a\,a\,b\dots$ itself was written down by Axel Thue in $1906$, who studied words for their own sake, and again by Marston Morse in $1921$, in geometry. [It is called after the last two](https://en.wikipedia.org/wiki/Thue%E2%80%93Morse_sequence). [In it no word with at least one letter stands three times in a row](A:top.symbolic.thue-morse).

Are these the shortest pairs of *different* words that agree? For lengths up to $1$ and $2$ they are: $a\,b$ with $b\,a$, and $a\,b\,b\,a$ with $b\,a\,a\,b$. For $3$ one letter can be saved. A search through all words finds $a\,b\,b\,a\,a\,a\,b$ and $b\,a\,a\,a\,b\,b\,a$ with seven letters. For $4$ twelve letters are enough, instead of sixteen.

:::answer 1
**How much does the order matter?** You now have a whole row of measuring instruments, for pieces with one letter, with two, with three and so on. What do they measure, and what do they need in order to see it?
:::

:::found
All pieces of a word can be counted by one product. Taking turns at taking turns hides the order one step further in each round: after $k$ rounds one has to look at pieces with $k + 1$ letters.
:::

# Keys that act
@ When does the order make no difference in the end?

Words are not all that one can put in order. Think of a machine with keys. Each key does something, and what it does can be undone. If one presses several keys in a row, this is an action too. All these actions form a group. Here $xy$ means *first $x$, then $y$*.

In one machine the order of the keys never matters. In another it matters a little, and in a third one it matters for ever. We can measure this with turns.

Take two elements $x$ and $y$ of a group $G$. Between two turns something else may happen. So let $z_1, z_2, z_3, \dots$ be further elements, and
$$\begin{aligned} U_0 &= x, & V_0 &= y, \\ U_{k+1} &= U_k\,z_{k+1}\,V_k, & V_{k+1} &= V_k\,z_{k+1}\,U_k . \end{aligned}$$
So $U_1 = x\,z_1\,y$ and $V_1 = y\,z_1\,x$. Then $U_2 = x\,z_1\,y\;z_2\;y\,z_1\,x$. Whoever began the first half does not begin the second one.

:::piece keys
:::

The first picture shows the polygon at rest. The others show where the two marked corners go. A filled polygon has been turned over.

*Choose a group, then $x$, $y$ and what happens in between. The rows show $U_k$ and $V_k$ as motions of the polygon. Keep the two sides different for as long as you can. In which of these groups can you do this for ever, if you choose well?*

For example, take the square, with a reflection $s$ for $x$ and a quarter turn $r$ for $y$, and let nothing happen in between (press the first picture). Then $U_1 = s\,r$ and $V_1 = r\,s$. These are two different reflections. But $U_2 = s\,r\,r\,s$ and $V_2 = r\,s\,s\,r$ are both the half turn $r^2$. After two rounds the two sides are equal, and then they stay equal: if $U = V$, then also $U\,z\,V = V\,z\,U$.

:::law The number of rounds
For a group $G$ let $k$ be the smallest number such that $U_k = V_k$ for all $x, y, z_1, \dots, z_k$ in $G$, if there is one. It is called the **class** of $G$, and $G$ is called **nilpotent**. If there is no such number, $G$ is not nilpotent.
:::

Class $0$ means $x = y$ for all $x$ and $y$: there is only one element. Class at most $1$ means $x\,z\,y = y\,z\,x$ for all. With $z = e$ this gives $xy = yx$, and if all elements commute, it is true. *So the commutative groups are those in which one round is enough.*

Usually the class is defined with the help of commutators or centres. We shall get there. That one can say it like this, without undoing anything, was found by Anatoly Mal'cev, and independently by Bernhard Neumann and Tekla Taylor.

## One round costs one centre

The **centre** $Z(G)$ consists of the elements that commute with all others. It is a normal subgroup.

:::try down
Suppose that $U_{k+1} = V_{k+1}$ holds for all choices in $G$. Show that $U_kV_k^{-1}$ always lies in the centre.
+++ A hint
You may choose $z_{k+1}$ after $U_k$ and $V_k$ are known.
+++ Another hint
Let $g$ be any element, and choose $z_{k+1} = V_k^{-1}g$.
+++ Ours
Write $U = U_k$ and $V = V_k$. By assumption $U\,z\,V = V\,z\,U$ for each $z$. With $z = V^{-1}g$ this says
$$U\,V^{-1}\,g\,V = g\,U .$$
Multiply by $V^{-1}$ on the right: $UV^{-1} \cdot g = g \cdot UV^{-1}$. As $g$ was any element, $UV^{-1}$ lies in the centre.
:::

:::try up
Now the other way round. Suppose that $U_kV_k^{-1}$ lies in the centre for all choices. Show that $U_{k+1} = V_{k+1}$ for all choices.
+++ Ours
Let $U_k = c\,V_k$ with $c$ in the centre. Then
$$U_k\,z\,V_k = c\,V_k\,z\,V_k = V_k\,z\,c\,V_k = V_k\,z\,U_k ,$$
because $c$ may be moved to any place.
:::

"$U_kV_k^{-1}$ always lies in the centre" says that $U_k$ and $V_k$ are always equal in the quotient $G/Z(G)$. So we have a law with which one can calculate.

:::law One centre for each round
Let $G$ be a group with more than one element. $G$ is nilpotent of class $k + 1$ exactly if $G/Z(G)$ is nilpotent of class $k$.
:::

:::try polygons
Let $D_n$ be the group of the $2n$ symmetries of a regular polygon with $n \ge 3$ corners. Its centre has only the element $e$ if $n$ is odd, and $e$ and the half turn if $n$ is even. What is the class of $D_4$, of $D_8$ and of $D_{16}$? What about $D_3$ and $D_{12}$?
+++ A hint
If $n$ is even and one no longer distinguishes a motion from the same motion followed by a half turn, what is left of the $n$ corners?
+++ Ours
Let $n$ be even, and let $r$ be the smallest turn. In the quotient $r^{n/2}$ becomes $e$. What is left is a group with $n$ elements, with a turn of order $\frac n2$ and with reflections that invert it. For $n \ge 6$ this is $D_{n/2}$. For $n = 4$ it is a group with four elements that all have the square $e$. It is commutative.

So $D_4$ has class $2$, $D_8$ class $3$, and $D_{16}$ class $4$. In general a polygon with $2^m$ corners, $m \ge 2$, has class $m$.

The centre of $D_3$ is $\{e\}$. So $D_3/Z(D_3)$ is $D_3$ again. If $D_3$ had class $k + 1$, it would also have class $k$. This cannot be. So $D_3$ is not nilpotent. For $D_{12}$ one gets to $D_6$, then to $D_3$, and there one is stuck.
:::

With the triangle and with the hexagon the two sides can stay different for ever. For the triangle this is easy to see now. As long as $U \ne V$, the element $UV^{-1}$ is not in the centre $\{e\}$. So there is a $g$ that does not commute with it, and $z = V^{-1}g$ keeps the two sides different in the next round. The group of the hexagon contains a copy of the group of the triangle: a turn by $120°$ and a reflection generate it. So one can do the same there.

## What is different when the order is different

In the last tasks the element $UV^{-1}$ said how much $U$ differs from $V$. For $xy$ and $yx$ this is
$$[x, y] = x\,y\,(y\,x)^{-1} = x\,y\,x^{-1}y^{-1} ,$$
the **commutator** of $x$ and $y$. It is $e$ exactly if $x$ and $y$ commute. Now one can go on and ask whether this difference commutes with a third element, and form $[[x, y], z]$, and so on.

:::try commutators
Let $k \ge 0$. Show that these two sentences say the same about a group $G$:

(a) $U_k = V_k$ for all choices.

(b) $[\dots[[x, g_1], g_2], \dots, g_k] = e$ for all $x, g_1, \dots, g_k$ in $G$.
+++ A hint
What does (b) say about $k = 0$? How does one get from $k + 1$ to $k$?
+++ Another hint
Let $t = [\dots[x, g_1], \dots, g_k]$. When is $[t, g] = e$ for all $g$?
+++ Ours
For $k = 0$ sentence (a) is $x = y$ for all $x, y$, and (b) is $x = e$ for all $x$. Both say that $G$ has only one element.

Now go from $k$ to $k + 1$. Sentence (b) for $k + 1$ says that each nested commutator $t$ with $k$ rounds commutes with all $g$. So $t$ lies in the centre. This means that (b) holds for $k$ in the group $G/Z(G)$. For (a) we have just seen the same: (a) for $k + 1$ in $G$ is (a) for $k$ in $G/Z(G)$. If (a) and (b) say the same for $k$ in every group, then also for $k + 1$ in every group.
:::

So the class counts three things at once: rounds of turns, centres that one has to divide out one after the other, and commutators in one another. [How far the subgroups on these ways differ although the numbers agree](R:dev.grp.nilpotent.two-series.eight-lamps) is a question of its own.

:::found
Where the letters are actions, one can ask whether the two orders do the same. If some number of rounds always makes the two sides equal, whatever one begins with and whatever happens in between, then the least such number is the class. Each round costs one centre.
:::

# When things can be undone
@ Is there an order that no counting can see?

In a group each action can be undone. So let us also allow undoing in our words. Write $a^{-1}$ for "undo $a$". A word such as $a\,b\,b^{-1}a$ may be shortened to $a\,a$. A word is **reduced** if nowhere a letter stands beside its own inverse.

With what should we replace $a^{-1}$, if $a$ is replaced by $1 + a$? The product of both must be $1$. This can be done, if one allows a sum that does not end:
$$(1 + a)(1 - a + aa - aaa + \cdots) = 1 .$$
For each product of letters only finitely many terms have to be added up. So one can calculate with such sums without asking whether they converge.

Now each word has its expression again, and a word and its shortened form have the same one. For the word $a\,b\,a^{-1}b^{-1}$ all letters cancel in the count: $a$ occurs once and is undone once. The expression begins with
$$1 + ab - ba + \cdots .$$

The **depth** of a word is the smallest number of letters in a product, other than $1$, that occurs in its expression. So $a$ has the depth $1$, and $a\,b\,a^{-1}b^{-1}$ has the depth $2$. If the expression is only $1$, as for the empty word, we say that the depth is infinite. Then it is at least every number. The deeper a word lies, the longer the pieces one has to look at to see that it is there at all.

:::piece undo
:::

*Build a word from $a$, $b$ and their inverses. The lines show its depth and all products of this length. Find a word of depth $2$, and then one of depth $3$ that is as short as possible.*

:::try add
Let $u$ have at least the depth $i$, and $v$ at least the depth $j$. Show that $u\,v\,u^{-1}v^{-1}$ has at least the depth $i + j$.
+++ A hint
Write $[u] = 1 + P$ and $[v] = 1 + Q$, and look at $[uv] - [vu]$.
+++ Ours
$(1 + P)(1 + Q) - (1 + Q)(1 + P) = PQ - QP$, and here each product has at least $i + j$ letters. Now
$$[u\,v\,u^{-1}v^{-1}] - 1 = \bigl([uv] - [vu]\bigr) \cdot [vu]^{-1} ,$$
and multiplying does not make any product shorter.
:::

So commutators lie deep, and nested commutators still deeper. For example, $[[a, b], a]$ has at least the depth $3$. It has ten letters. Taking turns does it with eight. For $U_2 = a\,b\,b\,a$ and $V_2 = b\,a\,a\,b$ agree up to length $2$. So if one does $U_2$ and then undoes $V_2$, the depth is at least $3$:
$$a\,b\,b\,a\;b^{-1}a^{-1}a^{-1}b^{-1} .$$

Can a word lie so deep that no counting reaches it?

:::law Nothing stays hidden
Each reduced word with at least one letter has a finite depth. If it consists of $r$ blocks, that is, if it is $x_1^{e_1}x_2^{e_2} \cdots x_r^{e_r}$ with exponents $e_i \ne 0$ and neighbouring letters $x_i \ne x_{i+1}$, then its depth is at most $r$.
:::

:::try magnus
Prove this. Look at the product $x_1x_2 \cdots x_r$.
+++ A hint
How does the expression of a block $a^e$ begin, for positive and for negative $e$?
+++ Another hint
Neighbouring letters of $x_1x_2 \cdots x_r$ are different. How many letters can one block contribute?
+++ Ours
The expression of $a^e$ is $1 + e\,a + \cdots$, also for negative $e$, and after that there are only higher powers of $a$. For a positive $e$ this is seen by multiplying out. For a negative one, $(1 + a)^{-1} = 1 - a + \cdots$, and one multiplies this by itself $|e|$ times.

To get the product $x_1 \cdots x_r$, one chooses a power of its letter from each block. No two neighbouring letters of the product are equal. So each block contributes at most one letter. There are $r$ blocks and $r$ letters. So each block contributes exactly one, and the number before the product is $e_1e_2 \cdots e_r$. It is not $0$.
:::

Wilhelm Magnus had this idea, to replace each letter by $1$ plus the letter, in $1935$.

## Pictures that fall

A picture hangs on a cord around several nails. If one reads "once around the first nail" as $a$, "once around the second" as $b$, then the way of the cord is a word. [With $a\,b\,a^{-1}b^{-1}$ the picture falls as soon as one of the two nails is taken out](R:dev.top.turns.two-nails.picture-on-two-nails), no matter which one. For if one leaves out all $a$, the word can be shortened to nothing.

:::try nails
Let a word in $n$ letters and their inverses have this property: if one leaves out any one of the letters together with its inverse everywhere, then the rest can be shortened to nothing. Show that the depth of the word is at least $n$.
+++ A hint
Leaving out the letter $a$ means putting $a = 0$ in the expression.
+++ Ours
If one leaves out the letter $a$ in the word, then in the expression $1 + a$ becomes $1$. So one gets the new expression by striking out all products that contain $a$. By assumption what is left is $1$. So each product in the expression, except $1$, contains the letter $a$.

This holds for each of the $n$ letters. So each product except $1$ contains all of them, and has at least $n$ letters.
:::

So such a puzzle can only be solved with words that lie deep. How long must a deep word be? Take only two letters $a$ and $b$ again, whatever the number of nails. The empty word lies infinitely deep, so leave it out, and look only at reduced words. A search through all short ones gives the following. The shortest reduced words with at least one letter and with depth at least $1, 2, 3, 4$ have
$$1, \quad 4, \quad 8, \quad 14$$
letters. For the depth $3$ the word with its two rounds of turns is one of the shortest. For the depth $4$ three rounds would need $16$ letters, and one can do better.

:::try unseen
It is even enough to count *modulo $2$*. Show that for each reduced word that is not empty there is a product with at least one letter before which there stands an odd number.
+++ A hint
Modulo $2$ one has $(1 + a)^2 = 1 + a^2$, and then $(1 + a)^4 = 1 + a^4$.
+++ Another hint
Write each exponent as $e = 2^s m$ with an odd $m$. How does $(1 + a)^e$ begin modulo $2$?
+++ Ours
In this task all numbers are taken modulo $2$. Then $(1 + a)^{2^s} = 1 + a^{2^s}$. So for $e = 2^sm$ with an odd $m$, which may be negative,
$$(1 + a)^e = (1 + a^{2^s})^m = 1 + a^{2^s} + \cdots ,$$
and after that there are only higher powers of $a$.

Let the $i$th block give the power $x_i^{q_i}$ in this way, and look at the product $x_1^{q_1}x_2^{q_2} \cdots x_r^{q_r}$. It consists of $r$ blocks, and a block of the word can contribute to only one of them. So the $i$th block of the word has to make the $i$th block of the product. It does this in one way, with the number $1$. So $1$ stands before this product.
:::

:::found
Undoing is allowed now, and still each word that cannot be shortened to nothing can be seen, if one looks at long enough pieces. Commutators lie deep, and each round of nesting adds to the depth.
:::

# One prime at a time
@ What happens if there are only finitely many actions?

In a finite group each key can only be pressed a certain number of times before one is back at the beginning. Counting pieces knows nothing of this so far: if one presses $a$ a hundred times, the number before $a$ is $100$, and it becomes larger and larger. In order that something comes back, one has to count on a clock.

Let $p$ be a prime number. Count modulo $p$, and only pieces with at most $k$ letters. After how many presses of $a$ does everything look as if nothing had happened?

:::piece clock
:::

*The number of pieces $aa \cdots a$ with $j$ letters in $n$ presses is $\binom nj$. Choose the prime and the length $k$. Then find the smallest $n \ge 1$ for which all counts for $j = 1, \dots, k$ are $0$. Can you make a rule?*

:::try power
Let $p^m > k$. Show that after $p^m$ presses nothing can be seen. Show more: if $w$ is *any* word, then $w$ written $p^m$ times in a row cannot be seen.
+++ A hint
Write $[w] = 1 + P$. The two summands commute with each other.
+++ Another hint
Which of the numbers $\binom pi$ are divisible by $p$?
+++ Ours
Let $[w] = 1 + P$, where each product in $P$ has at least one letter. As $1$ commutes with $P$, one may use the binomial theorem:
$$(1 + P)^p = 1 + \binom p1P + \binom p2P^2 + \dots + P^p = 1 + P^p \quad \text{modulo } p .$$
For $\binom pi$ with $0 < i < p$ is divisible by $p$. If one does this $m$ times, one gets $(1 + P)^{p^m} = 1 + P^{p^m}$. In $P^{p^m}$ each product has at least $p^m > k$ letters. So it is not looked at.
:::

For the presses of $a$ this gives the rule. Write $n = p^s t$, where $p$ does not divide $t$. Modulo $p$ one has
$$(1 + a)^n = (1 + a^{p^s})^t = 1 + t\,a^{p^s} + \cdots ,$$
and $t$ is not $0$ modulo $p$. So the first piece that can be seen after $n$ presses has $p^s$ letters. Nothing is seen up to the length $k$ exactly if $p^s > k$. *So the smallest $n$ is the smallest power of $p$ that is larger than $k$.*

So if one counts modulo $p$ and up to the length $k$, the expressions of all words in $a$ and $b$ form a finite group, and in it each element has a power of $p$ as its order. [Then the number of its elements is a power of $p$, too](A:grp.actions.cauchy). It is nilpotent, since $U_k$ and $V_k$ always agree in it.

:::try spacers
Check the last sentence. Why does it not matter that something happens between the turns?
+++ A hint
Repeat the calculation with $D$, now for $U\,z\,V - V\,z\,U$.
+++ Ours
Let $V$, $z$ and $V + D$ be expressions that begin with $1$, and let each product in $D$ have at least $k + 1$ letters. Then
$$(V + D)\,z\,V - V\,z\,(V + D) = D\,zV - Vz\,D = D(zV - 1) - (Vz - 1)D .$$
In $zV - 1$ and in $Vz - 1$ each product has at least one letter. So on the right each has at least $k + 2$. So after $k$ rounds, beginning with any two elements, only products with at least $k + 1$ letters can be different. These are not looked at.
:::

## Counting and acting are the same measure

We have measured the order in two ways: in words by the length up to which they agree, and in groups by the number of rounds. The clocks connect the two.

:::try bridge
Two words $u$ and $v$ in the letters $a$ and $b$, without inverses, are given. Suppose that in each nilpotent group of class at most $k$ they give the same element, whatever elements one puts for $a$ and $b$. Show that $u$ and $v$ agree up to length $k$.
+++ A hint
You may choose the group. Which groups of class at most $k$ do you know in which one can read off the counts?
+++ Ours
Take a prime $p$ and the group of the expressions modulo $p$ up to the length $k$. By the last task its class is at most $k$. Put $1 + a$ and $1 + b$ for the letters. Then $u$ and $v$ give $[u]$ and $[v]$, without the products that are too long. As these are equal, each piece with at most $k$ letters occurs equally often in both words, modulo $p$.

This holds for each prime $p$. Take one that is larger than all the counts. Then the counts themselves are equal.
:::

So whoever can only try groups of class at most $k$ sees at least as much as somebody who counts pieces with at most $k$ letters. In fact they see exactly as much: words that agree up to length $k$ give the same element in each group of class at most $k$. For $k = 2$ this follows from the double exchanges. In a group of class at most $2$ one has $ab = ba \cdot c$ with a $c$ in the centre. So a step that makes $a\,b$ to $b\,a$ in one place and $b\,a$ to $a\,b$ in another takes away a factor $c$ and brings it back. For larger $k$ it is [a theorem of Wilhelm Magnus and Ernst Witt](https://arxiv.org/abs/1805.10894).

*One more letter in the pieces is one more round of turns.*

Back to a single clock. In the groups that it gives, the order of each element is a power of $p$. Is this an accident of our counting?

## Two primes do not disturb each other

:::law Coprime orders
Let $G$ be a nilpotent group, and let $x$ and $y$ be elements with finite orders $m$ and $n$ that have no common prime factor. Then $xy = yx$.
:::

:::try coprime
Prove this by induction on the class.
+++ A hint
In $G/Z(G)$ the claim is already known. What does this say about $t = [x, y]$?
+++ Another hint
$xyx^{-1} = t\,y$ with $t$ in the centre. Conjugate by $x$ once more, and go on until $x$ has been used $m$ times.
+++ Ours
If the class is $0$ or $1$, all elements commute. Let the class be larger. In $G/Z(G)$ the orders of the images of $x$ and $y$ divide $m$ and $n$. So the images commute, as this group has a smaller class. So $t = xyx^{-1}y^{-1}$ lies in the centre of $G$, and $xyx^{-1} = ty$.

Conjugate again: $x^2yx^{-2} = x\,(ty)\,x^{-1} = t \cdot ty = t^2y$. After $m$ times one has $y = x^myx^{-m} = t^my$. So $t^m = e$. In the same way $yxy^{-1} = t^{-1}x$, and after $n$ times $t^{-n} = e$. The order of $t$ divides $m$ and $n$. So it is $1$, and $x$ and $y$ commute.
:::

For *finite* groups this is not only a consequence but a test. [If in a finite group any two elements commute whose orders have no common prime factor, then the group is nilpotent](A:grp.nilpotent.finite-characterisation). It is then a direct product of groups, one for each prime, whose numbers of elements are powers of these primes. And [each group with $p^n$ elements is nilpotent](A:grp.nilpotent.p-groups-nilpotent). [How one gets around in this circle](R:dev.grp.nilpotent.finite.orders-that-multiply) can be read elsewhere.

So for a finite group it is enough to try pairs. In the group of the triangle one takes a turn of order $3$ and a reflection of order $2$. They do not commute. So no number of rounds is enough for all choices. If one chooses well what happens in between, the two sides stay different for ever.

:::try hours
Which of the groups $D_n$ with $n \ge 3$ are nilpotent? Use only the law on coprime orders and the class of the polygons with $2^m$ corners.
+++ Ours
If $n = 2^m$, the class is $m$. If $n$ has an odd prime factor $q$, there is a turn $t$ of order $q$. A reflection $s$ has the order $2$, and $sts^{-1} = t^{-1} \ne t$. So $s$ and $t$ do not commute, although $2$ and $q$ have no common prime factor. So $D_n$ is nilpotent exactly if $n$ is a power of $2$.
:::

## How many pairs?

There is another way to say that a finite group is near to commuting. Choose $x$ and $y$ at random. How likely is $xy = yx$? For the symmetries of the square it is $\frac58$, for those of the triangle $\frac12$. This number can come close to $0$. But at the other end something strange happens: *between $\frac58$ and $1$ it has no value at all*, [and above $\frac12$ only a thin row of values, all of them for groups of class at most $2$](R:dev.grp.nilpotent.commuting.more-than-half).

:::try eighths
Prove the first part: if $G$ is finite and not commutative, then at most $\frac58$ of all pairs commute.
+++ A hint
The elements that commute with $x$ form a subgroup. How large can it be if $x$ is not in the centre? And how large can the centre be?
+++ Another hint
If $G/Z(G)$ consisted of the powers of one element, $G$ would be commutative. Which numbers of cosets does this exclude?
+++ Ours
If $x$ is not in the centre, the elements that commute with $x$ form a subgroup that is not all of $G$. So they are at most half of $G$.

The centre has at least four cosets. For if $G/Z(G)$ has one, two or three elements, it consists of the powers of one coset $gZ(G)$. Then each element is $g^iz$ with $z$ in the centre, and any two such elements commute. But $G$ is not commutative.

So at most a quarter of all $x$ commute with everything, and each other one with at most half. This gives at most $\frac14 \cdot 1 + \frac34 \cdot \frac12 = \frac58$.
:::

:::answer 2
**How much does the order matter?** You have seen a number of rounds, a depth of words, a test with primes and a share of pairs. Which of them would you use for a finite group that you do not know, and in which order?
:::

:::found
Together, the groups of class at most $k$ see exactly the pieces with at most $k$ letters. Counting on a clock with $p$ hours gives finite groups with a power of $p$ as the number of elements. A finite nilpotent group is a direct product of groups, one for each prime that divides its order, and the number of elements of each is a power of its prime. So its elements of coprime orders commute, and for finite groups this is also a test.
:::

# What stays silent
@ Where do the instruments fail?

Our measure has three weak points. It asks for *one* number for all choices. It needs something between the turns. And there are groups with elements other than $e$ that lie at every depth. About these it can say nothing.

## No common number

:::try bound
Take motions of infinitely many polygons at once: one motion for each polygon with $4$, $8$, $16$, $\dots$ corners, but only finitely many of them are different from $e$. These form a group $G$, in which one calculates polygon by polygon. Show that for each choice of $x$ and $y$ there is a number $k$ such that $U_k = V_k$, whatever $z_1, z_2, \dots$ are. Show that $G$ is not nilpotent all the same.
+++ A hint
If $x$ and $y$ both have $e$ at some polygon, what are $U_1$ and $V_1$ there?
+++ Ours
At a polygon at which $x$ and $y$ are both $e$, one has $U_1 = z_1 = V_1$. From then on both stay equal, for if $U = V$, then $UzV = VzU$. Only finitely many polygons are left. If there are none, then $x = y = e$, and the two sides are equal from the beginning. Otherwise let the largest of them have $2^m$ corners. Its class is $m$, and those of the smaller ones are smaller. So $U_m = V_m$ at all of them.

But no $k$ is enough for all $x$ and $y$. If some $k$ were enough, each larger one would be, too. So let $k \ge 1$. In the polygon with $2^{k+1}$ corners, which has class $k + 1$, there is a choice with $U_k \ne V_k$, and one can put $e$ at all others.
:::

So each quarrel comes to an end, but there is no time after which all of them have ended.

## With nothing in between

Suppose that nothing may happen between the turns. Then only two elements $x$ and $y$ occur. One round says $xy = yx$, as before. Two rounds say
$$x\,y\,y\,x = y\,x\,x\,y .$$
Is this as strong as class $2$?

:::try conjugates
Show that $xyyx = yxxy$ holds for all $x, y$ in a group exactly if each element commutes with all its conjugates.
+++ A hint
Put brackets: $(xy)(yx) = (yx)(xy)$. How is $yx$ related to $xy$?
+++ Ours
The equation says that $u = xy$ commutes with $yx$. And $yx = x^{-1}(xy)x = x^{-1}ux$ is a conjugate of $u$. If each element commutes with its conjugates, the equation is true. The other way round, let $u$ and $x$ be any elements. Put $y = x^{-1}u$. Then $xy = u$ and $yx = x^{-1}ux$. So $u$ commutes with $x^{-1}ux$, and as $x$ was any element, with all its conjugates.
:::

:::try cubes
Let $G$ be a group in which $g^3 = e$ for each $g$. Show that each element commutes with all its conjugates.
+++ A hint
Let $u$ and $x$ be given. Write out $(xu)^3 = e$ and $(xu^{-1})^3 = e$, and collect conjugates of $u$ by $x$.
+++ Another hint
Let $u_0 = u$, $u_1 = xux^{-1}$ and $u_2 = x^2ux^{-2}$. Show that $u_1u_2u_0 = e$. The same is true for $u^{-1}$.
+++ Ours
Let $u_i = x^iux^{-i}$. Because $x^3 = e$, only $u_0, u_1, u_2$ occur. One has
$$(xu)^3 = xu \cdot xu \cdot xu = (xux^{-1})(x^2ux^{-2})(x^3ux^{-3})\,x^3 = u_1u_2u_0 .$$
So $u_1u_2u_0 = e$. If one puts $u^{-1}$ for $u$, one gets $u_1^{-1}u_2^{-1}u_0^{-1} = e$. Take the inverse of this: $u_0u_2u_1 = e$.

From the first equation $u_2 = u_1^{-1}u_0^{-1}$, from the second $u_2 = u_0^{-1}u_1^{-1}$. So $u_1^{-1}$ and $u_0^{-1}$ commute, and then $u_0$ and $u_1$ do, too. As $x$ was any element, $u$ commutes with all its conjugates.
:::

So in such groups two rounds without anything in between are enough. But their class can be larger than $2$.

Here is one of class $3$. Take three letters $a, b, c$, replace them by $1 + a$, $1 + b$, $1 + c$, count modulo $3$, and forget all products with more than three letters. Then make one more rule: for any three letters, equal or not, the sum of their products in all six orders, such as $abc + acb + bac + bca + cab + cba$, counts as $0$, and so do $aaa$, $bbb$ and $ccc$. Modulo $3$ one has $(1 + P)^3 = 1 + P^3$. Of $P^3$ only the cube of the part with single letters is left, and by the rule it is $0$. So each element has the cube $1$. But $[[a, b], c]$ begins with
$$1 + abc - bac - cab + cba ,$$
and this difference is not a multiple of the one sum that counts as $0$. So three rounds are needed.

So without something in between one is easily deceived. Not by much, though: Friedrich Wilhelm Levi showed in $1942$ that a group in which each element commutes with all its conjugates has at most the class $3$.

## Two ways to be deep

In a group whose elements are words with additional rules, one can define depth in two ways. One way is by nested commutators. The other way is by counting, now with integers again and not on a clock. Take finite sums of elements of the group with integers before them, such as $3g - 2h$, and multiply them as the group says. Here each element is $g = 1 + (g - 1)$, where $1$ stands for $e$, and the differences $g - 1$ play the role of the letters. For $n \ge 1$ an element $g$ has at least the depth $n$ in the second sense if $g - 1$ is a sum of products of $n$ such differences, with integers before the products.

A nested commutator with $n$ entries has at least the depth $n$ in both senses. For the second one the calculation is that of the task on depths:
$$[u, v] - 1 = \bigl((u - 1)(v - 1) - (v - 1)(u - 1)\bigr)(vu)^{-1} .$$
The factor $(vu)^{-1}$ at the end does no harm. For $(g - 1)h = (gh - 1) - (h - 1)$, so a product of $n \ge 1$ differences times an element $h$ is a difference of two such products: one changes only the last factor. So if $u$ has at least the depth $i \ge 1$ and $v$ at least the depth $j \ge 1$, then $[u, v]$ has at least the depth $i + j$. The converse seems plausible: whatever has at least the depth $n$ by counting should be a product of nested commutators with $n$ entries and their inverses. For words without additional rules this is true, and more than once it was claimed for all groups. Eliyahu Rips found a group in $1972$ in which it fails for $n = 4$, and in $2018$ Laurent Bartholdi and Roman Mikhailov found [another one for $n = 7$](https://arxiv.org/abs/1805.10894). In it there is an element that has at least the depth $7$ by counting and is no product of nested commutators with $7$ entries and their inverses, while its third power is one. So the two instruments do not always show the same.

## The order that matters for ever

In the group of the triangle let $r$ be the turn by $120°$ and $s$ a reflection. Then $r\,s\,r^{-1}s^{-1} = r^2$, and $r^2\,s\,r^{-2}s^{-1} = r^4 = r$. So the turn $r$ is a nested commutator with as many rounds as one likes.

:::try deaf
Let $f$ be a map from the group of the triangle to a nilpotent group $N$ that respects products. Show that $f(r) = e$.
+++ Ours
Let $N$ have class $k$. The turn $r$ or $r^2$, whichever fits, is $[\dots[[r, s], s], \dots, s]$ with $k$ rounds. Its image is a nested commutator with $k$ rounds in $N$. So it is $e$. If $f(r^2) = e$, then also $f(r) = f(r^2)^2 = e$, for $r^4 = r$.
:::

So whoever watches the triangle with instruments of our kind sees only whether it lies on its front or on its back. All turning is hidden from them, at every depth. One needs instruments of another kind for this. There one pairs commutators with commutators, [and the triangle is finished after two rounds](R:dev.grp.solvable.rounds.four-books).

:::found
There are groups in which each quarrel ends, but not all by a fixed time. Without something between the turns one can be deceived. In a group with additional rules counting and commutators need not agree. And what is a nested commutator with as many rounds as one likes is invisible for all these instruments.
:::

# Four orders and an answer
@ What can one do with it?

Here are four problems. Nobody tells you which instrument fits.

:::try people
Three people share nine things worth $9, 8, \dots, 1$. Each takes three. Find an order that is fair. Then find a rule for $27$ things that is also fair if they are worth $27^2, 26^2, \dots, 1$.
+++ A hint
For two people the roles were exchanged after each half. What could take the place of an exchange when there are three?
+++ Another hint
Number the turns from $0$ and write the number with the digits $0, 1, 2$. For two people the parity of the sum of the digits decided.
+++ Ours
Let the roles go round: $a\,b\,c\;\;b\,c\,a\;\;c\,a\,b$. The places of $a$ are $1, 6, 8$, those of $b$ are $2, 4, 9$, and those of $c$ are $3, 5, 7$. Each sum is $15$.

In general let $A_0 = a$, $B_0 = b$, $C_0 = c$, and $A_{k+1} = A_kB_kC_k$, $B_{k+1} = B_kC_kA_k$, $C_{k+1} = C_kA_kB_k$. We show that $A_k$, $B_k$ and $C_k$ agree up to length $k$. Suppose this for $k$. Write $V$ for $[C_k]$, and $V + D$ and $V + E$ for $[A_k]$ and $[B_k]$, where $D$ and $E$ contain only products with at least $k + 1$ letters. Up to products with at least $k + 2$ letters one may replace each $V$ beside $D$ or $E$ by $1$, and leave out $DE$. So
$$(V + D)(V + E)V \quad\text{is}\quad V^3 + D + E$$
up to such products, and for the other two orders the same comes out. So $A_{k+1}$, $B_{k+1}$ and $C_{k+1}$ agree up to length $k + 1$.

For $k = 3$ this gives $27$ turns. The words $A_3$, $B_3$, $C_3$ arise from each other by letting the letters go round. As in the law on prices, the number of pieces with at most $3$ letters that end in $a$ is the same in all three. So the places of $a$, of $b$ and of $c$ in $A_3$ have the same sums for all polynomials of degree at most $2$. The person at the turn $i$, counted from $0$, is found from the remainder of the sum of the digits of $i$ in base $3$.
:::

:::try backwards
Read a word in $a$ and $b$ backwards. Suppose that the word and its mirror image agree up to length $2$. Show that they agree up to length $3$.
+++ A hint
Which pieces with three letters are not already their own mirror image?
+++ Another hint
Choose an $a$ and, independently, a pair $a$ before $b$. In which ways can the three chosen places lie? The same letter may be chosen twice.
+++ Ours
In the mirror image a piece occurs as often as its own mirror image occurs in the word. So we know that $ab$ and $ba$ occur equally often in the word, and we have to show this for $aab$ and $baa$, and for $abb$ and $bba$. The pieces $aaa, bbb, aba, bab$ are their own mirror images.

Write $|u|$ for the number of times that the piece $u$ occurs. Choose an $a$ and a pair $ab$. The $a$ is the one in the pair, or it lies before the pair's $a$, or between the letters of the pair, or after the $b$. The first case occurs $|ab|$ times. Each piece $aab$ arises twice, since either of its two $a$ may be the one of the pair. Each piece $aba$ arises once. So
$$|a| \cdot |ab| = |ab| + 2|aab| + |aba| .$$
In the same way $|a| \cdot |ba| = |ba| + 2|baa| + |aba|$. As $|ab| = |ba|$, it follows that $|aab| = |baa|$. With the roles of $a$ and $b$ exchanged one gets $|abb| = |bba|$.
:::

:::try odd
Let $G$ be a group of class at most $2$, and let $m$ be an odd number. Show that the elements $g$ with $g^m = e$ form a subgroup. Show by an example that this is false for $m = 2$.
+++ A hint
Compare the words $(xy)^m$ and $x^my^m$. How many exchanges of neighbours lie between them?
+++ Another hint
In a group of class at most $2$ one has $yx = xy \cdot c$ with a fixed $c$ in the centre.
+++ Ours
As $g^m = e$ says the same as $g^{-m} = e$, we may take $m > 0$. Let $c = [y^{-1}, x^{-1}] = y^{-1}x^{-1}yx$. Then $yx = xy \cdot c$. If $G$ has only one element, there is nothing to show. Otherwise $G/Z(G)$ has class at most $1$ by the law on centres. So it is commutative, and $c$ lies in the centre. So each exchange of a neighbouring $y\,x$ for $x\,y$ in a word brings a factor $c$, which can be moved to the end.

In $(xy)^m$ the pairs "$y$ before $x$" are $0 + 1 + \dots + (m - 1) = \frac{m(m-1)}2$, and in $x^my^m$ there are none. So
$$(xy)^m = x^my^m\,c^{m(m-1)/2} .$$
Let $x^m = y^m = e$. As in the law on coprime orders $c^m = e$: conjugating $y$ by $x$ again and again multiplies it by a power of $c$ each time, and after $m$ times one is back. For odd $m$ the number $\frac{m-1}2$ is an integer. So $c^{m(m-1)/2} = e$, and $(xy)^m = e$. The inverse of $x$ and the element $e$ also belong to the set.

For $m = 2$ take the symmetries of a square, which have class $2$. The product of two reflections whose axes are neighbours is a quarter turn, and its square is not $e$.
:::

:::try meets
Let $G$ be a nilpotent group, and let $N$ be a normal subgroup with more than one element. Show that $N$ contains an element of the centre other than $e$.
+++ A hint
Take an element of $N$ and spoil it with commutators, for as long as something is left.
+++ Ours
Take $x \ne e$ in $N$. If $x$ is not in the centre, there is a $g_1$ with $[x, g_1] \ne e$. This element lies in $N$, because $[x, g_1] = x \cdot g_1x^{-1}g_1^{-1}$ and $N$ is normal. If it is not in the centre, take a $g_2$ with $[[x, g_1], g_2] \ne e$, and so on. If $G$ has class $k$, each nested commutator with $k$ rounds is $e$. So this comes to an end after fewer than $k$ steps. It ends only at an element of the centre that is not $e$ and lies in $N$.
:::

## What nobody knows

*How closely must one look at a word in order to know it?* Words with $n$ letters are given, and one learns how often each piece with $k$ letters occurs. How large must $k$ be, so that no two words are confused? Our turns show that $k$ has to grow with $n$: the words $U_k$ and $V_k$ with $2^k$ letters agree up to length $k$. Ilia Krasikov and Yehuda Roditty showed that about $\frac{16}7\sqrt n$ is enough. Miroslav Dudík and Leonard Schulman found words which show that $k$ must grow faster than any power of $\log n$. But their bound itself grows more slowly than any power of $n$. [Where the truth lies between these two is open](https://arxiv.org/abs/2610.41110), also in the newest paper on it that we found, from October $2026$.

*How short can a reduced word with at least one letter be, if its depth is at least $n$?* For two letters we had $1, 4, 8, 14$. For large $n$ nobody knows how fast these numbers grow. [Abdelrhman Elkasapy](https://arxiv.org/abs/1610.09725) built words whose length grows hardly faster than $n^{1.44}$. By the law on blocks it cannot be less than $n$.

*How few things can one share fairly?* With $2^k$ things one is fair for all polynomials of degree less than $k$. Often far fewer things are enough, if one may choose the integers. Let $m \ge 2$. Look for two different lists with equally many integers, where the order in a list does not count, such that for each $j$ from $1$ to $m - 1$ the $j$th powers have the same sum in both. Each list needs at least $m$ integers. For the sums of the first $r$ powers determine a list of $r$ numbers up to the order, as we show below. [For which $m$ are $m$ integers in each list enough?](https://en.wikipedia.org/wiki/Prouhet%E2%80%93Tarry%E2%80%93Escott_problem) Such lists are known for $m \le 10$ and for $m = 12$, and for no other $m$.

Here is the reason for the bound. Let $p_j$ be the sum of the $j$th powers of $a_1, \dots, a_r$, and write $(1 + a_1t) \cdots (1 + a_rt) = 1 + e_1t + \dots + e_rt^r$. Call this polynomial $E$. By the product rule its derivative is the sum of the $E \cdot \frac{a_i}{1 + a_it}$, and $\frac{a_it}{1 + a_it} = a_it - a_i^2t^2 + a_i^3t^3 - \dots$ So
$$t\,E' = E \cdot (p_1t - p_2t^2 + p_3t^3 - \dots) .$$
Compare the coefficients of $t^i$ for $1 \le i \le r$. This gives $i\,e_i = e_{i-1}p_1 - e_{i-2}p_2 + \dots \pm e_0p_i$, with $e_0 = 1$. So $p_1, \dots, p_r$ determine first $e_1$, then $e_2$, and so on up to $e_r$. And these are, up to signs, the coefficients of $(X - a_1) \cdots (X - a_r)$, whose zeros are the numbers of the list, each as often as it occurs there. So two lists with $r \le m - 1$ integers and with the same sums would be the same up to the order.

:::answer 3
**How much does the order matter?** Say it now in your own words, and say what one can measure and what not.
:::

:::ours
If one counts only what is done, the order is lost. If one counts pieces with two, three or more steps, more and more of it appears. Taking turns at taking turns hides it one step deeper each time.

In a group the actions themselves decide whether it matters. In some groups every difference in the order has disappeared after a fixed number of rounds. The smallest such number is the class. It is at most $1$ exactly if everything commutes. All groups of class at most $k$ together see exactly the pieces with at most $k$ letters. The class also says how many centres one has to take away, one after the other, until nothing is left. For finite groups it exists exactly if different primes do not disturb each other.

There are groups in which each difference disappears, but no number of rounds is enough for all. In others, such as that of the triangle, some differences survive any number of rounds, if one chooses well what happens in between. And in the group of the triangle a single turn lies at every depth. No counting of this kind sees it, however long the pieces are.
:::
