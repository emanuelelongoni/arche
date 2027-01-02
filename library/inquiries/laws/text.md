title: The word in the middle
question: What does it mean to satisfy a law?
design: laws
needs: injective and surjective maps, remainders on division, polynomials, how to follow a proof
colour: #0e6655
form: chapters

# The word in the middle
@ What does one sentence know about a whole table?

A machine has two slots and one outlet. Put one thing into the left slot and one into the right, and one thing comes out. All of them are from the same finite stock. We write $xy$ for what comes out when $x$ goes in on the left and $y$ on the right. The order may matter, and so may the brackets.

Nobody lets you look inside. You are told a single sentence about the machine:
$$(xy)(yz) = y, \quad \text{whatever } x, y, z \text{ are.}$$
Put in $x$ and $y$, then $y$ and $z$, and then the two results. Out comes the thing that was used twice, the one in the middle.

*How many things are in the stock?* It sounds like a joke. The sentence says nothing about numbers. But try to write down the table of such a machine.

:::piece middle
:::

*Press a field to change what comes out.* The left slot chooses the row and the right slot the column. The line above the table counts for how many choices of $x$, $y$, $z$ the sentence is right.

:::try small
With a stock of one thing the sentence is right, since there is nothing else that could come out. Show that a stock of exactly two things is impossible.
+++ A hint
Call the things $A$ and $B$. Look at $AA$ first. If $AA = B$, what is $BB$?
+++ Ours
Put $x = y = z$ into the sentence: $(xx)(xx) = x$.

If $AA = B$, then $BB = (AA)(AA) = A$. And $(AA)(AB) = A$ says $B(AB) = A$. Now $(AB)(BA) = B$ and $(BA)(AB) = A$. So $AB$ and $BA$ are different, because $A \neq B$. If $AB = A$ and $BA = B$, then $B(AB) = BA = B$, not $A$. If $AB = B$ and $BA = A$, then $(AB)(BA) = BA = A$, not $B$. Both are wrong. In the same way $BB = A$ is impossible.

So $AA = A$ and $BB = B$. Again $AB$ and $BA$ are different. If $AB = A$ and $BA = B$, then $(AB)(BA) = AB = A$, not $B$. If $AB = B$ and $BA = A$, then $(AB)(BA) = BA = A$, not $B$. So nothing works.
:::

Three things do not work either. The best table with three things is right in $24$ of the $27$ cases, as a computer says that has tried all of them. With four things there is a table, but among more than four thousand million tables only twelve are right. One had better have an idea.

:::try letters
Take words of two letters, such as *no*, *on*, *oo*. Invent a rule that makes a two-letter word from two two-letter words, so that the sentence holds.
+++ A hint
In $(xy)(yz)$ the word $y$ must be put together again from two results. So $xy$ should keep one of its letters, and $yz$ the other.
+++ Another hint
In $xy$ the first letter of $y$ stands near the middle, and in $yz$ the last letter of $y$ does.
+++ Ours
Let $xy$ consist of the last letter of $x$ and the first letter of $y$: of the four letters that lie side by side, keep the two in the middle. If $x = ab$, $y = cd$ and $z = ef$, then $xy = bc$ and $yz = de$, and $(xy)(yz)$ keeps the middle of $bc\,de$, which is $cd = y$.

With $k$ letters there are $k^2$ words of two letters. With the letters $n$ and $o$ this is a table with four things. The twelve right tables are this one, with the four words named in all possible ways.
:::

So the stock may have $1, 4, 9, 16, \dots$ things. Could it have ten, if the machine is built in some quite different way?

:::law The word in the middle
Let a finite set with at least one element have an operation with $(xy)(yz) = y$ for all $x, y, z$. Then the number of its elements is a square.
:::

One sentence without any number in it, and it allows only squares. To see why, we draw. From $x$ we draw an arrow to $xt$, for every $t$. So $x \to y$ means that $y = xt$ for some $t$.

:::try arrows
Show first that $x \to y$ is the same as: $x = sy$ for some $s$. Then show that from every $x$ to every $z$ there is exactly one way of two steps, $x \to m \to z$, and that $m = xz$.
+++ A hint
If $y = xt$, then $(sx)(xt) = x$ for every $s$. What does this say?
+++ Another hint
Suppose that $x \to m \to z$. Write $x = sm$ and $z = mt$, and calculate $xz$.
+++ Ours
If $y = xt$, then $(sx)y = (sx)(xt) = x$, so $x$ is something times $y$. If $x = sy$, then $xt' = (sy)(yz)$ for $t' = yz$, and this is $y$. So the two descriptions agree.

There is a way: $x \to xz$ by the first description, and $xz \to z$ by the second, since $xz$ is something times $z$. There is no other: if $x \to m \to z$, then $x = sm$ and $z = mt$ for some $s$ and $t$. So $xz = (sm)(mt) = m$.
:::

The table has become a picture: *from everywhere to everywhere in exactly two steps, and in one way only*. In this form the numbers come out by themselves.

:::try three
Count the ways of *three* steps from $x$ to $z$ in two manners. Conclude that all points have the same number $r$ of outgoing arrows. Then count the ways of two steps from $x$, and prove the law.
+++ A hint
Choose the first step freely. How many ways are there to go on? Then choose the last step first.
+++ Ours
After the first step $x \to a$ there is exactly one way of two steps from $a$ to $z$. So there are as many ways as arrows out of $x$. But one can also choose the last step $b \to z$ first, and then there is exactly one way from $x$ to $b$. So there are as many as arrows into $z$.

So *the number of arrows out of $x$ is the number of arrows into $z$*, for any two points $x$ and $z$. Hence all these numbers are the same number $r$. The ways of two steps from $x$ number $r \cdot r$, and each point is the end of exactly one. So there are $r^2$ points.
:::

For the machine with two-letter words, $r$ is the number of letters: a word $ab$ has arrows to all words that begin with $b$. But the law holds for all tables, and for nine things there are tables that are not made of words.

The number $r$ has a second meaning, and it is harder to find. Some things satisfy $xx = x$. Among the words these are $aa, bb, \dots$, and there are $r$ of them.

:::try still
Show that in every finite table with $(xy)(yz) = y$ exactly $r$ things satisfy $xx = x$, where $r^2$ is the number of all things.
+++ A hint
$xx = x$ means that there is an arrow from $x$ to itself. Count the round trips $x_1 \to x_2 \to \dots \to x_p \to x_1$ with $p$ steps, for a prime $p \ge 3$.
+++ Another hint
Each round trip can be begun one step later. So they come in groups of $p$, except for those that stand still.
+++ Ours
If $xx = x$, then $x \to x$. If $x \to x$, then $x \to x \to x$ is a way of two steps from $x$ to $x$, so its middle is $xx$, and $xx = x$.

Let $p \ge 3$ be a prime. For a round trip choose $x_1$ in $r^2$ ways and then $p - 2$ steps, each in $r$ ways. The last two steps lead back to $x_1$, and for these there is one way. So there are $r^2 \cdot r^{p-2} = r^p$ round trips. Begin each of them one step later, again and again. As $p$ is a prime, $p$ different trips arise in this way, or always the same one. It is the same one only if it stands still at a point with $x \to x$. If there are $f$ such points, $p$ divides $r^p - f$. By Fermat's little theorem it divides $r^p - r$. So it divides $r - f$.

This is true for *every* prime $p \ge 3$. But only $0$ is divisible by arbitrarily large primes. So $f = r$.
:::

[Trevor Evans introduced these tables in the 1960s, and Donald Knuth studied them soon after](https://arxiv.org/abs/math/0407070). They are called central groupoids.

What has happened here? The sentence is an *equation with letters*. On each side stands a recipe for calculating, and it is claimed that both recipes give the same, whatever is put in for the letters. Such a sentence is called a *law*. A set with an operation *satisfies* the law if the claim is true for it. One would think that a law is a modest thing, a matter of calculating a little more comfortably. This one decides how many things there are.

:::answer 0
A first answer. **What does it mean to satisfy a law?** What does one know of a table when one knows one of its laws?
:::

# A third for every two
@ Which sizes does a law allow?

In a company there is a strange custom. When two different people $a$ and $b$ sit together, a third is called, always the same one for these two. We write $ab$ for this person. And whichever two of the three sit together, the remaining one is called. A person who sits alone calls nobody, and we write $aa = a$. So there are three laws:
$$aa = a, \quad ab = ba, \quad a(ab) = b .$$

:::piece thirds
:::

*Press three points to make them a group of three.* Any two points should be together in exactly one group. Press a group in the list to undo it.

:::try sizes
How many people can the company have? Show that the number leaves the remainder $1$ or $3$ when divided by $6$.
+++ A hint
Count from one person: with whom does this person meet? Then count all pairs.
+++ Ours
If $a \neq b$, then $ab$ is neither $a$ nor $b$: from $ab = a$ would follow $b = a(ab) = aa = a$, and in the same way $ab = b$ is impossible, since $ab = ba$. So $a$, $b$, $ab$ are three people, and any two of them call the remaining one. So each pair lies in exactly one group of three.

Let there be $n \ge 1$ people. The groups that contain $a$ divide the others into pairs. So $n - 1$ is even. All groups together contain each of the $\frac{n(n-1)}2$ pairs once, and each group has $3$ pairs. So $\frac{n(n-1)}6$ is a whole number. The odd remainders by $6$ are $1$, $3$ and $5$, and for the remainder $5$ the product $n(n-1)$ leaves the remainder $2$ on division by $6$. So only $1$ and $3$ are left.
:::

So there is no such company of five or eleven. For seven and for nine you have found one, or you will. Is there one for *every* number that is not excluded? [Thomas Kirkman proved in 1847 that there is](https://en.wikipedia.org/wiki/Steiner_system), and [the library has a proof](A:comb.designs.steiner). One way to large companies costs nothing, and it works for all laws whatever.

:::try pairs
There is a company with three people and one with seven. Build one with $21$. Which laws would survive your construction, if one began with others?
+++ A hint
Take pairs, one person from each company.
+++ Ours
Take the pairs $(u, v)$ with $u$ from the first company and $v$ from the second, and let
$$(u, v)(u', v') = (uu', vv') .$$
Each law can be checked in the first place and in the second place separately. For instance $(u,v)\big((u,v)(u',v')\big) = \big(u(uu'), v(vv')\big) = (u', v')$.

Nothing was used about these three laws. Whatever equation holds in both tables holds for the pairs, because both sides are calculated in each place on their own.
:::

:::law Sizes can be multiplied
If a law has a table with $m$ elements and one with $n$ elements, it has one with $mn$ elements. And each law has a table with one element.
:::

So for the word in the middle the squares came as no surprise in one respect: products of squares are squares. For the company, products of numbers with the remainders $1$ and $3$ again have such a remainder.

:::try parts
In a company of $n$ people there is a circle of $v$ people, $1 \le v < n$, that stays among itself: if two of the circle sit together, they call one of the circle. Show that $n \ge 2v + 1$.
+++ A hint
Let somebody from outside sit with each person of the circle in turn.
+++ Ours
Let $p$ be outside. For $a$ in the circle, $pa$ is outside, for otherwise $p = a(ap)$ would be in the circle too. For different $a$ the people $pa$ are different, since $a = p(pa)$. And $pa \neq p$, as we have seen. So outside there are $p$ and $v$ more people. That makes at least $v + (v + 1)$.
:::

So a company of nine has no closed circle of seven, though both sizes are possible. *A law speaks of a table and of all its closed parts at once.* A part may be left out of the picture, and what remains still knows the law.

:::try doubling
Now three other laws: $xy = yx$, $(xy)z = x(yz)$ and $x(xy) = y$. Which numbers of elements are possible, if the set is finite and has at least one element?
+++ A hint
Show that $xx$ is the same for all $x$. Call it $e$. What is $xe$?
+++ Another hint
Begin with the part $\{e\}$. If a closed part $H$ is not everything, take $p$ outside and look at all $ph$ with $h$ in $H$.
+++ Ours
From $x(xy) = y$ and the second law, $(xx)y = y$. So $xx$ changes nothing. Then $xx = (yy)(xx) = (xx)(yy) = yy$. Call this element $e$. We have $ey = y$ for all $y$.

Let $H$ be a closed part that contains $e$, and $p$ outside. The elements $ph$ are different for different $h$, because $h = p(ph)$, and none is in $H$, because $p = h(hp)$. So $H$ and the elements $ph$ together are twice as many. They are closed again: $(ph)(ph') = (pp)(hh') = hh'$ and $h(ph') = p(hh')$. So from $1$ one comes to $2, 4, 8, \dots$, until all elements are used up. The number is a power of $2$. And each power occurs: take rows of zeros and ones, and add them place by place, with $1 + 1 = 0$.
:::

Squares, two remainders out of six, powers of two. A law without numbers in it decides about numbers, and each decides differently. But it always leaves one way out, the table with a single element, in which everything is true.

# A chain or a table
@ When does one law follow from another?

Here is a law that we have not had:
$$x(yx) = y .$$
From it another one follows: $(xy)x = y$. The two look like mirror images of each other. But the mirror image of a true sentence need not be true, so there is something to do.

What may one do with a law? Replace. Wherever a part of an expression has the form $u(vu)$, one may write $v$ instead. And wherever something stands, call it $v$, one may write $u(vu)$, with any $u$ one likes.

:::piece chain
:::

*Press a part of the expression and then choose what to do with it.* Begin with $(xy)x$ and come to $y$.

:::try mirror
Find the chain on paper or with the piece. How many steps does it need?
+++ A hint
$(xy)x$ has nowhere the form $u(vu)$. So the first step must make it longer.
+++ Another hint
You want to have the form $u(vu)$ with $u = xy$. The second $u$ must come from somewhere. What is $y(xy)$?
+++ Ours
By the law $y(xy) = x$, for $u = y$ and $v = x$. So write $y(xy)$ for the last $x$:
$$(xy)x = (xy)\big(y(xy)\big) = y .$$
The second step is the law with $u = xy$ and $v = y$. Two steps are enough, and one is not.
:::

This is a proof that needs no thought to check. Whoever has a table with the first law has one with the second, without ever looking at it. By reading everything from right to left one gets the first law from the second.

Does $xy = yx$ follow too? One can try for a long time to find a chain. If none turns up, this may be our fault.

:::try corner
Show that $xy = yx$ does not follow from $x(yx) = y$. You need one table with the first law and without the second. The things could be the four corners of a regular tetrahedron.
+++ A hint
Let each corner act on the others by a turn.
+++ Another hint
Let $xy$ be the corner to which $y$ comes if one turns the tetrahedron by a third of a full turn about the axis through $x$, always clockwise, seen from outside with $x$ in front.
+++ Ours
Put $xx = x$, and for $x \neq y$ let $xy$ be the corner to which $y$ comes by the clockwise third of a turn about $x$. With the corners $0, 1, 2, 3$ the table can be
$$\begin{array}{c|cccc} & 0 & 1 & 2 & 3 \\ \hline 0 & 0 & 2 & 3 & 1 \\ 1 & 3 & 1 & 0 & 2 \\ 2 & 1 & 3 & 2 & 0 \\ 3 & 2 & 0 & 1 & 3 \end{array}$$
Here $01 = 2$, but $10 = 3$. The law $x(yx) = y$ has to be checked for $16$ pairs. For $x = y$ it is clear, and all other pairs are alike, because turning the tetrahedron carries each pair of corners to each other one. For $x = 0$ and $y = 1$ we get $0(10) = 03 = 1$, as it should be.

There is no such table with fewer than four elements. A computer that goes through all tables says so.
:::

So a *chain* shows that a law follows, and a *table* shows that it does not. These are two quite different things, and not both can exist: what holds in every step of a chain holds in every table. But could it happen that neither exists? A law that does not follow by calculating, and yet is true in every table in which the given ones are true? Then we would never find out.

It cannot happen.

:::law A chain or a table
Let some laws be given, and one more, $s = t$. Either there is a chain of replacements by the given laws that leads from $s$ to $t$, or there is a table, perhaps infinite, in which all the given laws hold and $s = t$ does not hold for all insertions.
:::

:::try terms
Suppose that there is no chain from $s$ to $t$. Find the table. Where could one possibly get it from, since nothing is given except letters?
+++ A hint
Take the expressions themselves as the things.
+++ Another hint
When should two expressions count as the same thing?
+++ Ours
The things are all expressions in the letters, and two of them count as the same if a chain leads from one to the other. The product of $p$ and $q$ is the expression $(p)(q)$. This does not depend on the names that one chooses: if a chain leads from $p$ to $p'$, the same replacements inside $(p)(q)$ lead to $(p')(q)$, and likewise on the right.

The given laws hold. If one inserts expressions into both sides of a given law, a single replacement leads from one side to the other. And $s = t$ does not hold: insert for each letter the letter itself. Then the left side is $s$ and the right side is $t$, and these are not the same thing, since there is no chain.
:::

It is [a theorem of Garrett Birkhoff](A:alg.laws.derivation), and the table is a bold one. It says nothing about the world. In it, things are equal exactly when the laws force them to be.

:::read R:dev.alg.laws.derivation.rock-scissors-paper | What follows?
Rock, scissors, paper as a table, and more about finding chains and tables.
:::

So everything that follows can be found by calculating. But the law does not say *which* of the two to look for. In the autumn of 2024 [a group of volunteers and their computers](https://arxiv.org/abs/2512.07087) began to settle the question for all short laws at once. They took the $4694$ simplest laws for one operation, those with at most four products in them. For each two of them they asked whether the second follows from the first. These are $22\,028\,942$ questions. After a year every one had its chain or its table, checked by a machine.

:::try commute
Here is one more chain. Suppose that a table has both laws, $x(yx) = y$ and $x(xy) = y$. Show that now $xy = yx$ does follow.
+++ A hint
You may use $(xy)x = y$ too, as we have proved.
+++ Another hint
Write an arbitrary element $v$ in the form $xy$. Which $y$ does it?
+++ Ours
Let $x$ and $v$ be arbitrary, and put $y = xv$. Then $xy = x(xv) = v$. From $(xy)x = y$ we get $vx = y$, and that is $vx = xv$.

As a chain: $vx = \big(x(xv)\big)x = xv$. First $v$ is made longer by the second law, and then $(xy)x = y$ is used with $y = xv$.
:::

:::answer 1
**What does it mean to satisfy a law?** Say it again, now for two laws at a time. What does a table show, and what can only a chain show?
:::

# Only without end
@ Can a law refuse every finite table?

The table of all expressions has infinitely many things in it, as a rule. Is a finite one not always enough? One could then look through the tables with one, two, three elements, and so on, and sooner or later one would find the one that is needed.

Here is a warning. Put on a coat, and take it off again. Let $f$ and $g$ be two maps from a set to itself with
$$g(f(x)) = x \quad \text{for all } x .$$

:::try coat
Show that $f(g(x)) = x$ follows if the set is finite. Show that it does not follow in general. Where would one look in vain for the reason?
+++ Ours
From $g(f(x)) = x$ one sees that different $x$ have different $f(x)$. In a finite set $f$ then reaches every element. So each $x$ is $f(u)$ for some $u$, and $f(g(x)) = f(g(f(u))) = f(u) = x$.

On the numbers $0, 1, 2, \dots$ let $f(x) = x + 1$ and $g(x) = x - 1$, but $g(0) = 0$. Then $g(f(x)) = x$ always, and $f(g(0)) = 1$.

So there is no chain from $f(g(x))$ to $x$. But anyone who tries finite tables, however large, will never find one that shows it.
:::

One can go further. There are laws that allow *no finite table at all*, except the one with a single element. Write $b = yy$ and $c = (yy)y$ for short, and consider the law
$$x = (c\,x)(b\,z), \quad \text{that is,} \quad x = \big(((yy)y)x\big)\big((yy)z\big) .$$

:::law A law that needs infinity
A finite table with this law has at most one element. But there is an infinite table with this law that has more than one element.
:::

It is short enough to be taken apart by hand.

:::try injective
Let the table be finite. Fix $y$, and let $f$ be the map $x \mapsto cx$. Show that $f$ reaches every element, and that $w(bz)$ is the same for all $z$, whatever $w$ is.
+++ A hint
The law says that $x$ can be recovered from $cx$.
+++ Ours
If $cx = cx'$, then $x = (cx)(bz) = (cx')(bz) = x'$. So $f$ takes different values for different $x$, and as the set is finite, it reaches everything. So each $w$ is $cx$ for exactly one $x$. Then $w(bz) = (cx)(bz) = x$, and here $z$ does not occur.
:::

:::try constant
Go on. Show that $bz$ is the same for all $z$. Then use this once more, with $yy$ in the place of $y$, and finish.
+++ A hint
Put $w = c$ in what you have just shown.
+++ Another hint
$b = yy$. Since $bz$ does not depend on $z$, we have $c = by = bb$. And what is $(bb)z$?
+++ Ours
With $w = c$: the element $c(bz) = f(bz)$ is the same for all $z$. As $f$ takes different values for different elements, $bz$ is the same for all $z$. So *the product $(yy)z$ does not depend on $z$*, and this holds for every $y$.

Now $c = by = bb$, because $bz$ is the same for $z = y$ and for $z = b$. So $cz = (bb)z$. Here $b$ stands in the place of $y$, so $cz$ does not depend on $z$ either. But $cz = f(z)$ is different for different $z$. So there are no two different elements.
:::

Now for the infinite table. The things are the numbers $1, 2, 3, \dots$, and here is the operation. The first line that fits counts.

- If $x = y$, then $xy = 2^y$.
- If $x = 1$, then $xy = 3^y$.
- If $x = 3^z$ for some $z \ge 1$, then $xy = z$.
- In all other cases $xy = 1$.

To avoid confusion we write $u * v$ for this operation.

:::try infinite
Check that the law holds. What is $(y * y) * y$? What can $(y * y) * z$ be?
+++ A hint
$y * y = 2^y$. This is never $y$, never $1$, and never a power $3^z$ with $z \ge 1$.
+++ Another hint
Then $c = 1$ for every $y$. Look at $x \neq 1$ first, and at $x = 1$ separately.
+++ Ours
$b = 2^y$, and $c = 2^y * y = 1$ by the last line, since $2^y > y$. The element $w = 2^y * z$ is $1$, unless $z = 2^y$. Then it is $2^{2^y}$, which is at least $4$. So $w$ is $1$ or a power of $2$ that is at least $4$.

If $x \neq 1$, then $c * x = 1 * x = 3^x$. As $w$ is not $3^x$, the third line gives $3^x * w = x$. That is the law. If $x = 1$, then $c * x = 1 * 1 = 2$. As $w$ is not $2$, and $2$ is neither $1$ nor a power of $3$, the last line gives $2 * w = 1 = x$. So the law holds here too.
:::

[The first law of this kind was found by A. K. Austin](https://teorth.github.io/equational_theories/blueprint/infinite-model-chapter.html), and the one above is due to Andrzej Kisielewicz.

So "a chain or a table" is true only because infinite tables are admitted. If one asks what is true in all *finite* tables, everything is different. Then the chains no longer reach everything. There cannot even be a method that decides for every law whether it has a finite table with more than one element: [Ralph McKenzie proved in 1975](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/on-spectra-and-the-negative-solution-of-the-decision-problem-for-identities-having-a-finite-nontrivial-model1/101AF2F2F2858A6265074FD677B154E0) that no program can do this.

The volunteers felt it too. They had also asked their questions for finite tables only. At the end of 2025 a single one was left, up to reading from right to left:
$$x = y\big(x((yx)y)\big) \quad \text{and} \quad x = \big((xx)x\big)x .$$
Does the second follow from the first in every *finite* table? Among all tables infinite ones had already said no. [In December 2026 a finite one said no as well](https://thehighergeometer.wordpress.com/2026/12/08/finite-case-equational-theories-project-complete/), found with the help of artificial intelligence. It had $377$ elements. By the end of the month there was [one with $105$](https://eq677.icarm.cloud/counterexamples). We have calculated through its $11\,025$ pairs: the first law always holds, and the second fails for $24$ elements.

:::found
- A chain of replacements proves that a law follows. A table proves that it does not. One of the two always exists.
- The table may have to be infinite.
:::

# A rope
@ What does a drawing demand of a table?

Take a rope, knot it loosely, and join the ends. Can the knot be undone without cutting? If you manage it, you know. If you do not manage it, you know nothing. Somebody more patient may come.

Put the rope on the table and draw it from above. At each crossing one part goes over the other, and the lower one is drawn with a gap. So the drawing consists of *arcs*, and each arc goes from one gap to the next.

:::piece knot
:::

*Press an arc to change its colour.* The rule is: where three arcs meet at a crossing, the upper one and the two lower ones, they have all the same colour or all three colours are present. With five colours the rule is different: the colours are the numbers $0$ to $4$, and the sum of the two lower ones is twice the upper one, up to multiples of $5$.

:::try rope
With three colours: which of the drawings can be coloured so that more than one colour is used?
+++ Ours
The clover leaf can: give its three arcs the three colours. Each crossing then sees all three. The second drawing has the same shadow, and only one crossing is different. There it is not possible. The third one cannot be coloured with three colours, but with five.
:::

A pretty game. What has it to do with the rope? If one moves the rope, the drawing changes. Let us see how it can change.

:::piece moves
:::

*Three small changes of a drawing.* In the first a loop is made or pulled straight. In the second one part is pushed under another. In the third a part is moved along under a crossing of two others. Choose the colours on the left side, and look whether the ends on both sides have the same colours.

We want the colouring to survive all of these. The colours may be the elements of any set. When a strand of colour $b$ goes under a strand of colour $a$, let it have the colour $ab$ on the other side. We need a table. *Which table?*

:::try demand
Outside the small picture nothing changes, so the ends must keep their colours. What does each of the three moves demand of the table? We agree that it does not matter from which side one goes under.
+++ A hint
In the first move there is only one colour at the ends, and the strand goes under itself.
+++ Another hint
In the third move the lowest strand has the colour $c$ and the other two $a$ and $b$. On the one side $c$ goes under $b$ first and then under $a$. On the other side it meets $a$ first. What colour has the middle strand after it has gone under $a$?
+++ Ours
- *First move.* A strand of colour $a$ goes under itself and must still have the colour $a$. So $aa = a$.
- *Second move.* A strand of colour $b$ goes under $a$ and comes back under $a$. It must be as before: $a(ab) = b$.
- *Third move.* On one side the lowest strand gets first $bc$ and then $a(bc)$. On the other side it goes under $a$ first and gets $ac$. Then it meets the middle strand, which has itself gone under $a$ and has the colour $ab$. So it gets $(ab)(ac)$. The demand is $a(bc) = (ab)(ac)$.
:::

Nobody has thought up these three laws. The rope demands them.

:::law Colourings are kept
Let a table satisfy $aa = a$, $a(ab) = b$ and $a(bc) = (ab)(ac)$. If one drawing can be changed into another by the three moves, both have the same number of colourings with this table.
:::

*Proof.* Take a colouring before a move. Outside the small place keep it. Inside, the colours of the ends determine all others by the rule, and the three laws say that this fits together at the other ends. The way back works in the same manner. So the colourings before and after the move correspond to each other one to one. $\square$

:::try thirdcolour
Check that the table on the remainders by $n$ with $ab = 2a - b$ satisfies the three laws, for each $n \ge 1$. What is it for $n = 3$?
+++ Ours
$aa = 2a - a = a$. And $a(ab) = 2a - (2a - b) = b$. For the third law, $a(bc) = 2a - 2b + c$, and $(ab)(ac) = 2(2a - b) - (2a - c) = 2a - 2b + c$.

Modulo $3$ we have $2a - b = -a - b$, so $a + b + ab = 0$. This means that the three are equal or all different. It is the rule with three colours, and also the company with three people.
:::

:::try clover
Prove that no sequence of these moves changes the clover leaf into a circle without crossings.
+++ Ours
Count colourings with three colours. The circle is a single arc. It has $3$. In the clover leaf each two arcs meet at some crossing. If two arcs are given colours, the rule determines the third, and as $a + b + c = 0$ is the same condition at all three crossings, every choice is right. So there are $9$ colourings. The numbers $3$ and $9$ are different.
:::

[Kurt Reidemeister, and independently James Alexander and Garland Briggs](https://en.wikipedia.org/wiki/Reidemeister_move), proved in 1926 and 1927 that these three moves are all that is needed: whatever one does to a rope in space without cutting it, the drawings before and after are connected by such moves (and by bending the lines without changing any crossing). So the clover leaf cannot be undone by anybody, however patient. A table with three elements proves it.

:::try many
Twist two strands round each other so that they cross $n$ times in a row, $n$ odd, and join the ends so that a single closed rope results. For $n = 3$ this is the clover leaf. Show that for the primes $n = 3, 5, 7, 11, \dots$ no two of these ropes can be changed into each other by the moves.
+++ A hint
There are $n$ arcs. If one goes along the twist, each arc is the upper one at one crossing, and there the one before it becomes the one after it. So the colours satisfy $c_{i+1} = 2c_i - c_{i-1}$.
+++ Another hint
$c_{i+1} - c_i = c_i - c_{i-1}$. When does it close after $n$ steps?
+++ Ours
Colour with the remainders by a prime $p$. By the rule the steps $c_{i+1} - c_i$ are all equal to one number $d$. After $n$ crossings one must be back at the beginning, so $nd = 0$. If $n = p$, then $c_0$ and $d$ are arbitrary, and there are $p^2$ colourings. If $n$ is a prime other than $p$, then $d = 0$, and there are only $p$. So the table with $p$ elements separates the rope with $p$ crossings from all others in the list.
:::

So there are infinitely many different knots. For each pair there is one small table that holds them apart. But some knots look, to all tables of remainders, like a circle. Then one needs other tables with the three laws, and there are very many.

:::try hook
The laws say nothing about a single rope. Two closed ropes are hooked into each other, so that there are two crossings. Can they be separated by the moves?
+++ Ours
No. Count colourings with three colours. If the two ropes lie side by side without any crossing, there are $3 \cdot 3 = 9$. When they are hooked, there are two arcs, with colours $a$ and $b$. The first goes under the second and must come back to itself: $2b - a = a$, so $2(b - a) = 0$, and $a = b$. This leaves $3$.
:::

# From a single thing
@ What does a law make out of one element?

Let us forget the first two demands of the rope and keep the third,
$$a(bc) = (ab)(ac) .$$
It says that $a$ respects the operation. Now begin with one thing only and call it $1$. What does the law make out of it? There are $1$, $11$, $(11)1$, $1(11)$, and so on. Some of these must be equal. For instance $1(11) = (11)(11)$.

To get finite tables, let us demand that multiplying by $1$ on the right simply counts on:
$$1 \cdot 1 = 2, \quad 2 \cdot 1 = 3, \quad 3 \cdot 1 = 4, \quad \dots, \quad N \cdot 1 = 1 .$$
So there are $N$ things, and the first column of the table is known. If the law holds, it gives all the rest. For put $c = 1$ into it:
$$a(b + 1) = a(b \cdot 1) = (ab)(a \cdot 1) = (ab)(a + 1) \quad \text{for } a, b < N .$$

:::try fill
Fill in the table for $N = 4$ with this rule. Where does one have to begin?
+++ A hint
The last row has $a = N$. There $a \cdot 1 = 1$, so the rule is $N(b + 1) = (Nb) \cdot 1$.
+++ Another hint
Then do the row $3$, then $2$, then $1$.
+++ Ours
Row $4$: $4 \cdot 1 = 1$, $4 \cdot 2 = 1 \cdot 1 = 2$, and so on: $1, 2, 3, 4$. Row $3$: $3 \cdot 1 = 4$, then $3 \cdot 2 = 4 \cdot 4 = 4$, and always $4$. Row $2$: $2 \cdot 1 = 3$, $2 \cdot 2 = 3 \cdot 3 = 4$, $2 \cdot 3 = 4 \cdot 3 = 3$, and then $4$. Row $1$: $2$, then $2 \cdot 2 = 4$, then $4 \cdot 2 = 2$, then $4$.
$$\begin{array}{c|cccc} & 1 & 2 & 3 & 4 \\ \hline 1 & 2 & 4 & 2 & 4 \\ 2 & 3 & 4 & 3 & 4 \\ 3 & 4 & 4 & 4 & 4 \\ 4 & 1 & 2 & 3 & 4 \end{array}$$
:::

:::law From the last row upwards
For each $N \ge 1$ there is exactly one table on $1, \dots, N$ with $a \cdot 1 = a + 1$ for $a < N$, with $N \cdot 1 = 1$, and with $a(b + 1) = (ab)(a \cdot 1)$ for all $a$ and all $b < N$. In each of its rows except the last the numbers grow until they reach $N$. Then the row begins again from its first number.
:::

:::try upwards
Prove the law. Why does one never need a row that is not yet filled in?
+++ A hint
Show by going upwards that in row $a < N$ all numbers are larger than $a$.
+++ Ours
In the last row $N(b + 1) = (Nb) \cdot 1$, so it is $1, 2, \dots, N$. Let $a < N$, and let all rows below $a$ be filled in, with the property that in each row $q$ with $a < q < N$ all numbers are larger than $q$. Row $a$ begins with $a + 1$. If $ab = q$ is already found and larger than $a$, then $a(b + 1) = q(a + 1)$ is in the row $q$, which is filled in. If $q < N$, this number is larger than $q$. If $q = N$, it is $N(a + 1) = a + 1$, the first number of the row. So everything is determined, all numbers are larger than $a$, and the row grows until it reaches $N$ and then begins again.
:::

So the table is always there. But we have used the law only for $c = 1$. Does it hold for all $a, b, c$?

:::piece laver
:::

*Choose the number $N$.* Dark fields are large numbers. The line says in how many cases the law $a(bc) = (ab)(ac)$ fails. Press a row to see how long it is before it begins again.

:::try which
For which $N$ does the law hold? And how long is the first row, before it begins again?
+++ Ours
Among $N = 1, \dots, 32$ it holds for $1, 2, 4, 8, 16, 32$, and for no other. For these the first row has the length $1, 1, 2, 4, 4, 8$.
:::

[Richard Laver discovered these tables towards the end of the 1980s](https://en.wikipedia.org/wiki/Laver_table) and proved that the law holds exactly for the powers of $2$. Again a law has decided about numbers. But look at the lengths of the first row. For $N = 1, 2, 4, 8, \dots$ one finds
$$1, 1, 2, 4, 4, 8, 8, 8, 8, 16, 16, 16, 16, \dots$$
They are powers of $2$ and never become smaller. Do they grow for ever? After the first $16$ one may calculate as long as one likes, and always finds $16$ again.

[Laver proved that they do grow beyond every bound](https://johncarlosbaez.wordpress.com/2026/12/20/shelves-and-the-infinite-2/). But his proof assumes the existence of a set of such monstrous size that the usual axioms of mathematics do not give it. Randall Dougherty showed that the first table whose first row has the length $32$, if there is one, is unimaginably large: the number of doublings one needs is so large that no tower of powers written on all the paper in the world comes near it. And in December 2026 [Boyang Hu announced](https://hexagonmath.org/pdf/2612.03816v1), with a proof checked by computer, that the growth cannot be proved from the usual axioms, unless these contradict themselves.

One law, one element. The question is about finite tables that a child can fill in, one field after the other. And if the announcement stands, the axioms on which the rest of mathematics is built do not give the answer. *What follows from a law in a table may be more than anyone can derive from everything we usually assume.*

:::answer 2
**What does it mean to satisfy a law?** You have seen laws that decide about sizes, that forbid finite tables, that a rope demands. What do they have in common?
:::

# What school does not say
@ Are the laws that we learnt enough?

So far we began with a law and asked for tables. Now let the table be given, the best known of all: the numbers $1, 2, 3, \dots$ with addition, multiplication and powers. At school one learns laws for them:
$$\begin{aligned} & x + y = y + x, \quad (x + y) + z = x + (y + z), \\ & xy = yx, \quad (xy)z = x(yz), \quad 1x = x, \\ & x(y + z) = xy + xz, \\ & x^1 = x, \quad 1^x = 1, \quad x^{y + z} = x^y x^z, \\ & (xy)^z = x^z y^z, \quad (x^y)^z = x^{yz} . \end{aligned}$$
These are eleven. Everything that one ever simplifies at school is a chain with them. *Does every law that is true for all these numbers follow from them?*

First without powers.

:::try expand
Take two expressions made with letters, $1$, $+$ and $\cdot$ only. Suppose that they have the same value for all positive whole numbers. Show that a chain of school laws leads from one to the other.
+++ A hint
Multiply everything out. What can still be different?
+++ Another hint
Two different polynomials cannot agree for all positive whole numbers. Try to see it for one letter first.
+++ Ours
With the laws one can multiply out, until each expression is a sum of products of letters, or $1$, and collect equal products. So each becomes a polynomial with positive whole coefficients. The order of the terms can be changed as one likes.

If the values are always the same, so are the polynomials. For one letter, the difference of the two would be a polynomial with infinitely many zeros, and so it is $0$. For several letters, sort the difference by powers of the last one. For fixed values of the others it is a polynomial in the last letter with infinitely many zeros, so each of its coefficients is $0$ for these values. The coefficients have one letter less. By going on in this way one sees that all are $0$.

So both expressions lead to the same sorted sum, and together the two chains give one.
:::

So for $+$ and $\cdot$ school has told us everything. With powers nobody doubted it either. The question whether the eleven laws are enough became known as [Tarski's high school algebra problem](https://en.wikipedia.org/wiki/Tarski%27s_high_school_algebra_problem). The answer came in 1981, from Alex Wilkie. To write it down we use four abbreviations:
$$P = 1 + x, \quad Q = 1 + x + x^2, \quad R = 1 + x^3, \quad S = 1 + x^2 + x^4 .$$
Then for all positive whole numbers $x$ and $y$
$$(P^y + Q^y)^x \cdot (R^x + S^x)^y = (P^x + Q^x)^y \cdot (R^y + S^y)^x .$$

:::try wilkie
Show that this is true.
+++ A hint
Divide $R$ by $P$, and $S$ by $Q$.
+++ Ours
$1 + x^3 = (1 + x)(1 - x + x^2)$ and $1 + x^2 + x^4 = (1 + x + x^2)(1 - x + x^2)$. Put $U = 1 - x + x^2$, which is a positive whole number. So $R = PU$ and $S = QU$. Then
$$R^x + S^x = U^x(P^x + Q^x), \quad R^y + S^y = U^y(P^y + Q^y) .$$
Take the first to the power $y$ and the second to the power $x$. On the left side we get $(P^y + Q^y)^x (P^x + Q^x)^y \cdot U^{xy}$, and on the right side the same.
:::

A schoolbook proof. But it uses a *minus*. The number $1 - x + x^2$ cannot be written with $1$, $+$, $\cdot$ and powers, and so the proof is no chain with the eleven laws. Is there another one? Wilkie proved that there is none. We know what that requires: a table in which the eleven laws hold and this one does not.

:::piece school
:::

*A world with twelve things.* It has three operations, written $+$, $\cdot$ and a power. Its first four things are called $1, 2, 3, 4$, and it knows no larger number, so that $3 + 1 = 4$ and $4 + 1 = 4$. Eight more things are called $a$ to $h$. Choose $x$ and $y$, and follow both sides of Wilkie's equation.

:::try find
Find the pair $x$, $y$ for which the two sides are different. Why must $x$ be one of the letters?
+++ A hint
Among the things $1, 2, 3, 4$ there is something that can play the part of $1 - x + x^2$.
+++ Ours
There is exactly one such pair: $x = a$ and $y = e$. The left side is $h$ and the right side is $4$. A computer has tested all $144$ pairs, and that the eleven laws hold in this world, for each choice of things.

If $x$ is a number of this world, say $2$, then $U = 1 - 2 + 4 = 3$ is a number that one can write down without a minus. For $x = 2$ we have $R = 9$ and $PU = 3 \cdot 3 = 9$, and that $1 + 2^3 = (1 + 2) \cdot 3$ is a sentence about numbers without letters. It follows from the school laws, by multiplying out. So it holds in every world with these laws, and then the proof above goes through. But for the letter $a$ nothing in this world does the work of $1 - a + a^2$.
:::

The first table that showed it had $59$ things. [Ruben Gurevič gave it in 1985](https://www.math.uwaterloo.ca/~snburris/htdocs/MYWORKS/PREPRINTS/saga.pdf). In the following years others found smaller ones, and Stanley Burris and Karen Yeats the one with twelve that you have in the hand. In 2026 [Bernardo Subercaseaux and Benjamin Przybocki](https://arxiv.org/abs/2608.08421) had a computer prove that eleven are not enough.

Could one simply add Wilkie's equation as a twelfth law? Then a thirteenth is missing. Gurevič proved in 1990 that *no finite list of laws is enough* for the numbers with addition, multiplication and powers. What is true for all numbers is one thing. What follows from the laws that one has written down is another.

:::try limits
A last question about what a law can say. The laws with one operation that a table satisfies also hold in its closed parts, and for pairs. Show that no list of laws in $+$, $\cdot$, $0$, $1$ describes exactly the fields, that is, the worlds in which one can divide by everything except $0$.
+++ A hint
Laws survive when one goes over to pairs.
+++ Ours
Suppose that there is such a list. The rational numbers satisfy it. Then the pairs $(u, v)$ of rational numbers with calculation in each place satisfy it too. So they would have to be a field. But $(1, 0) \cdot (0, 1) = (0, 0)$, although neither factor is zero. In a field this does not happen. So there is no such list.
:::

:::read R:dev.alg.laws.preserved.none-and-some | What does a law survive?
Parts, images and products, and the statements that get lost on the way.
:::

# Your turn
@ What does it mean to satisfy a law?

Four problems. In each you have to decide whether to look for a chain, for a table, or for something to count.

:::try derive
*Back to the middle.* The law is $(xy)(yz) = y$. Show that $y\big((yz)w\big) = yz$ follows, for all $y, z, w$. What does it say in the picture with the arrows?
+++ A hint
Write the first $y$ as $(xy)(yz)$, with any $x$ you like.
+++ Ours
$$y\big((yz)w\big) = \big((xy)(yz)\big)\big((yz)w\big) = yz .$$
The second step is the law again, with $xy$, $yz$ and $w$ in the places of $x$, $y$ and $z$: the thing in the middle is $yz$. In the picture: from $y$ to $(yz)w$ there is the way over $yz$, since $y \to yz \to (yz)w$. And there is only one way.
:::

:::try rows
*First and last.* A table with at least one element satisfies $xx = x$, $(xy)z = x(yz)$ and $xyx = x$. Show that its elements can be put into the fields of a rectangle, each field with exactly one element, so that $xy$ lies in the row of $x$ and in the column of $y$. How many essentially different tables with $n$ elements are there?
+++ A hint
Show first that $xyz = xz$.
+++ Another hint
Choose an element $e$. Let $xe$ name the row of $x$, and $ex$ its column.
+++ Ours
Brackets do not matter. By the third law $x(yz)x = x$ and $zxz = z$. So $xz = (xyzx)z = xy(zxz) = xyz$.

Fix $e$. Send $x$ to the pair $(xe, ex)$. From the pair one gets $x$ back, since $(xe)(ex) = xex = x$. And each pair $(ue, ev)$ occurs: for $x = uv$ we have $xe = uve = ue$ and $ex = euv = ev$. So the elements correspond exactly to the pairs. Finally $(xy)e = xe$ and $e(xy) = ey$. So $xy$ has the row of $x$ and the column of $y$.

Conversely each rectangle gives such a table. It is known, up to names, if one knows the numbers of rows and of columns. So for $n \ge 1$ there are as many different tables as $n$ has positive divisors. For $n = 5$ there are two: $xy = x$ and $xy = y$.
:::

:::try clock
*A law on a clock.* On the remainders by $n$ let $x * y = \alpha x + \beta y$, with two fixed whole numbers $\alpha$ and $\beta$. For which $\alpha$ and $\beta$ does $x * (y * x) = y$ hold? Show that there is such a table for each $n \ge 1$. For which primes $n$ is there one with $x * y \neq y * x$ for some $x$ and $y$?
+++ A hint
Calculate $x * (y * x)$, and compare the coefficients of $x$ and of $y$.
+++ Another hint
$\alpha = -\beta^2$ and $\alpha\beta = 1$. So $\beta^3 = -1$. Write $\beta = -\gamma$.
+++ Ours
$x * (y * x) = \alpha x + \beta(\alpha y + \beta x) = (\alpha + \beta^2)x + \alpha\beta y$. For all $x$ and $y$ this is $y$ exactly if $\alpha + \beta^2 = 0$ and $\alpha\beta = 1$ modulo $n$. (Put $x = 1, y = 0$ and $x = 0, y = 1$.) So $\alpha = -\beta^2$ and $\beta^3 = -1$.

For $\beta = -1$ and $\alpha = -1$ this holds for every $n$: $x * y = -x - y$.

This table is commutative. In general the table is commutative exactly if $\alpha = \beta$, so $-\beta^2 = \beta$, and as $\beta$ has an inverse, $\beta = -1$. So we look for $\gamma = -\beta$ with $\gamma^3 = 1$ and $\gamma \neq 1$ modulo a prime $n$. Such a $\gamma$ has the order $3$, so $3$ divides $n - 1$. And if $3$ divides $n - 1$, there is one, by [Cauchy's theorem](A:grp.actions.cauchy). So the answer is: for the primes $n = 7, 13, 19, 31, \dots$ that leave the remainder $1$ when divided by $3$. For $n = 7$ one can take $\gamma = 4$, so $\beta = 3$ and $\alpha = 5$.
:::

:::try onlythird
*What the rope does not demand.* A table satisfies $aa = a$, $a(ab) = b$ and $a(bc) = (ab)(ac)$. Does $(ab)c = a(bc)$ follow? Does $ab = ba$ follow? Which of the three laws follows from the other two?
+++ A hint
For the first question three colours are enough. For the second take five.
+++ Another hint
For the last question look for tables with two or three elements. The simplest ones have $ab = b$, or $ab$ depends on $b$ only.
+++ Ours
With $ab = 2a - b$ modulo $3$ we have $(0 \cdot 1) \cdot 2 = 2 \cdot 2 = 2$, but $0 \cdot (1 \cdot 2) = 0 \cdot 0 = 0$. So the brackets matter. For three colours $ab = ba$ holds. Modulo $5$ it does not: $0 \cdot 1 = -1 = 4$ and $1 \cdot 0 = 2$.

None of the three follows from the other two.

- *Without the first.* On $\{0, 1\}$ let $ab = 1 - b$. Then $a(ab) = b$. And $a(bc) = c = (ab)(ac)$. But $00 = 1$.
- *Without the second.* On $\{0, 1\}$ let $ab = a$. Then $aa = a$, and $a(bc) = a = (ab)(ac)$. But $0(01) = 0$, not $1$.
- *Without the third.* Take a company of seven, each two with a third. It satisfies $aa = a$ and $a(ab) = b$. Let $1, 2, 3$ be a group of three, and $4$ a person outside it. With the seven groups $123, 145, 167, 246, 257, 347, 356$ we have $4(12) = 43 = 7$, but $(41)(42) = 5 \cdot 6 = 3$.
:::

## Still open

*Is there a first row of length $32$?* From the assumption of a monstrous set it follows that there is one. Without it nobody has a proof that the lengths of Laver's first rows ever pass $16$.

*How small can it be?* The finite table that separates the last pair of laws has $105$ elements today. The first one, three weeks earlier, had $377$. Nobody knows the smallest.

*Worlds of school.* There are finite worlds that satisfy the eleven laws of school but not everything that is true for the positive whole numbers. One would like to recognise them. [In autumn 2026 it was still unknown](https://arxiv.org/abs/2609.16922) whether there is a method that decides this for every given finite table.

:::answer 3
**What does it mean to satisfy a law?** Write your answer so that somebody understands it who has never seen a table without numbers in it.
:::

:::ours
A law is an equation between two recipes. A table satisfies it if both recipes give the same result, whatever one puts in. This is a demand on all insertions at once, and that is why a short sentence can weigh so much: it can force the number of elements to be a square, or forbid every finite table with more than one element.

What does a law say about other laws? If a chain of replacements leads from one side to the other, the new law holds wherever the old ones hold, and nobody has to look at a table again. If no such chain exists, there is a table in which the old laws hold and the new one fails. The expressions themselves supply it, with nothing equal that does not have to be equal. It may be infinite, and finite ones may not be enough.

So satisfying a law is not a property of the letters. It is a relation between two worlds, that of the expressions and that of the things. A table is one place in which the expressions get values. A law is what cannot be told apart there. Where the laws come from is another matter: we may invent them, a rope may demand them, or we may read them off the numbers. And then we can never be sure that we have written down all of them.
:::
