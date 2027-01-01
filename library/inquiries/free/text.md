title: Only one way there
question: When does the end know the whole way?
design: free
needs: whole numbers and remainders; multiplying tables of numbers (matrices) helps in one place; polynomials; sine and cosine
colour: #54560f
form: chapters

# One past
@ Can one see at the end what was done?

Somebody writes down two numbers, $1$ and $1$. Then they take steps in secret. There are only two kinds of step:

$$\begin{aligned} a:&\quad \text{add the second number to the first}, \\ b:&\quad \text{add the first number to the second}. \end{aligned}$$

They take as many steps as they like, in any order. Then they show you the two numbers that they have now: $(17, 12)$.

:::piece pairs
:::

*Try to come to the pair that is wanted.* A step that goes wrong can be taken back. When you have found one way, ask yourself whether there is another one.

:::try last
Look only at the pair $(17, 12)$. Which step was the last one? How do you know?
+++ A hint
All numbers in this game are positive. What is larger after the step $a$?
+++ Ours
It was $a$. After $a$ the first number is the old first number plus the second one, so it is larger than the second. After $b$ the second number is larger. In $(17, 12)$ the first number is larger. So the last step was $a$, and before it the pair was $(5, 12)$.
:::

So the end betrays the last step. And then the end before it betrays the one before it. From $(17,12)$ we go back to $(5,12)$, $(5,7)$, $(5,2)$, $(3,2)$, $(1,2)$, $(1,1)$.

Let us write down what we find in the order in which we find it: the last step first. The history of $(17,12)$ is $abbaab$. We shall always write histories like this, *from the last step back*. So the letter on the right is the step that was taken first.

:::try every
For which pairs of positive whole numbers is there a history that begins with $(1,1)$? Show that no pair has two.
+++ A hint
What happens to common divisors of the two numbers in a step?
+++ Another hint
Go back from any pair. Why does this come to an end, and where?
+++ Ours
A common divisor of $x$ and $y$ also divides $x + y$, and a common divisor of $x + y$ and $y$ also divides $x$. So a step does not change the common divisors. At the beginning $1$ is the only positive one. So only pairs without a common divisor larger than $1$ can appear.

All these do appear. Take such a pair. If its numbers are different, subtract the smaller from the larger. The numbers stay positive, and their sum gets smaller, so this cannot go on for ever. It ends when the two numbers are equal. As they still have no common divisor larger than $1$, both are $1$. Read backwards, this is a history.

There is only one. If the pair is not $(1,1)$, the larger number tells the last step, and so the pair before it. If two histories led to the same pair, they would have the same last step, the same step before it, and so on. In the end one of them would perhaps have steps left when the other is at $(1,1)$. But no step leads to $(1,1)$, since after a step the two numbers are different.
:::

:::law One past
Let $x$ and $y$ be positive whole numbers whose greatest common divisor is $1$. Then exactly one history leads from $(1,1)$ to $(x,y)$.
:::

To go back like this is an old art. To subtract the smaller number from the larger again and again is [the algorithm of Euclid](A:nt.division.euclid) for the greatest common divisor. Usually one keeps its last line and throws the rest away. But the rest is the whole story.

:::try rows
(a) How many different pairs can one have after exactly $n$ steps? (b) Add up all the numbers in all these pairs. What is the sum? (c) What is the largest number that can stand in a pair after $n$ steps?
+++ A hint
For (b), let $x + y = s$. What are the sums of the two pairs that come from $(x,y)$?
+++ Another hint
For (c), what do you get if you take $a$ and $b$ by turns?
+++ Ours
(a) There are $2^n$ histories with $n$ steps, and no two of them lead to the same pair. So there are $2^n$ pairs.

(b) From $(x,y)$ come $(x+y, y)$ and $(x, x+y)$. Their sums together are $3x + 3y$. So the sum of everything is three times as large after each step. It begins with $2$, so it is $2 \cdot 3^n$ after $n$ steps.

(c) Let $F_1 = F_2 = 1$, and let each further number be the sum of the two before it: $1, 1, 2, 3, 5, 8, \dots$ Then the largest number is $F_{n+2}$. For by turns one gets $(1,1), (2,1), (2,3), (5,3), \dots$ And one cannot get more. We show that after $n$ steps the larger number is at most $F_{n+2}$ and the smaller one at most $F_{n+1}$. This is true for $n = 0$. In a step the new larger number is the sum of the two old ones, so at most $F_{n+2} + F_{n+1} = F_{n+3}$. The new smaller number is one of the old ones, so at most $F_{n+2}$.
:::

:::try fractions
Make a list of all positive fractions such that none is missing and none occurs twice, not even in another form such as $\frac24$ and $\frac12$.
+++ Ours
Write the pair $(x,y)$ as the fraction $\frac xy$. Each positive fraction can be written in lowest terms in exactly one way, and then it belongs to exactly one history. So write down first the fraction with no step, then the two with one step, then the four with two steps, and so on:
$$\tfrac11, \quad \tfrac21, \tfrac12, \quad \tfrac31, \tfrac23, \tfrac32, \tfrac13, \quad \dots$$
:::

This list is named after Neil Calkin and Herbert Wilf, who described it in $2000$, with the two numbers exchanged.

:::answer 0
A pair of numbers knew its whole past. **When does the end know the whole way?** What was it that made this possible here?
:::

# Two readers
@ What if the steps are made of other steps?

Now a history is written on a strip of paper as a text, for example $ababa$. The writer is in a hurry. Instead of single letters they have stamps, and each stamp prints a word, which may also be a single letter. We call these printed words *bricks*. Say the bricks are $a$, $ab$ and $ba$. You see only the text, without gaps. Can you see which stamps were used?

:::try tworead
Find a text that can be put together from the bricks $a$, $ab$, $ba$ in two ways.
+++ Ours
The text $aba$ is $a \cdot ba$ and also $ab \cdot a$.
:::

So these bricks forget. The single letters $a$ and $b$ remember everything, but words that are made of them may not. How can one find out?

:::piece bricks
:::

*Two readers lay the same text with bricks, one above, one below. Can you bring both to the same end, although they begin with different bricks?* After each brick the piece shows what sticks out.

:::try start
(a) Suppose that no brick is the beginning of another one. Show that no text can be read in two ways. (b) The bricks $a$, $ab$, $bb$ do not have this property. Show that they remember all the same.
+++ A hint
For (b), read from the other end.
+++ Ours
(a) Suppose that a text is read in two ways. As long as the two readings use the same bricks, take these away. Then the first bricks are different. Both stand at the beginning of the same text, so the shorter is the beginning of the longer one. This was excluded. It can also not happen that one reading is used up and the other is not, since bricks are not empty.

(b) No brick is the *end* of another one: $a$ is not the end of $ab$ or $bb$, and of the two longer ones, which have equally many letters, neither is the end of the other. So the same argument works from the right.
:::

The bricks $a$, $ab$, $bb$ are strange. Read the text $abbbb\dots$ from the left. Was the first brick $a$ or $ab$? You cannot tell until you have seen how many letters $b$ there are. With an even number it was $a$, with an odd one $ab$. The way is known at the end, *but only at the very end*.

:::try remnants
Find a method that decides for each finite list of different bricks, after finitely many steps, whether some text can be read in two ways.
+++ A hint
Let the reader who is behind always lay the next brick. Then one is ahead by some letters. What does the rest of the game depend on?
+++ Another hint
What can stick out? Compare it with the bricks.
+++ Ours
Take a text with two readings, and take away equal bricks at the beginning. Then the readings begin with different bricks. Lay these two, and from then on let always the reader who is behind lay the next brick, until both rows are equally long for the first time. The reader who is behind still has a brick, because the text is not yet at its end. So the two rows become equally long at the latest at the end of the text. Perhaps it happens earlier. Then this first part of the text already has two readings, and we need no more.

The rest of the game depends only on the letters that stick out, not on what lies before them. After the first two bricks the end of the longer one sticks out. After each further brick it is a part of what stuck out before, or the end of the new brick. So what sticks out is always the end of some brick, and there are only finitely many possible remnants.

Begin with all remnants that can appear after the first two bricks, which are different and fit together. For each of them, try each brick for the reader who is behind, and write down the new remnants. As soon as nothing new appears, the list is complete. A text with two readings exists exactly if the empty remnant is in the list.
:::

This method was published by August Sardinas and George Patterson in $1953$. It needs no luck and no idea.

## Only two bricks

With three bricks $a$, $ab$, $ba$ the two readings of $aba$ look like an accident. With two bricks there are no accidents.

:::try onlytwo
Find two different bricks for which a text can be read in two ways. Find a few more such pairs. What do they have in common?
+++ Ours
For example $a$ and $aa$, or $ab$ and $abab$, or $abab$ and $ababab$. In each pair both bricks are repetitions of one and the same word.
:::

If two *different* bricks $u$ and $v$ are repetitions of one word, of course they forget: then $u|v$ and $v|u$ are two readings of the same text. The surprise is that nothing else can happen.

:::law Two bricks
Let $u$ and $v$ be two words that are not empty. If some text can be put together from the bricks $u$ and $v$ in two different ways, then $u$ and $v$ are repetitions of one word.
:::

:::try twobricks
Prove it.
+++ A hint
We may take it that one reading begins with $u$ and the other one with $v$. Let $u$ be the shorter one. What does $v$ look like?
+++ Another hint
Write $v = uw$. Now read the text with the bricks $u$ and $w$.
+++ A third hint
Use induction on the number of letters that $u$ and $v$ have together. Where have you seen this kind of argument before?
+++ Ours
Take away equal bricks at the beginning of the two readings until the first bricks are different. This must happen, for if one reading were used up first, the other one would have bricks left without letters. So one reading begins with $u$ and the other one with $v$. Let $u$ be at most as long as $v$. As both stand at the beginning of the same text, $v = uw$ with some word $w$.

If $w$ is empty, then $u = v$, and there is nothing to prove.

If $w$ is not empty, write $uw$ for each brick $v$ in both readings. Now the text is read with the bricks $u$ and $w$. If $w = u$, then $v = uu$, and both are repetitions of $u$. So let $w$ and $u$ be different. Take away the first $u$ on both sides. The reading that began with $v$ now begins with $w$. The other one is not empty now, since the text is the same. Its next brick was $u$ or $v = uw$, so it begins with $u$. So these are two different readings of a text with the bricks $u$ and $w$. Together $u$ and $w$ have fewer letters than $u$ and $v$, since $u$ is not empty. By induction both are repetitions of one word, and so is $v = uw$.
:::

This is once more the algorithm of Euclid! With numbers, one takes the smaller from the larger. Here one takes the shorter word away from the beginning of the longer one. If the bricks forget, this must always go on until two equal words are left. Say that a word $t$ *divides* a word if this word is a repetition of $t$. Let $v = uw$ with a word $w$ that is not empty. Then the words that divide both $u$ and $v$ are the same as those that divide both $u$ and $w$: if $u$ is $i$ times $t$ and $v$ is $j$ times $t$, then $j > i$, and $w$ is $j - i$ times $t$. If $t$ divides $u$ and $w$, it divides $v = uw$. So the word that is left at the end divides both bricks, and every word that divides both bricks divides it too. *It is the greatest common divisor of the two bricks.*

:::try commute
Two words that are not empty satisfy $uv = vu$. What follows? And how can one test in one line whether two bricks forget?
+++ Ours
If $u = v$, both are repetitions of $u$. If $u$ and $v$ are different, then $uv = vu$ is a text with two readings, and by the law both are repetitions of one word. Therefore two *different* bricks forget exactly if $uv = vu$. One has to write only two words side by side and compare. (An empty word is no brick. It satisfies $uv = vu$ with every word $v$.)
:::

So two different bricks either remember everything, or they do not even remember which of the two came first.

:::found
With $1$ and $1$ the larger number betrays the last step. With bricks, one looks at what sticks out. For two bricks there is only one way to forget: both repeat the same word.
:::

# The twenty-seventh step
@ What if the last step cannot be seen?

Here are two machines for numbers. The first one divides by two. The second one divides by two and adds one.

$$D \colon x \mapsto \tfrac x2, \qquad T \colon x \mapsto \tfrac x2 + 1 .$$

Somebody lets a number run through these machines, now through one, now through the other. This time you may do more than see one end: you may send in as many different numbers as you like and see what becomes of each. So you know the whole map. Do you know the way?

:::try halves
Both machines keep the numbers from $0$ up to, but not including, $2$ in this part of the line. Where do they carry it? Show that two different histories never give the same map.
+++ A hint
Look at the pictures of this part of the line. Do they have a point in common?
+++ Another hint
Can a history with at least one step change nothing?
+++ Ours
$D$ carries the numbers $0 \le x < 2$ onto $0 \le x < 1$, and $T$ carries them onto $1 \le x < 2$. The two parts have no point in common. So one sees the last step: send in $0$ or any other number from this part and look on which side it comes out. As one can undo both $D$ and $T$, one then knows the map without the last step, and so on.

One of the two histories could be used up first. Then the rest of the other one would be a map that changes nothing. But each step brings any two different numbers closer together, to half of their distance.
:::

So again the end shows the last step, by the place where things lie. Send in the number $0$. What comes out has the way written in it, with binary digits, $0$ for $D$ and $1$ for $T$. For example, $TDT$ carries $0$ to $1$, then to $\frac12$, then to $1 + \frac14$, and this is $1.01$ in binary digits. One only has to know how many steps there were.

## Machines that overlap

Now let the machines multiply by other numbers,

$$D \colon x \mapsto \lambda x, \qquad T \colon x \mapsto \mu x + 1,$$

with $\lambda$ and $\mu$ between $0$ and $1$.

:::try interval
Suppose that $\lambda + \mu \le 1$. Show that two different histories never give the same map.
+++ A hint
Which number does $T$ leave where it is? Take the line from $0$ to there.
+++ Ours
$T$ leaves $p = \frac{1}{1-\mu}$ where it is, since $\mu p + 1 = p$. Take the part $0 \le x < p$. $D$ carries it onto $0 \le x < \lambda p$, and $T$ onto $1 \le x < p$. As $\lambda \le 1 - \mu$, we have $\lambda p \le 1$. So the two pictures have no point in common, and both lie in the part from which we began. The rest is as before. Each step makes the distance between any two different numbers smaller, so no history with at least one step changes nothing.
:::

And if $\lambda + \mu > 1$? Then the two pictures overlap. *A number in the common part does not betray the last step.* Does this mean that the machines forget?

:::try golden
Let $g = \frac{\sqrt5 - 1}{2} = 0.618\dots$ This number satisfies $g^2 + g = 1$. Take $\lambda = \mu = g$. Find two different histories with the same map. Three steps are enough.
+++ A hint
Calculate the maps of $TDD$ and of other histories with three steps. Remember that the letter on the right acts first.
+++ Ours
$TDD$ carries $x$ first to $g^2x$ and then to $g^3x + 1$. $DTT$ carries $x$ to $gx + 1$, then to $g^2x + g + 1$, then to $g^3x + g^2 + g$. As $g^2 + g = 1$, this is the same.
:::

So these machines forget after three steps. But an overlap alone is no proof.

:::try thirds
Let $\lambda = \mu = \frac23$. The two pictures overlap widely. Show that these machines remember everything all the same.
+++ A hint
Why must two histories with the same map have the same number of steps? What does a history with $n$ steps make of $0$?
+++ Another hint
Subtract the results of the two histories, multiply by a power of $3$, and look at the remainder on division by $3$.
+++ Ours
A history with $n$ steps multiplies all distances by $\left(\frac23\right)^n$. So if two histories have the same map, they have the same number of steps.

A letter $T$ adds $1$, and if there are $k$ letters to its left, this $1$ is multiplied by $\left(\frac23\right)^k$ later. So the map adds the sum of these numbers for all letters $T$. For two histories with the same map we subtract the two sums. We get
$$\delta_0 + \delta_1 \cdot \tfrac23 + \delta_2 \cdot \left(\tfrac23\right)^2 + \dots = 0 .$$
Here $\delta_k$ is $0$ if the two histories have the same letter in this place, and otherwise $1$ or $-1$. Suppose that the histories are different, and let $K$ be the last place with $\delta_K \ne 0$. Multiply by $3^K$. All terms before the last one are now multiples of $3$, and the last one is $2^K$ or $-2^K$. So $2^K$ is a multiple of $3$, and that is false.
:::

Here the two pictures of this part of the line overlap, and so they do not show the last step. It is a remainder that proves it. Now take other machines.

:::piece machines
:::

*Each row shows where all histories with so many steps carry the part $0 \le x < \frac1{1-\mu}$ of the line. The left end of a bar belongs to it, the right end does not. A bar that is too narrow to be seen has a small arrow above it. Choose the numbers $\lambda$ and $\mu$, and write two histories below.*

Take $\lambda = \frac23$ and $\mu = \frac35$. Together they are more than $1$, so the bars overlap, and with each further step they lie more thickly on one another. But for two histories to give the same map it is not enough that their bars overlap. The bars must be *exactly* the same.

:::try slopes
Show for $\lambda = \frac23$ and $\mu = \frac35$: if two histories give the same map, then $D$ occurs equally often in both, and so does $T$.
+++ Ours
A history with $i$ times $D$ and $j$ times $T$ multiplies all distances by $\left(\frac23\right)^i\left(\frac35\right)^j$. The numerator is $2^i 3^j$, and the denominator is $3^i5^j$. After cancelling, the power of $2$ is still $2^i$, and the power of $5$ is $5^j$. So the number tells $i$ and $j$.
:::

One can let a computer try. With ten steps there are $1024$ histories, and all maps are different. With twenty steps there are more than a million, and all are different. With twenty-six steps there are $67\,108\,864$, and still no two are the same. One begins to believe that these machines remember.

Then, with twenty-seven steps, each history on two lines:

$$\begin{gathered} DTTTTTTTTTTDDT \\ DDTDDDDDDDDDD \\ \text{and} \\ TTDDDDDDTTDDTD \\ TDTDDTTDDTDTT \end{gathered}$$

Both multiply by $\frac{32768}{6591796875}$ and add $\frac{242996824}{146484375}$. They are the same map. So these machines forget after all, and up to the twenty-sixth step one could not notice it. (This example is in a paper by [Julien Cassaigne and François Nicolas](https://arxiv.org/abs/0808.3112). They took it from work by Paweł Gawrychowski, Marin Gutan and Andrzej Kisielewicz.)

For bricks we had a method that always comes to an end, since only finitely many things could stick out. Here no such list is known. So the question is: *given two fractions $\lambda$ and $\mu$, do the machines forget?* Now $\lambda$ and $\mu$ may be any fractions, also larger than $1$ or negative. Cassaigne and Nicolas know only methods that need not come to an end. They also cite a result of Cassaigne, Tero Harju and Juhani Karhumäki: a method for all these pairs of machines would answer the same question for any two tables $\begin{pmatrix} p & q \\ 0 & r \end{pmatrix}$ of fractions, and that question they count among the open ones. If one finds two different histories with the same map, the answer is yes. If one finds none after a million years, one knows nothing.

:::answer 1
**When does the end know the whole way?** What proves that it does? What proves that it does not? And what proves nothing?
:::

:::found
Let $\lambda$ and $\mu$ be different from $0$, and let the machines carry a part of the line with at least one point into itself. If the two pictures of this part do not meet, the map shows the last step, if there was one. And every history with at least one step changes something, since its picture of this part leaves out the picture under the other machine. As the steps can be undone, the map then shows everything. If the pictures meet, this proves nothing. Two histories may still never agree, as with $\frac23$ and $\frac23$, or agree only after twenty-seven steps.
:::

# Steps back
@ What if a step can be undone?

So far the steps went only forward. Now let us allow to take steps back. The two numbers may then be zero or negative. We write $A$ and $B$ for the steps back,

$$A \colon (x,y) \mapsto (x - y,\ y), \qquad B \colon (x,y) \mapsto (x,\ y - x) .$$

Of course now many ways lead to the same end: one can always go one step and back again. Such a detour leaves no trace. So from now on a *history* is a word in $a, A, b, B$ in which no letter stands beside its own opposite. All detours are cut out. Does the end now know the way?

:::read R:dev.grp.free.reduced-words.dead-ends | Does it matter in which order one cancels?
Perhaps two people who cut out the detours in different orders are left with different words. There it is shown that this cannot happen.
:::

:::try around
Begin with $(1,0)$. Find a history with at least one step $b$ or $B$ that comes back to $(1,0)$.
+++ A hint
You want to walk around the point $(0,0)$.
+++ Another hint
From $(1,0)$ a step $b$ leads to $(1,1)$. How do you come to $(0,1)$ and to $(-1,1)$?
+++ Ours
The pairs $(1,0)$, $(1,1)$, $(0,1)$, $(-1,1)$, $(-1,0)$, $(-1,-1)$, $(0,-1)$, $(1,-1)$, $(1,0)$ belong to the steps $b, A, A, b, b, A, A, b$. From right to left and from left to right this is the same: $bAAbbAAb$. No letter stands beside its opposite.
:::

Does this walk bring *every* pair back? No: it carries $(0,1)$ to $(4,1)$. But do $A$ four times more, and that is repaired, while $(1,0)$ stays where it is. So $AAAAbAAbbAAb$ is a history with twelve steps that brings everything back. With steps of one, the end does not know the way.

The pair $(1,0)$ may be a beginning, or the end of a walk around zero. The larger number no longer betrays the last step. For example, $(-1,2)$ becomes $(1,2)$ by the step $a$, but the second number is still the larger one.

What went wrong is easy to see. If $x$ and $y$ have different signs, then $|x + y|$ is *smaller* than the larger one of $|x|$ and $|y|$. So the number that the step has changed need not be the larger one afterwards. Can one prevent this?

## Longer steps

Make the steps longer. Let $m$ be a positive number, not necessarily a whole one, and let

$$\begin{aligned} a:&\ (x,y) \mapsto (x + my,\ y), \\ A:&\ (x,y) \mapsto (x - my,\ y), \\ b:&\ (x,y) \mapsto (x,\ y + mx), \\ B:&\ (x,y) \mapsto (x,\ y - mx) . \end{aligned}$$

Look at $m = 2$ first. If $|x| < |y|$, the steps $a$ and $A$ make $x$ the larger one of the two, without its sign, even if it passes over zero.

:::piece home
:::

*Press on a point.* The piece goes back from it, and in each step it makes the larger of the two numbers smaller, both taken without their signs, until this is no longer possible. The place where it ends we call the *home* of the point. The green points have their home on the line from left to right, the blue ones on the line from below to above, and the white ones on a diagonal.

:::try visible
Let $m = 2$. (a) Suppose that $|x| < |y|$. Show that after a step $a$ or $A$ the first number is the larger one, without its sign. (b) Now let $x$ and $y$ be whole numbers, both different from $0$, and $|x| \ne |y|$. Show that exactly one of the four steps makes $|x| + |y|$ smaller. (c) Where does it end, if one always takes this step?
+++ A hint
For (a), how small can $|x + 2y|$ be?
+++ Ours
(a) $|x \pm 2y| \ge 2|y| - |x| > 2|y| - |y| = |y|$.

(b) Let $|x| > |y|$. The steps $b$ and $B$ change $y$ to $y \pm 2x$, and by (a), with $x$ and $y$ exchanged, $|y \pm 2x|$ is larger than $|x|$ and so larger than $|y|$. Of $a$ and $A$ one goes the same way as the sign of $x$ and makes $|x|$ larger. The other one goes against it and gives $\big||x| - 2|y|\big|$. As $0 < |y| < |x|$, the number $|x| - 2|y|$ lies between $-|x|$ and $|x|$. So $|x|$ becomes smaller. If $|y| > |x|$, exchange the two.

(c) The sum $|x| + |y|$ is a whole number and cannot get smaller for ever. So at some time $x = 0$ or $y = 0$ or $|x| = |y|$. As before the greatest common divisor $d$ never changes. So the way ends at one of the eight points
$$(\pm d, 0), \quad (0, \pm d), \quad (\pm d, \pm d) .$$
:::

:::try mod4
Which pairs can one reach from $(1,0)$ with steps of two, forward and back?
+++ A hint
Try some. Look at the second number, and at the first one on division by $4$.
+++ Another hint
You have found a rule for all pairs that you reached. For the other direction take a pair that satisfies the rule, and go home from it.
+++ Ours
Exactly the pairs $(x,y)$ without a common divisor larger than $1$ in which $y$ is even and $x$ leaves the remainder $1$ on division by $4$.

At the beginning this is so. A step $b$ or $B$ adds an even number to $y$. A step $a$ or $A$ adds $2y$ or $-2y$ to $x$, and this is a multiple of $4$ if $y$ is even. So it always stays so.

Now let a pair satisfy the rule. Go home. The rule stays true on the way, and at the end one stands on one of the eight points with $d = 1$. The second number is even, so it is $0$. The first one is $1$ or $-1$, and $-1$ leaves the remainder $3$. So the home is $(1,0)$.
:::

Now to the question. The point $(1,0)$ alone does not know everything, since the steps $a$ and $A$ do not move it. So we ask again for the whole map: is it possible that two different histories do the same with *all* pairs?

If they did, cut away the steps at the left end that both have in common. Something is left, since the histories are different. Now do the one and take back the other. For example, take $abb$ and $aab$. Both have $a$ at the left end, and $bb$ and $ab$ are left. To do $ab$ and then take back $bb$ is $BBab$. Where the two meet, $B$ and $a$ stand beside each other, and this is no detour, because $a$ and $b$ were different. It is so in general. (If one of the two was used up, only the other one is left.) So there would be a history with at least one step that brings every pair back to its place. So it is enough to ask: *is there a history with at least one step that brings everything back?*

:::law Long steps
Let $m \ge 2$. No history with at least one step brings every pair back to its place. So the map of a history knows the whole way.
:::

:::try longsteps
Prove it. Use the pair $(1,0)$, unless the history consists only of steps $a$ or only of steps $A$.
+++ A hint
Several steps $a$ one after the other add $nmy$ to $x$. How small can $|x + nmy|$ be if $|x| < |y|$?
+++ Another hint
Follow $(1,0)$. At which moment does it leave its place, and which of its two numbers is the larger one from then on, without its sign, after each change between the letters?
+++ Ours
If the history consists of $n$ steps $a$, it carries $(0,1)$ to $(nm, 1)$, and similarly for $A$.

Otherwise put equal letters beside each other together. The history is then a row of blocks, by turns of a multiple of the step in $x$ and one of the step in $y$, and no multiple is $0$. Let $(1,0)$ go this way. If the first block is one in $x$, it does nothing. The first block in $y$ carries $(1,0)$ to $(1, nm)$ with $n \ne 0$. Now the second number is larger without its sign, since $|nm| \ge 2$.

From here on this changes with each block. If $|x| < |y|$, then a block in $x$ gives
$$|x + nmy| \ge |nm||y| - |x| > 2|y| - |y| = |y| ,$$
and in the same way for a block in $y$.

Where does it end? If the last block was one in $y$, the second number is the larger one, and the pair is not $(1,0)$. If it was one in $x$, then this block did not change $y$. Before it $|x| < |y|$, so $y$ was not $0$, and it is not $0$ now. So again the pair is not $(1,0)$.

The second sentence of the law follows by taking back.
:::

If no relation holds between the steps except that a step and its opposite cancel, one says that they are a **free basis** of the group that they generate, and this group is called a **free group**. "Free" means: the steps of the basis obey no other rule. (It matters which steps one takes. The group that $a$ and $aa$ generate is free, with the basis $a$. But $a$ and $aa$ themselves obey a rule.) This is just another name for "the end knows the way", when steps can be taken back.

:::read R:dev.grp.free.ping-pong.four-jumps | How does one see that two matrices satisfy no relation?
There a hidden word is read from four numbers, and the argument with the two parts of the plane is played like table tennis.
:::

:::try ring
Let $m = 2$, and begin with $(1,1)$. Find a history with at least one step that comes back to $(1,1)$. Why does this not contradict the law?
+++ Ours
$(1,1)$ becomes $(-1,1)$ by $A$, then $(-1,-1)$ by $b$, then $(1,-1)$ by $A$, and $(1,1)$ by $b$. So $bAbA$ brings this pair back. But it does not bring all pairs back. By the law it cannot, and really $(1,0)$ first stays in its place, then goes to $(1,2)$, to $(-3,2)$ and to $(-3,-4)$. The law speaks of the map. A single pair may be badly chosen, and then it forgets.
:::

:::try inside
Let $u$ and $v$ be two histories with steps of two, for example $u = ab$ and $v = aBa$. Let $U$ and $V$ be two new letters that stand for $u$ and $v$. They are two letters even if $u$ and $v$ are the same history, or empty. Write histories without detours in $U$, $V$ and their opposites, and then put in $u$ and $v$ and cut out the detours. When can two different ones become the same history? Then we say that $u$ and $v$ forget. Compare with the law on two bricks, and guess.
+++ Ours
As before: exactly if both are repetitions of one history $w$, and detours are cut out. Here one may repeat $w$ or its opposite, or take it no time at all, so $u = w^i$ and $v = w^j$ with any whole numbers $i, j$, also $0$ and negative ones. Then of course they forget, since $UV$ and $VU$ are different, but $uv = vu$. That nothing else can happen is again a theorem. In our example $uv = abaBa$ and $vu = aBaab$ are different histories, so $u$ and $v$ remember everything.
:::

:::read R:dev.grp.letters.one-relation.same-twelve | Which equations can two words satisfy?
There this theorem is proved: in a free group two elements with any relation are powers of one element.
:::

# The word that fools everybody
@ Can one word deceive every pair of steps?

Take a sheet of paper on a table. Choose two motions $x$ and $y$ of the sheet. Each may be a turn about some point, by any angle, or a shift. Both can be taken back. We write $X$ and $Y$ for the motions back. Now do the following, from right to left:

$$x\,y\,X\,X\,Y\,x\,y\,x\,Y\,X\,X\,y\,x\,Y .$$

These are fourteen letters, and no letter stands beside its opposite letter.

:::piece paper
:::

*Choose your two motions, then let the sheet go, step by step.* Then choose others, and try to find two for which the sheet does not come back.

It always comes back! Whatever $x$ and $y$ are. The word was fixed before you chose, and it does not know your angles. How can this be?

Look at what happens if one does $x$, $y$, $X$, $Y$ in some order, each once. When motions are done one after the other, their angles add up. $x$ and $X$ have opposite angles, and so have $y$ and $Y$. So in the end the sheet is not turned at all. It is only shifted.

:::try shifts
Let $c = xyXY$ and $d = yXYx$. What does one get from $c\,d\,C\,D$, where $C$ and $D$ are the motions back?
+++ A hint
What is special about two shifts?
+++ Ours
In $c$ and in $d$ each of the four letters $x, y, X, Y$ occurs once, so both are shifts. Two shifts can be done in any order with the same result: $cd = dc$. So $cdCD$ brings everything back.

Now write it out. We have $C = yxYX$ and $D = XyxY$. So
$$cdCD = xyXY \cdot yXYx \cdot yxYX \cdot XyxY .$$
In the middle of the first two parts $Yy$ falls away, and we get
$$xyXXYx \cdot yxYXXyxY .$$
This is our word.
:::

:::law Everybody is fooled
Let $x$ and $y$ be two motions of the plane, each of them a turn about a point or a shift. Then $xyXXYxyxYXXyxY$ leaves every point where it was. The same is true if $x$ and $y$ also enlarge or shrink the plane, each by some factor, without mirroring.
:::

:::try enlarge
Prove the second part. And what follows for the two machines $D$ and $T$ of the numbers, if one can also run them backwards?
+++ Ours
When maps of this kind are done one after the other, the factors are multiplied. In $xyXY$ and in $yXYx$ the factors of $x$ and $X$ cancel, and those of $y$ and $Y$, too. So nothing is enlarged and nothing turned, and both are shifts. The rest is as before.

The machines $D \colon x \mapsto \lambda x$ and $T \colon x \mapsto \mu x + 1$ multiply by $\lambda$ or $\mu$ and add something. If these numbers are not $0$, one can run both backwards. In $xyXY$ and in $yXYx$ the factors cancel, also if they are negative or larger than $1$. So these are two shifts again, and the machines are fooled by the same word. So as soon as one can run them backwards, they forget, for *all* numbers $\lambda$ and $\mu$ except $0$.
:::

So the machines that divide by two remember each way forward. They forget when one may also go back. *It is not the overlap that is guilty here, and no bad choice of numbers.* It is a law that all such maps obey.

:::try halvesback
For the machines $D \colon x \mapsto \frac x2$ and $T \colon x \mapsto \frac x2 + 1$ find a word in $D$, $T$ and their opposites that changes nothing. It should have at least one letter and at most thirteen, and no letter should stand beside its opposite.
+++ A hint
What does it do to run $D$ backwards and then $T$ forwards? And $T$ forwards and then $D$ backwards?
+++ Ours
Write $D'$ and $T'$ for the opposites. $D'$ carries $x$ to $2x$, and then $T$ carries this to $x + 1$. So $TD'$ adds $1$. $T$ carries $x$ to $\frac x2 + 1$, and then $D'$ carries this to $x + 2$. So $D'T$ adds $2$. So $TD'TD' = D'T$, and
$$T\,D'\,T\,D'\,T'\,D$$
changes nothing. No letter stands beside its opposite.
:::

## Whom one cannot fool

Is there a word that fools *everybody*, all steps in all worlds?

:::try nobody
Show that there is none, except for words that become empty when the detours are cut out.
+++ Ours
The steps of two between pairs of numbers are not fooled by any word that is left when the detours are cut out. This is what the law on long steps says. In particular our word with fourteen letters moves some pair. You can try it: $(1,0)$ does not come back.
:::

So it depends on the world. In the plane, with turns and shifts, two motions *never* remember, however cleverly one chooses them. For the reason one does not have to know the motions. In the world of the pairs there are steps that remember everything.

:::answer 2
**When does the end know the whole way**, if steps can be taken back? What are the enemies of memory that you have met?
:::

# Small worlds
@ How much does a small world see?

The steps of two between pairs of numbers are fooled only by words that become empty when the detours are cut out. But they need room: the numbers in the pairs can become as large as one likes. For example, $a$ taken $n$ times carries $(0,1)$ to $(2n, 1)$. What if there is only a little room? Let us take a world with finitely many places. A step carries each place to some place and can be taken back, so it only rearranges the places.

Such a world forgets. There are infinitely many histories, and only finitely many ways to rearrange the places. And one can name a word that fools it.

:::try commonword
Show that in a world with five places every step $s$ comes back to the beginning if one takes it $60$ times.
+++ A hint
A step moves the places in rings. How long can the rings be?
+++ Ours
Follow a place. At some time it comes to a place where it was before. The first such place is the one from which it began, for otherwise two different places would be carried to the same one. So its way is a ring. The lengths of all rings add up to $5$, so each is $1$, $2$, $3$, $4$ or $5$. All these numbers divide $60$. So after $60$ steps each place is back.
:::

In the same way each finite world is fooled by some word. *Now ask the other way round.* Take one word. Is there a small world that notices it?

There is a simple way to make small worlds from the large one. Choose an odd prime number $p$, for example $5$, and keep only the remainders of the two numbers on division by $p$. Then there are $p^2$ places, and the four steps of two work as before. For two pairs with the same remainders have the same remainders after each step. (With $2$ nothing would move, since the steps have the length two.)

From here on a *word* has at least one letter, and no letter stands beside its opposite.

:::piece small
:::

*Write a word and choose a prime number. Which places come back?* The word $aaa$ fools the world with $3$, and the world with $5$ notices it.

:::try both
(a) Find a word that fools the worlds with $3$ and with $5$ at the same time. (b) And one for all odd prime numbers up to $100$. (c) Does one word fool all the worlds, for every odd prime number?
+++ A hint
For (c), think of the large world.
+++ Ours
(a) $a^{15}$ does it: it adds $30y$ to $x$, and this is a multiple of $3$ and of $5$. There are shorter ones. The shortest have ten letters, for example $aaabaBBBAB$. (That there is none with fewer than ten letters was found by a computer. It looked for one with one letter, with two letters, and so on.)

(b) Take $a$ as often as the product of all these prime numbers says.

(c) No. In the large world the word moves one of the pairs $(1,0)$ and $(0,1)$ by the law on long steps. So one of the numbers changes, by some amount $e \ne 0$. If $p$ does not divide $e$, the remainder changes as well. Only finitely many prime numbers divide $e$.
:::

So each small world is deceived by some words. But no word deceives all of them. And one can say more: a short word deceives only few.

:::law Few worlds are deceived
Take a word in $a, A, b, B$ with $n \ge 1$ letters, in which no letter stands beside its opposite. There are at most $n$ odd prime numbers $p$ for which it brings all pairs of remainders back.
:::

:::try fewworlds
Prove it.
+++ A hint
How large can the numbers get if one begins with $(1,0)$ or $(0,1)$ and takes $n$ steps?
+++ Another hint
If $p$ is deceived, it divides a certain number that is not $0$. How many different odd prime numbers can divide a number that is not $0$ and has at most the size $3^n + 1$, without its sign?
+++ Ours
Let both numbers in a pair have at most the size $M$, without signs. After a step of two they have at most the size $M + 2M = 3M$. So $(1,0)$ and $(0,1)$ become pairs with numbers of size at most $3^n$.

By the law on long steps one of the two pairs does not come back. So one of its numbers has changed by some $e \ne 0$. At the beginning this number was $0$ or $1$, so $e$ has at most the size $3^n + 1$.

If $p$ is deceived, $p$ divides $e$. Suppose that this happens for $n + 1$ different odd prime numbers. Then their product divides $e$. Each of them is at least $3$, so the product is at least $3^{n+1} = 3 \cdot 3^n$. This is larger than $3^n + 1$. So it cannot happen.
:::

So a word with a million letters is noticed by all but at most a million of these worlds. To find out whether it brings all pairs back, one need not calculate with the huge numbers. Choose one of the first thousand million odd prime numbers by chance, each equally likely, and work with remainders. The word escapes with a chance of at most one in a thousand.

:::try longword
A word fools the worlds with $3, 5, 7, 11, \dots$, for all odd prime numbers up to some number. What does the last law say about the number of its letters?
+++ Ours
There are at least as many letters as such prime numbers. For if it has $n$ letters, it deceives at most $n$ of them. For all $24$ odd prime numbers up to $100$ it needs at least $24$ letters. (This is only a bound from below. For $3$, $5$ and $7$ it says $3$, while the shortest word has $16$ letters, as a computer found.)
:::

*No small world remembers everything. All together they forget nothing.* To see this we needed the large world. But to notice a single word, one of its shadows is enough.

:::read R:dev.grp.free.hopfian.no-pair-lost | When can two words replace the two letters?
There a finite world is built for each word by hand, with one place more than the word has letters. And it is used to prove something about the free group itself.
:::

:::found
A single world with finitely many places never knows the whole way. But each word is noticed by some small world. The word moves something in the large world, and only finitely many prime numbers divide the difference. All others notice it in the remainders.
:::

# The twin
@ How small may a step be?

We have put remainders in the place of numbers, and the steps went along. In the same way one may put another *step length* in the place of $2$. For $m = 1$ a word with twelve letters brings everything back. For $m \ge 2$ no word does. What happens for $m$ between $0$ and $2$?

Go in rounds: first $a$, then $B$. This is the word $Ba$, again and again. In words: add $my$ to $x$, then subtract $m$ times the *new* $x$ from $y$.

:::piece rounds
:::

*Change the step, and look at the points.* Can you find a step for which the way almost closes after five rounds?

:::try ellipse
Show that a round does not change the number $x^2 + y^2 + mxy$. What does this say about the points if $0 < m < 2$?
+++ A hint
Call the new numbers $x' = x + my$ and $y' = y - mx'$. Look at $x'^2 + y^2 - mx'y$, in the middle of the round.
+++ Another hint
For the points, write the number with the squares of $x + y$ and $x - y$, each with a positive factor.
+++ Ours
We have $x' - my = x$ and $y - mx' = y'$. So one can write the number in the middle of the round in two ways:
$$\begin{aligned} x'^2 + y^2 - mx'y &= x'x + y^2 \\ &= x^2 + y^2 + mxy, \\ x'^2 + y^2 - mx'y &= x'^2 + y\,y' \\ &= x'^2 + y'^2 + mx'y' . \end{aligned}$$
Now
$$x^2 + y^2 + mxy = \tfrac{2 + m}4\,(x + y)^2 + \tfrac{2 - m}4\,(x - y)^2 .$$
For $0 < m < 2$ both factors are positive. As the number stays the same, neither $x + y$ nor $x - y$ can get large, and so neither can $x$ or $y$. If one divides $x + y$ and $x - y$ by $\sqrt2$, one gets the coordinates of the point along the two diagonals. So the points at which $x^2 + y^2 + mxy$ has a given positive value form an ellipse around zero, with its axes on the diagonals. The value $0$ belongs only to the point $(0,0)$.

For $m = 2$ the second factor is $0$, and this reason breaks down. And from $2$ on the point $(0,1)$ really runs away. In the beginning $|y| - |x| = 1$. Half a round puts $x' = x + my$ in the place of $x$, and $|x'| \ge 2|y| - |x|$, so $|x'| - |y| \ge |y| - |x|$. Now $x'$ is the larger one, and the next half round changes $y$ in the same way. So the difference of the two sizes never falls below $1$, and the larger size grows by at least $1$ in each half round.
:::

So with a step smaller than $2$ a pair other than $(0,0)$ is on its ellipse again after each full round, and $(0,0)$ stays where it is. Sometimes it comes back exactly.

:::law Rounds
Let $m = 2\sin\frac{j\pi}{k}$ with whole numbers $0 < j < k$ and $\frac jk \ne \frac12$. Then after $k$ rounds every pair is back in its place. So with this step length the end does not know the way.
:::

:::try rounds
Prove it.
+++ A hint
Let $x_0, x_1, x_2, \dots$ be the first number after $0, 1, 2, \dots$ rounds. Find a rule that gives $x_{n+1}$ from $x_n$ and $x_{n-1}$, without $y$.
+++ Another hint
Which rule do the numbers $\cos n\theta$ satisfy? Use $\cos(n+1)\theta + \cos(n-1)\theta = 2\cos\theta\cos n\theta$, and the same for the sine: $\sin(n+1)\theta + \sin(n-1)\theta = 2\cos\theta\sin n\theta$.
+++ Ours
We have $x_{n+1} = x_n + my_n$ and $x_n = x_{n-1} + my_{n-1}$, and $y_n = y_{n-1} - mx_n$. So
$$x_{n+1} - x_n = m y_{n-1} - m^2x_n = x_n - x_{n-1} - m^2x_n ,$$
and therefore
$$x_{n+1} + x_{n-1} = (2 - m^2)\,x_n .$$
Put $\theta = \frac{2j\pi}{k}$. As $m = 2\sin\frac\theta2$, we have $2 - m^2 = 2 - 4\sin^2\frac\theta2 = 2\cos\theta$. The numbers $\cos n\theta$ and $\sin n\theta$ satisfy the same rule. As $\theta$ is no multiple of $\pi$, $\sin\theta \ne 0$. So one can choose $\alpha$ and $\beta$ such that $\alpha\cos n\theta + \beta\sin n\theta$ is $x_0$ for $n = 0$ and $x_1$ for $n = 1$. By the rule it is then $x_n$ for all $n$. But these numbers repeat after $k$ rounds, since $k\theta$ is a multiple of $2\pi$. And if $x_k = x_0$ and $x_{k+1} = x_1$, then also $y_k = y_0$, since $my_k = x_{k+1} - x_k$ and $m \ne 0$.
:::

For $k = 6$ and $j = 1$ this is $m = 1$: here everything is back after six rounds, and that is another word with twelve letters. For $k = 5$ we get two steps, $m = 1.1755\dots$ and $m = 1.9021\dots$, very near to $2$. The numbers $2\sin\frac{j\pi}{k}$ lie everywhere between $0$ and $2$: in each piece of this line, however short, there is one. For the fractions $\frac jk$ lie everywhere between $0$ and $\frac12$, and while $t$ goes from $0$ to $\frac12$, the number $2\sin \pi t$ grows from $0$ to $2$ without a jump. So everywhere there are steps that forget.

:::try half
Let $m = \frac12$. This is none of the numbers in the law. Find nevertheless a history that brings every pair back.
+++ A hint
You may do the step $a$ several times at once. What is its length then?
+++ Another hint
Let the step in $x$ have the length $s$ and the step in $y$ the length $t$. Measure $y$ in another unit. What matters is only the product $st$.
+++ Ours
Take $aaaa$ and $B$ by turns. Four steps $a$ add $2y$ to $x$, and $B$ takes $\frac12x$ from $y$. Put $y = \frac z2$. Then the first adds $z$ to $x$, and the second takes $x$ from $z$, for $\frac z2 - \frac x2 = \frac{z - x}2$. So in $x$ and $z$ these are steps of length $1$, and after $6$ rounds all is back. The history has $30$ letters.

Why is $\frac12$ none of the numbers in the law? For $m = \frac12$ the rule from the last task is $x_{n+1} = \frac74x_n - x_{n-1}$. Begin with $(0,1)$, and put $z_n = 2 \cdot 4^{n-1}x_n$ for $n \ge 1$. Then $z_1 = 1$, $z_2 = 7$ and $z_{n+1} = 7z_n - 16z_{n-1}$. So all $z_n$ are odd, and $x_n$ is never $0$. So with $a$ and $B$ by turns, each once, this pair never comes back.
:::

In the same way all steps $\frac13$, $\frac14$, $\frac15, \dots$ forget. For the step $\frac1n$ take $n^2$ steps $a$ and one step $B$ by turns, and put $y = \frac zn$. Is this the end of the story? Do all steps smaller than $2$ forget?

## A step of 0.414

Take $m = \sqrt2 - 1 = 0.414\dots$ Try some rounds in the piece. The points stay on an ellipse, much rounder than before. The step is small, it is less than half of the step $1$ that forgets so quickly. And yet:

:::law The twin
Let $u$ and $v$ be fractions, and let $m = u + v\sqrt2$ be positive. If $|u - v\sqrt2| \ge 2$, then with the step length $m$ no history with at least one step brings every pair back. However small $m$ is, the end knows the whole way.
:::

Here $u = -1$ and $v = 1$, and $-1 - \sqrt2 = -2.414\dots$ The small step has a *twin*, and the twin is long.

Look at a short word first, and do not say yet what $m$ is. The word $Ba$ carries $(1,0)$ to $(1, -m)$, and $(0,1)$ to $(m, 1 - m^2)$. In the last place we get
$$\begin{aligned} m = -1 + \sqrt2:&\quad 1 - m^2 = -2 + 2\sqrt2, \\ m = -1 - \sqrt2:&\quad 1 - m^2 = -2 - 2\sqrt2 . \end{aligned}$$
The two results are twins again. Is this always so?

:::try twin
Prove it.
+++ A hint
Let a fixed history go with an unknown step length $m$. What do you get for the numbers in the pair, if you do not put in a value for $m$?
+++ Another hint
You get polynomials in $m$ with whole numbers. When can such a polynomial be $0$ for $m = u + v\sqrt2$?
+++ Ours
Let a history with at least one step be given. Leave $m$ as an unknown number, and let $(1,0)$ and $(0,1)$ go the way. In each step a number is multiplied by $m$ and added or subtracted. So at the end there are two pairs of polynomials in $m$ whose coefficients are whole numbers. The history brings every pair back exactly if $(1,0)$ and $(0,1)$ come back, since every other pair is put together from these two. So it brings all back exactly if four polynomials $P_1, \dots, P_4$ with whole coefficients are $0$ for the value of $m$.

Now put $m = u + v\sqrt2$ into such a polynomial and calculate. As $(\sqrt2)^2 = 2$, one gets $r + s\sqrt2$ with fractions $r$ and $s$. If one puts in the twin $u - v\sqrt2$, one gets the twin $r - s\sqrt2$. For the sum of two twins is the twin of the sum, and it is the same with products:
$$\begin{aligned} &(r + s\sqrt2)(r' + s'\sqrt2) \\ &\qquad = (rr' + 2ss') + (rs' + sr')\sqrt2, \\ &(r - s\sqrt2)(r' - s'\sqrt2) \\ &\qquad = (rr' + 2ss') - (rs' + sr')\sqrt2 . \end{aligned}$$
A polynomial is made of sums and products. And $\sqrt2$ is not a fraction. So $r + s\sqrt2 = 0$ only if $r = s = 0$, and then $r - s\sqrt2 = 0$ as well.

So if the history brought all pairs back with the step $m$, it would do so with the step $m' = u - v\sqrt2$, too. But $|m'| \ge 2$. (Here $m'$ may be negative. The formulas for the steps keep their meaning.) For $m' \ge 2$ this contradicts the law on long steps. For $m' \le -2$ exchange the names of $a$ and $A$, and of $b$ and $B$. This gives the step $-m'$, and a word without detours stays one.
:::

This is a strange kind of proof. For $m = \sqrt2 - 1$ one sees nothing. The points go round and round, on the picture no step betrays itself. The reason for the good memory is not in the picture. It is in another picture, that of the twin. There every row of equal steps that changes the number of smaller size makes it the one of larger size. And a polynomial with whole coefficients is $0$ for the one exactly if it is $0$ for the other.

:::try everywhere
Show that there are steps that remember everywhere between $0$ and $2$: in each piece of this line, however short.
+++ A hint
Look at $m = k\sqrt2 - l$ with positive whole numbers $k$ and $l$. What is its twin?
+++ Another hint
Use that the numbers $\sqrt2, 2\sqrt2, 3\sqrt2, \dots$, without their whole parts, come as near as you like to every number between $0$ and $1$, again and again.
+++ Ours
The twin of $k\sqrt2 - l$ is $-k\sqrt2 - l$, and for $k, l \ge 1$ it is less than $-2$. So all these steps remember, if $k\sqrt2 - l$ is positive.

Let a short piece of the line between $0$ and $2$ be given, and a number $t$ in it that is no whole number. There are infinitely many $k$ for which $k\sqrt2$ without its whole part is as near to $t$ without its whole part as we like. For such a $k$, subtract from $k\sqrt2$ the right whole number $l$, so that the difference is near to $t$. If $k$ is large, $l$ is positive. (That the parts after the point come near to every number is proved [here](A:nt.approx.kronecker).)
:::

So between $0$ and $2$ the two kinds lie as close together as fractions and other numbers. If a way does not close in the picture, this does not tell to which kind the step belongs.

:::try unknown
The number $\pi$ satisfies no equation $P(\pi) = 0$ in which $P$ is a polynomial with whole coefficients that are not all $0$. (Ferdinand von Lindemann proved this in $1882$.) What happens with the step $m = \frac{\pi}{4}$?
+++ Ours
It remembers everything. If a history brought all pairs back with this step, four polynomials with whole coefficients would be $0$ for $\frac\pi4$. A polynomial in $\frac\pi4$ becomes one in $\pi$ with whole coefficients if one multiplies by a power of $4$. So all coefficients of the four polynomials would be $0$. But then they would be $0$ for *every* $m$, also for $m = 2$, and this contradicts the law on long steps.
:::

So a number that obeys no equation is the best step of all. If a word brings everything back for this step, it does so for every step.

:::found
The end may know the whole way without showing it. It is enough that a twin shows it. A step that satisfies no equation always remembers.
:::

# Four more
@ Where would you look?

In each of these you must find for yourself what shows the last step, or two different histories that do the same. If steps can be taken back, one word that brings everything back is enough.

:::try triples
Three positive numbers $(x, y, z)$, at the beginning $(1,1,1)$. There are three steps: replace one of the three numbers by the sum of all three. (a) Does the end know the way? (b) And if instead a step adds *one* of the numbers to *another* one, so that there are six steps?
+++ A hint
For (a), how large is the new number, compared with the other two?
+++ Ours
(a) Yes. After a step the new number is larger than the other two together. This can be true for only one of the three numbers. So one sees which number was changed, and to go back one subtracts the other two. And no step leads to $(1,1,1)$, since there no number is larger than the other two together. So one also sees where to stop.

(b) No. Add the second number to the first one and then to the third one. In the other order the result is the same. These two steps do not mind the order, so they forget which of them came first.
:::

:::try doubling
Two pairs of machines, only forward. (a) $x \mapsto 2x$ and $x \mapsto 2x + 1$. (b) $x \mapsto 2x$ and $x \mapsto \frac x2 + 1$. Do two different histories always give different maps?
+++ A hint
For (a), send in whole numbers. For (b), do both machines one after the other, in both orders.
+++ Ours
(a) Yes. Whole numbers become even by the first machine and odd by the second one. So the end shows the last step. And if one history is used up first, the rest of the other would change nothing, but it doubles all distances at least once.

(b) No. Call them $D$ and $T$. Then $DT$ carries $x$ to $x + 2$, and $TD$ carries $x$ to $x + 1$. These are shifts, and shifts do not mind the order: $DT \cdot TD$ and $TD \cdot DT$ are both $x \mapsto x + 3$. So $DTTD$ and $TDDT$ are the same map.
:::

:::try mirrors
Now let $x$ and $y$ be *any* motions of the plane, also with mirroring: turning the sheet over is allowed. The word with fourteen letters no longer fools everybody. Find a word that does.
+++ A hint
What can you say about $xx$ and $yy$?
+++ Another hint
You need two histories without mirroring that are not repetitions of one history. Put them in for the letters of the old word.
+++ Ours
The motions $xx$ and $yy$ turn the sheet over an even number of times, so not at all. So they are turns or shifts. Put $xx$ for $x$ and $yy$ for $y$ in the old word:
$$\begin{gathered} xxyyXXXXYYxxyy \\ xxYYXXXXyyxxYY \end{gathered}$$
(The word is written on two lines.) It brings every sheet back. No letter stands beside its opposite, because this was already so in the old word.

And the old word really fails here. Let $x$ carry $(u,v)$ to $(1 - v, 1 + u)$, a quarter turn, and let $y$ carry $(u,v)$ to $(u, -v)$, a mirroring. Then the word with fourteen letters carries $(0,0)$ to $(8,0)$.
:::

:::try decide
Three steps, all smaller than $2$:
$$\sqrt3 - 1, \qquad \sqrt5 - 1, \qquad \frac{\sqrt5 - 1}{2} .$$
Two of them remember and one forgets. Which one, and why?
+++ A hint
Look at the twins. A twin also exists for $\sqrt3$ and $\sqrt5$.
+++ Another hint
For the last one calculate $2 - m^2$, and use $\cos 36^\circ = \frac{1 + \sqrt5}{4}$.
+++ Ours
The twins are $-\sqrt3 - 1 = -2.73\dots$, $-\sqrt5 - 1 = -3.23\dots$ and $\frac{-\sqrt5 - 1}{2} = -1.61\dots$ The proof of the law on the twin works for $\sqrt3$ and $\sqrt5$ as for $\sqrt2$, since these are no fractions either. So the first two steps remember.

For the third one the twin is short as well, and this proves nothing. We calculate $m^2 = \frac{3 - \sqrt5}{2}$ and $2 - m^2 = \frac{1 + \sqrt5}{2} = 2\cos 36^\circ$. So we can take $\theta = 36^\circ$. Since $m > 0$ and $m^2 = 2 - 2\cos 36^\circ = 4\sin^2 18^\circ$, we have $m = 2\sin 18^\circ$, and after $10$ rounds every pair is back. This step forgets.
:::

## Still open

**Fractions.** For the step lengths that are fractions between $0$ and $2$ the twin does not help, since a fraction is its own twin. Some of them forget, as $\frac12$ does. For no fraction in this part of the line does anybody know that it remembers. Roger Lyndon and Joseph Ullman asked whether all of them forget. For $m = \frac sr$ with $s$ from $1$ to $5$ this is a consequence of a theorem by [Sang-hyun Kim and Thomas Koberda](https://arxiv.org/abs/1901.06375) from $2019$. In a [paper that was last changed in July 2026](https://arxiv.org/abs/2512.20524) Wonyong Jang and Dongryung Yi call a more general question a long-standing open problem. There a number $\alpha$ stands in the place of $m^2$, and $\alpha$ may be any fraction between $-4$ and $4$. Our question is the case $\alpha = m^2$ with a fraction $m$ between $0$ and $2$.

**Two machines.** Whether $x \mapsto \lambda x$ and $x \mapsto \mu x + 1$ forget, for any two given fractions: no method is known that always gives an answer. Now take steps with *three* numbers, where each new number is a sum of multiples of the old ones with whole factors. Somebody gives you a finite list of such steps, as long as they like. It is known that no method decides for every such list whether two different histories have the same map. David Klarner, Jean-Camille Birget and Wade Satterfield published this in $1991$. A gap in their proof was closed [thirty years later](https://arxiv.org/abs/2112.02408), but by then Julien Cassaigne, Tero Harju and Juhani Karhumäki had already proved more in another way. For lists of steps with two numbers the same is an open question.

:::answer 3
**When does the end know the whole way?** Where would you look first, if somebody gave you two steps that you have never seen?
:::

:::ours
If the end means the whole map, it knows the way if and only if the steps obey no rule of their own: no two histories have the same map. (If steps can be taken back, a step and its opposite cancel. That does not count, and it is the only rule.) Such steps are called *free*. If one sees only where *one* chosen point ends, even free steps can bring it to the same place by two different histories, as in the task with the ring.

To *prove* it, look for a place where the last step shows. The larger number, the left or the right half of the part from $0$ to $2$ for the machines that halve, the jump out of one part of the plane into another. If the last step always shows, if it can be undone, and if one sees when to stop, everything shows. If you see no such place, a remainder may help, or the steps may have a twin where the last step can be seen.

To *disprove* it, two different histories with the same map are enough. If steps can be taken back, one word is enough that brings everything back and does not become empty when the detours are cut out. It may be a law that holds for everybody, as for turns and shifts. It may come from a special length, as with the rounds that close. And one may have to look for a long time: for the two machines with $\frac23$ and $\frac35$ the first two different histories with the same map have twenty-seven steps each.

Is there a method that always decides it? For bricks there is one, and for two different bricks one line is enough: they remember everything, or they are repetitions of one word. For the two machines nobody knows a method. For all finite lists of steps with three numbers there is none.
:::
