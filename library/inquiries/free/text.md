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
A common divisor of $x$ and $y$ also divides $x + y$, and a common divisor of $x + y$ and $y$ also divides $x$. So a step does not change the common divisors. At the beginning $1$ is the only one. So only pairs without a common divisor larger than $1$ can appear.

All these do appear. Take such a pair. If its numbers are different, subtract the smaller from the larger. The numbers stay positive, and their sum gets smaller, so this cannot go on for ever. It ends when the two numbers are equal. As they still have no common divisor larger than $1$, both are $1$. Read backwards, this is a history.

There is only one. If the pair is not $(1,1)$, the larger number tells the last step, and so the pair before it. If two histories led to the same pair, they would have the same last step, the same step before it, and so on. In the end one of them would perhaps have steps left when the other is at $(1,1)$. But no step leads to $(1,1)$, since after a step the two numbers are different.
:::

:::law One past
Let $x$ and $y$ be positive whole numbers whose only common divisor is $1$. Then exactly one history leads from $(1,1)$ to $(x,y)$.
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

This list is named after Neil Calkin and Herbert Wilf, who described it in $2000$.

:::answer 0
A pair of numbers knew its whole past. **When does the end know the whole way?** What was it that made this possible here?
:::

# Two readers
@ What if the steps are made of other steps?

Now a history is written on a strip of paper as a text, for example $abbab$. The writer is in a hurry. Instead of single letters they have stamps, and each stamp prints several letters at once. We call these printed words *bricks*. Say the bricks are $a$, $ab$ and $ba$. You see only the text, without gaps. Can you see which stamps were used?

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
Find a method that decides for each finite list of bricks, after finitely many steps, whether some text can be read in two ways.
+++ A hint
When both readers have laid some bricks, one is ahead by some letters. What does the rest of the game depend on?
+++ Another hint
What can stick out? Compare it with the bricks.
+++ Ours
The rest of the game depends only on the letters that stick out, not on what lies before them. Whatever sticks out is the end of the brick that was laid last in the longer row, or the whole of it. So there are only finitely many possible remnants.

Begin with all remnants that can appear after the first two bricks, which are different. For each of them, try each brick for the reader who is behind, and write down the new remnants. As soon as nothing new appears, the list is complete. A text with two readings exists exactly if the empty remnant is in the list.
:::

This method was published by August Sardinas and George Patterson in $1953$. It needs no luck and no idea. Remember it. We shall look for something like it again, and in vain.

## Only two bricks

With three bricks $a$, $ab$, $ba$ the two readings of $aba$ look like an accident. With two bricks there are no accidents.

:::try onlytwo
Find two different bricks for which a text can be read in two ways. Find a few more such pairs. What do they have in common?
+++ Ours
For example $a$ and $aa$, or $ab$ and $abab$, or $abab$ and $ababab$. In each pair both bricks are repetitions of one and the same word.
:::

If $u$ and $v$ are repetitions of one word, of course they forget: then $uv$ and $vu$ are the same text. The surprise is that nothing else can happen.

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

If $w$ is not empty, write $uw$ for each brick $v$ in both readings. Now the text is read with the bricks $u$ and $w$. Take away the first $u$ on both sides. The reading that began with $v$ now begins with $w$. The other one is not empty now, since the text is the same. Its next brick was $u$ or $v = uw$, so it begins with $u$. So these are two different readings of a text with the bricks $u$ and $w$. Together $u$ and $w$ have fewer letters than $u$ and $v$, since $u$ is not empty. By induction both are repetitions of one word, and so is $v = uw$.
:::

This is once more the algorithm of Euclid! With numbers, one takes the smaller from the larger. Here one takes the shorter word away from the beginning of the longer one. If the bricks forget, this must always go on until two equal words are left. *They are the greatest common divisor of the two bricks.*

:::try commute
Two words satisfy $uv = vu$. What follows? And how can one test in one line whether two bricks forget?
+++ Ours
If the words are not empty, $uv = vu$ is a text with two readings. (If $u$ and $v$ are the same word, there is nothing to show.) So both are repetitions of one word. Therefore two bricks forget exactly if $uv = vu$. One has to write only two words side by side and compare.
:::

So two bricks either remember everything, or they do not even remember which of the two came first.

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

One of the two histories could be used up first. Then the rest of the other one would be a map that changes nothing. But each step brings any two numbers closer together, to half of their distance.
:::

So again the end shows the last step, by the place where things lie. Write $0$ for $D$ and $1$ for $T$. Then the way is written in the number itself, with binary digits.

## Machines that overlap

Now let the machines multiply by other numbers,

$$D \colon x \mapsto \lambda x, \qquad T \colon x \mapsto \mu x + 1,$$

with $\lambda$ and $\mu$ between $0$ and $1$.

:::try interval
Suppose that $\lambda + \mu \le 1$. Show that two different histories never give the same map.
+++ A hint
Which number does $T$ leave where it is? Take the line from $0$ to there.
+++ Ours
$T$ leaves $p = \frac{1}{1-\mu}$ where it is, since $\mu p + 1 = p$. Take the part $0 \le x < p$. $D$ carries it onto $0 \le x < \lambda p$, and $T$ onto $1 \le x < p$. As $\lambda \le 1 - \mu$, we have $\lambda p \le 1$. So the two pictures have no point in common, and both lie in the part from which we began. The rest is as before. Each step makes all distances smaller, so no history with at least one step changes nothing.
:::

And if $\lambda + \mu > 1$? Then the two pictures overlap. *A number in the common part does not betray the last step.* Does this mean that the machines forget?

:::try golden
Let $g = \frac{\sqrt5 - 1}{2} = 0.618\dots$ This number satisfies $g^2 + g = 1$. Take $\lambda = \mu = g$. Find two different histories with the same map. Three steps are enough.
+++ A hint
Calculate the maps of $TDD$ and of other histories with three steps. Remember that the letter on the right acts first.
+++ Ours
$TDD$ carries $x$ first to $g^2x$ and then to $g^3x + 1$. $DTT$ carries $x$ to $gx + 1$, then to $g^2x + g + 1$, then to $g^3x + g^2 + g$. As $g^2 + g = 1$, this is the same.
:::

So these machines forget after three steps. Now take others.

:::piece machines
:::

*Each row shows where all histories with so many steps carry the line. Choose the numbers $\lambda$ and $\mu$, and write two histories below.*

Take $\lambda = \frac23$ and $\mu = \frac35$. Together they are more than $1$, so the bars overlap, and with each further step they lie more thickly on one another. But for two histories to give the same map it is not enough that their bars overlap. The bars must be *exactly* the same.

:::try slopes
Show for $\lambda = \frac23$ and $\mu = \frac35$: if two histories give the same map, then $D$ occurs equally often in both, and so does $T$.
+++ Ours
A history with $i$ times $D$ and $j$ times $T$ multiplies all distances by $\left(\frac23\right)^i\left(\frac35\right)^j$. The numerator is $2^i 3^j$, and the denominator is $3^i5^j$. After cancelling, the power of $2$ is still $2^i$, and the power of $5$ is $5^j$. So the number tells $i$ and $j$.
:::

One can let a computer try. With ten steps there are $1024$ histories, and all maps are different. With twenty steps there are more than a million, and all are different. With twenty-six steps there are $67\,108\,864$, and still no two are the same. One begins to believe that these machines remember.

Then, with twenty-seven steps, each history on two lines:

$$\begin{gathered} DTTTTTTTTTTDDT \\ DDTDDDDDDDDDD \\ \text{and} \\ TTDDDDDDTTDDTD \\ TDTDDTTDDTDTT \end{gathered}$$

Both multiply by $\frac{32768}{6591796875}$ and add $\frac{242996824}{146484375}$. They are the same map. So these machines forget after all, and up to the twenty-sixth step one could not notice it. (This example is in a paper by [Julien Cassaigne and François Nicolas](https://arxiv.org/abs/0808.3112). They took it from work by Paweł Gawrychowski, Jacek Gutan and Andrzej Kisielewicz.)

For bricks we had a method that always comes to an end, since only finitely many things could stick out. Here there is no such list. Cassaigne and Nicolas reduce the question for a whole kind of tables of numbers to these two machines, and they count it among the open ones: *given two fractions $\lambda$ and $\mu$, do the machines forget?* If one finds two histories, the answer is yes. If one finds none after a million years, one knows nothing.

:::answer 1
**When does the end know the whole way?** What proves that it does? What proves that it does not? And what proves nothing?
:::

:::found
If the pictures of the steps do not meet, the end shows the last step, and so everything. If they meet, this proves nothing. Then two histories may still never agree, or agree only after twenty-seven steps.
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

So with steps back, the pair $(1,0)$ may be a beginning, or the end of a walk around zero. The larger number no longer betrays the last step. For example, $(-1,2)$ becomes $(1,2)$ by the step $a$, but the second number is still the larger one.

What went wrong is easy to see. If $x$ and $y$ have different signs, adding the one to the other makes a number *smaller*. Can one prevent this?

## Longer steps

Make the steps longer. Let $m$ be a number, and let

$$\begin{aligned} a:&\ (x,y) \mapsto (x + my,\ y), \\ A:&\ (x,y) \mapsto (x - my,\ y), \\ b:&\ (x,y) \mapsto (x,\ y + mx), \\ B:&\ (x,y) \mapsto (x,\ y - mx) . \end{aligned}$$

Look at $m = 2$ first. Then a step may still pass over zero, but it always lands farther away on the other side.

:::piece home
:::

*Press on a point.* The piece goes back from it, and in each step it makes the larger number smaller. Points with the same colour come to the same kind of home.

:::try visible
Let $m = 2$. (a) Suppose that $|x| < |y|$. Show that after a step $a$ or $A$ the first number is the larger one, without its sign. (b) Let $x$ and $y$ both be different from $0$, and $|x| \ne |y|$. Show that exactly one of the four steps makes $|x| + |y|$ smaller. (c) Where does it end, if one always takes this step?
+++ A hint
For (a), how small can $|x + 2y|$ be?
+++ Ours
(a) $|x \pm 2y| \ge 2|y| - |x| > 2|y| - |y| = |y|$.

(b) Let $|x| > |y|$. The steps $b$ and $B$ change $y$ to $y \pm 2x$, and by (a), with $x$ and $y$ exchanged, this is larger than $|x|$ and so larger than $|y|$. Of $a$ and $A$ one makes $|x|$ larger. The other one makes it $\big||x| - 2|y|\big|$. As $0 < |y| < |x|$, the number $|x| - 2|y|$ lies between $-|x|$ and $|x|$. So $|x|$ becomes smaller. If $|y| > |x|$, exchange the two.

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

If they did, one could do the one and then take back the other. After cutting out the detours, there would be a history with at least one step that brings every pair back to its place. So it is enough to ask: *is there a history that brings everything back?*

:::law Long steps
Let $m \ge 2$. No history with at least one step brings every pair back to its place. So the map of a history knows the whole way.
:::

:::try longsteps
Prove it. Use the pair $(1,0)$, unless the history consists only of steps $a$ or only of steps $A$.
+++ A hint
Several steps $a$ one after the other add $nmy$ to $x$. How small can $|x + nmy|$ be if $|x| < |y|$?
+++ Another hint
Follow $(1,0)$. At which moment does it leave its place, and which of its two numbers is the larger one from then on, after each change between the letters?
+++ Ours
If the history consists of $n$ steps $a$, it carries $(0,1)$ to $(nm, 1)$, and similarly for $A$.

Otherwise put equal letters beside each other together. The history is then a row of blocks, by turns of a multiple of the step in $x$ and one of the step in $y$, and no multiple is $0$. Let $(1,0)$ go this way. If the first block is one in $x$, it does nothing. The first block in $y$ carries $(1,0)$ to $(1, nm)$ with $n \ne 0$. Now the second number is larger without its sign, since $|nm| \ge 2$.

From here on this changes with each block. If $|x| < |y|$, then a block in $x$ gives
$$|x + nmy| \ge |nm||y| - |x| > 2|y| - |y| = |y| ,$$
and in the same way for a block in $y$.

Where does it end? If the last block was one in $y$, the second number is the larger one, and the pair is not $(1,0)$. If it was one in $x$, then this block did not change $y$. Before it $|x| < |y|$, so $y$ was not $0$, and it is not $0$ now. So again the pair is not $(1,0)$.

The second sentence of the law follows by taking back.
:::

If no relation holds between the steps except that a step and its opposite cancel, one says that they generate a **free group**. "Free" means: the steps obey no other rule. This is just another name for "the end knows the way", when steps can be taken back.

:::read R:dev.grp.free.ping-pong.four-jumps | How does one see that two matrices satisfy no relation?
There a hidden word is read from four numbers, and the argument with the two parts of the plane is played like table tennis.
:::

:::try ring
Let $m = 2$, and begin with $(1,1)$. Find a history that comes back to $(1,1)$. Why does this not contradict the law?
+++ Ours
$(1,1)$ becomes $(-1,1)$ by $A$, then $(-1,-1)$ by $b$, then $(1,-1)$ by $A$, and $(1,1)$ by $b$. So $bAbA$ brings this pair back. But it does not bring all pairs back. By the law it cannot, and really $(1,0)$ goes first to $(1,2)$, then to $(-3,2)$, and so on. The law speaks of the map. A single pair may be badly chosen, and then it forgets.
:::

:::try inside
Let $u$ and $v$ be two histories with steps of two, for example $u = ab$ and $v = aBa$. Use them as bricks, and allow taking back $u$ and $v$, too. When can they forget? Compare with the law on two bricks, and guess.
+++ Ours
As before: exactly if both are repetitions of one history $w$, where now also repetitions of its opposite are allowed. If $u = w^i$ and $v = w^j$, of course they forget, since $uv = vu$. That nothing else can happen is again a theorem. In our example $uv = abaBa$ and $vu = aBaab$ are different histories, so $u$ and $v$ remember everything.
:::

:::read R:dev.grp.letters.one-relation.same-twelve | When do two words satisfy a relation?
There this theorem is proved: in a free group two elements with any relation are powers of one element.
:::

# The word that fools everybody
@ Can one word deceive every pair of steps?

Take a sheet of paper on a table. Choose two motions $x$ and $y$ of the sheet. Each may be a turn about some point, by any angle, or a shift. Both can be taken back. We write $X$ and $Y$ for the motions back. Now do the following, from right to left:

$$x\,y\,X\,X\,Y\,x\,y\,x\,Y\,X\,X\,y\,x\,Y .$$

Fourteen motions, and none beside its opposite.

:::piece paper
:::

*Choose your two motions, then let the sheet go, step by step.* Then choose others, and try to find two for which the sheet does not come back.

It always comes back! Whatever $x$ and $y$ are. The word was fixed before you chose, and it does not know your angles. How can this be?

:::try turns
Do $x$, $y$, $X$, $Y$ in some order, each once. How is the sheet turned at the end?
+++ Ours
Not at all. When several motions are done one after the other, the angles add up. $x$ and $X$ have opposite angles, and so have $y$ and $Y$. So the sum is $0$. A motion that does not turn the sheet is a shift.
:::

:::try shifts
Let $c = xyXY$ and $d = yXYx$. What does one get from $c\,d\,C\,D$, where $C$ and $D$ are the motions back?
+++ A hint
What is special about two shifts?
+++ Ours
By the task before, $c$ and $d$ are shifts. Two shifts can be done in any order with the same result: $cd = dc$. So $cdCD$ brings everything back.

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

The machines $D \colon x \mapsto \lambda x$ and $T \colon x \mapsto \mu x + 1$ shrink the line and shift it. By the same argument they are fooled by the same word. So as soon as one can run them backwards, they forget, for *all* numbers $\lambda$ and $\mu$ except $0$.
:::

So the machines that divide by two remember each way forward. They forget when one may also go back. *It is not the overlap that is guilty here, and no bad choice of numbers.* It is a law that all such maps obey.

:::try halvesback
For the machines $D \colon x \mapsto \frac x2$ and $T \colon x \mapsto \frac x2 + 1$ find a shorter word in $D$, $T$ and their opposites that changes nothing.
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
The steps of two between pairs of numbers are not fooled by any word. This is what the law on long steps says. In particular our word with fourteen letters moves some pair. You can try it: $(1,0)$ does not come back.
:::

So it depends on the world. In the plane, with turns and shifts, two motions *never* remember, however cleverly one chooses them. For the reason one does not have to know the motions. In the world of the pairs there are steps that remember everything.

There is also a cheap way to be fooled. If a world has only finitely many places, then every step that can be taken back comes round. With five places, for example, each such step comes back to the beginning after $1$, $2$, $3$, $4$, $5$ or $6$ repetitions. So the word $x^{60}$ fools all of them.

:::try commonword
Why $6$, and why $60$?
+++ Ours
A step that can be taken back rearranges the five places. It moves them in rings, and the lengths of the rings add up to $5$. The step comes back after a number of repetitions that is a multiple of all these lengths. The possible lengths are $5$; $4$ and $1$; $3$ and $2$; and so on, with the least common multiples $5$, $4$, $6$, $3$, $2$ and $1$. The least common multiple of all these is $60$.
:::

:::answer 2
**When does the end know the whole way**, if steps can be taken back? What are the enemies of memory that you have met?
:::

# Thirty-three digits
@ How soon does a small world forget?

In a finite world everything is forgotten at last. But perhaps not *at once*. And this can be used.

Two people, far away from each other, each have a text of a million letters $a$ and $b$. They have only a bad telephone. They want to know whether the two texts are the same. Must one of them read out the whole text?

Both can regard their text as a history and let the pair $(1,1)$ go this way, with steps of one, only forward. If the texts are different, so are the pairs. That is certain, by the law "One past". But it does not help: the numbers in the pair may have more than $200\,000$ digits.

:::try digits
Why? Use what you know about the largest number after $n$ steps. The numbers $F_n$ grow by a factor of about $1.618$ in each step.
+++ Ours
If $a$ and $b$ stand by turns, the larger number is $F_{n+2}$ with $n = 1\,000\,000$. The logarithm of $1.618\dots$ with base $10$ is $0.20898\dots$ So this number has about $209\,000$ digits.
:::

So make the world small. Choose a prime number $p$, and after each step keep only the remainders on division by $p$. Then the numbers never get larger than $p$, and one can calculate with a million steps in no time.

:::piece letter
:::

*Change a letter in the second text. Which prime numbers notice it?*

:::try finite
(a) Show that for each $p$ there are two different texts with the same remainders, and that they need not be much longer than twice the number of binary digits of $p$. (b) Show that for texts with at most $n$ letters the remainders forget nothing if $p > F_{n+2}$.
+++ A hint
For (a), how many pairs of remainders are there, and how many texts with $n$ letters?
+++ Ours
(a) There are $p^2$ pairs of remainders. There are $2^n$ texts with $n$ letters. If $2^n > p^2$, two of them have the same pair. If $p$ has $k$ binary digits, then $p < 2^k$, and $n = 2k$ is enough.

(b) All numbers in the pairs are at most $F_{n+2}$, so they are smaller than $p$. They are their own remainders. And without remainders nothing is forgotten.
:::

So each single prime number can be deceived. But *how many* prime numbers can be deceived by the same two texts?

:::law Few primes are deceived
Let two different texts have at most $n$ letters each. Then fewer than $n$ prime numbers give the same pair of remainders for both.
:::

:::try fewprimes
Prove it.
+++ A hint
If the remainders of $x$ and $x'$ are the same, what does $p$ divide?
+++ Another hint
How many different prime numbers can divide a number that is smaller than $2^n$?
+++ Ours
Let $(x,y)$ and $(x',y')$ be the pairs of the two texts, without remainders. They are different, so $x \ne x'$ or $y \ne y'$. Say $x \ne x'$. If $p$ gives the same remainders, $p$ divides $x - x'$, and this is not $0$.

How large is $|x - x'|$? Both numbers lie between $1$ and $F_{n+2}$, and $F_{n+2} \le 2^n$, since in each step the largest number at most doubles. So $|x - x'| < 2^n$.

If $k$ different prime numbers divide this number, their product divides it, too. Each of them is at least $2$, so the product is at least $2^k$. So $2^k < 2^n$, and $k < n$.
:::

Now the two people can do it. They take the first $1\,000\,000\,000$ prime numbers. The largest of them is $22\,801\,763\,489$. One of the two chooses one of these numbers by chance, calculates the two remainders of the own text, and reads out the prime number and the two remainders. Each has at most $11$ digits. *That is $33$ digits instead of a million letters.* The other one calculates and compares.

:::try million
What do they know if the remainders are different? What do they know if they are the same? And why must the prime number be chosen *after* both texts are fixed?
+++ Ours
If the remainders are different, the texts are different, for certain.

If the texts are different, fewer than $1\,000\,000$ of the $1\,000\,000\,000$ prime numbers fail to notice it. So the chance to choose one of these is less than one in a thousand, whatever the two texts are. If they want to be more certain, they do it twice, with a new choice by chance. Then two different texts pass with a chance of less than one in a million.

Somebody who knows the prime number in advance could look for two different texts with the same remainders. We have seen that such texts exist and need not be long. Then the comparison would always fail for them.
:::

The idea to compare long texts by remainders, with a prime number chosen by chance, was used by Richard Karp and Michael Rabin in $1987$ to find a word in a long text. They regarded the text itself as a number.

So a world that forgets *something* can be good enough, if one asks by chance and more than once. Each small world is deceived by some texts. But no two texts deceive many small worlds.

:::read R:dev.grp.free.hopfian.no-pair-lost | Can a finite group tell every word from the empty one?
There finite groups, taken together, see everything that happens in a free group.
:::

# The twin
@ How small may a step be?

Let us go back to the pairs, with steps back and with a step length $m$. For $m = 1$ the end forgets. For $m \ge 2$ it remembers. What happens for $m$ between $0$ and $2$?

Go in rounds: first $a$, then $B$. In words: $x$ grows by $my$, then $y$ falls by $m$ times the *new* $x$.

:::piece rounds
:::

*Change the step, and look at the points.* Can you find a step for which the way closes after five rounds?

:::try ellipse
Show that a round does not change the number $x^2 + y^2 + mxy$. What does this say about the points if $0 < m < 2$?
+++ A hint
Call the new numbers $x' = x + my$ and $y' = y - mx'$. Look at $x'^2 + y^2 - mx'y$, in the middle of the round.
+++ Another hint
For the points, write the number as a sum of two squares, each with a positive factor.
+++ Ours
We have $x' - my = x$ and $y - mx' = y'$. So one can write the number in the middle of the round in two ways:
$$\begin{aligned} x'^2 + y^2 - mx'y &= x'x + y^2 \\ &= x^2 + y^2 + mxy, \\ x'^2 + y^2 - mx'y &= x'^2 + y\,y' \\ &= x'^2 + y'^2 + mx'y' . \end{aligned}$$
Now
$$x^2 + y^2 + mxy = \left(1 - \tfrac m2\right)(x^2 + y^2) + \tfrac m2\,(x + y)^2 .$$
For $0 < m < 2$ both factors are positive. As the number stays the same, $x^2 + y^2$ cannot get large. So the points stay on a closed curve around zero, an ellipse. For $m = 2$ the first factor is $0$, and the ellipse opens. That is why $2$ is the limit.
:::

So with a step smaller than $2$ the pair walks around zero for ever. Sometimes it comes back exactly.

:::law Rounds
Let $m = 2\sin\frac{j\pi}{k}$ with whole numbers $0 < j < k$ and $\frac jk \ne \frac12$. Then after $k$ rounds every pair is back in its place. So with this step length the end does not know the way.
:::

:::try rounds
Prove it.
+++ A hint
Let $x_0, x_1, x_2, \dots$ be the first number after $0, 1, 2, \dots$ rounds. Find a rule that gives $x_{n+1}$ from $x_n$ and $x_{n-1}$, without $y$.
+++ Another hint
Which rule do the numbers $\cos n\theta$ satisfy? Use $\cos(n+1)\theta + \cos(n-1)\theta = 2\cos\theta\cos n\theta$.
+++ Ours
We have $x_{n+1} = x_n + my_n$ and $x_n = x_{n-1} + my_{n-1}$, and $y_n = y_{n-1} - mx_n$. So
$$x_{n+1} - x_n = m y_{n-1} - m^2x_n = x_n - x_{n-1} - m^2x_n ,$$
and therefore
$$x_{n+1} + x_{n-1} = (2 - m^2)\,x_n .$$
Put $\theta = \frac{2j\pi}{k}$. As $m = 2\sin\frac\theta2$, we have $2 - m^2 = 2\cos\theta$. The numbers $\cos n\theta$ and $\sin n\theta$ satisfy the same rule. As $\theta$ is no multiple of $\pi$, $\sin\theta \ne 0$. So one can choose $\alpha$ and $\beta$ such that $\alpha\cos n\theta + \beta\sin n\theta$ is $x_0$ for $n = 0$ and $x_1$ for $n = 1$. By the rule it is then $x_n$ for all $n$. But these numbers repeat after $k$ rounds, since $k\theta$ is a multiple of $2\pi$. And if $x_k = x_0$ and $x_{k+1} = x_1$, then also $y_k = y_0$, since $my_k = x_{k+1} - x_k$ and $m \ne 0$.
:::

For $k = 6$ and $j = 1$ this is $m = 1$, our old walk around zero. For $k = 5$ we get two steps, $m = 1.1755\dots$ and $m = 1.9021\dots$, very near to $2$. The numbers $2\sin\frac{j\pi}{k}$ lie everywhere between $0$ and $2$: in each piece of this line, however short, there is one. So everywhere there are steps that forget.

:::try half
Let $m = \frac12$. This is none of the numbers in the law. Find nevertheless a history that brings every pair back.
+++ A hint
You may do the step $a$ several times at once. What is its length then?
+++ Another hint
Let the step in $x$ have the length $s$ and the step in $y$ the length $t$. Measure $y$ in another unit. What matters is only the product $st$.
+++ Ours
Take $aaaa$ and $B$ by turns. Four steps $a$ add $2y$ to $x$, and $B$ takes $\frac12x$ from $y$. Put $y = \frac z2$. Then the first adds $z$ to $x$, and the second takes $x$ from $z$, for $\frac z2 - \frac x2 = \frac{z - x}2$. So in $x$ and $z$ these are steps of length $1$, and after $6$ rounds all is back. The history has $30$ letters.
:::

In the same way all steps $\frac13$, $\frac14$, $\frac15, \dots$ forget. Is this the end of the story? Do all steps smaller than $2$ forget?

## A step of 0.414

Take $m = \sqrt2 - 1 = 0.414\dots$ Try some rounds in the piece. The points stay on an ellipse, much rounder than before. The step is small, it is less than half of the step $1$ that forgets so quickly. And yet:

:::law The twin
Let $u$ and $v$ be fractions, and let $m = u + v\sqrt2$. If $|u - v\sqrt2| \ge 2$, then with the step length $m$ no history with at least one step brings every pair back. However small $m$ is, the end knows the whole way.
:::

Here $u = -1$ and $v = 1$, and $-1 - \sqrt2 = -2.414\dots$ The small step has a *twin*, and the twin is long.

:::try twin
Prove it.
+++ A hint
Let a fixed history go with an unknown step length $m$. What do you get for the numbers in the pair, if you do not put in a value for $m$?
+++ Another hint
You get polynomials in $m$ with whole numbers. When can such a polynomial be $0$ for $m = u + v\sqrt2$?
+++ Ours
Let a history with at least one step be given. Leave $m$ as an unknown number, and let $(1,0)$ and $(0,1)$ go the way. In each step a number is multiplied by $m$ and added or subtracted. So at the end there are two pairs of polynomials in $m$ whose coefficients are whole numbers. The history brings every pair back exactly if $(1,0)$ and $(0,1)$ come back, since every other pair is put together from these two. So it brings all back exactly if four polynomials $P_1, \dots, P_4$ with whole coefficients are $0$ for the value of $m$.

Now put $m = u + v\sqrt2$ into such a polynomial and calculate. As $(\sqrt2)^2 = 2$, one gets $r + s\sqrt2$ with fractions $r$ and $s$. If one puts in $u - v\sqrt2$, one gets $r - s\sqrt2$, because all rules for calculating are the same if one writes $-\sqrt2$ in place of $\sqrt2$. And $\sqrt2$ is not a fraction. So $r + s\sqrt2 = 0$ only if $r = s = 0$, and then $r - s\sqrt2 = 0$ as well.

So if the history brought all pairs back with the step $m$, it would do so with the step $m' = u - v\sqrt2$, too. But $|m'| \ge 2$. For $m' \ge 2$ this contradicts the law on long steps. For $m' \le -2$ exchange the names of $a$ and $A$, and of $b$ and $B$. This gives the step $-m'$.
:::

This is a strange kind of proof. For $m = \sqrt2 - 1$ one sees nothing. The points go round and round, on the picture no step betrays itself. The reason for the good memory is not in the picture. It is in another picture, that of the twin, where every step is a great jump. And no polynomial with whole coefficients can tell the two apart.

:::try everywhere
Show that there are steps that remember everywhere between $0$ and $2$: in each piece of this line, however short.
+++ A hint
Look at $m = k\sqrt2 - l$ with positive whole numbers $k$ and $l$. What is its twin?
+++ Another hint
Use that the numbers $\sqrt2, 2\sqrt2, 3\sqrt2, \dots$, without their whole parts, come as near as you like to every number between $0$ and $1$, again and again.
+++ Ours
The twin of $k\sqrt2 - l$ is $-k\sqrt2 - l$, and for $k, l \ge 1$ it is less than $-2$. So all these steps remember.

Let a short piece of the line between $0$ and $2$ be given, and a number $t$ in it that is no whole number. There are infinitely many $k$ for which $k\sqrt2$ without its whole part is as near to $t$ without its whole part as we like. For such a $k$, subtract from $k\sqrt2$ the right whole number $l$, so that the difference is near to $t$. If $k$ is large, $l$ is positive. (That the parts after the point come near to every number is proved [here](A:nt.approx.kronecker).)
:::

So between $0$ and $2$ the two kinds lie as close together as fractions and other numbers. Nobody can see on the picture to which kind a step belongs.

:::try unknown
The number $\pi$ satisfies no equation $P(\pi) = 0$ in which $P$ is a polynomial with whole coefficients that are not all $0$. (Ferdinand von Lindemann proved this in $1882$.) What happens with the step $m = \frac{\pi}{4}$?
+++ Ours
It remembers everything. If a history brought all pairs back with this step, four polynomials with whole coefficients would be $0$ for $\frac\pi4$. A polynomial in $\frac\pi4$ becomes one in $\pi$ with whole coefficients if one multiplies by a power of $4$. So all coefficients of the four polynomials would be $0$. But then they would be $0$ for *every* $m$, also for $m = 2$, and this contradicts the law on long steps.
:::

So a number that obeys no equation is the best step of all: whatever is true for it is true for every step.

:::found
The end may know the whole way without showing it. It is enough that a twin shows it. And what is true for an unknown step cannot fail for all steps.
:::

# Four more
@ Where would you look?

In each of these you must find for yourself what shows the last step, or the word that comes back.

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

For the third one the twin is short as well, and this proves nothing. We calculate $m^2 = \frac{3 - \sqrt5}{2}$ and $2 - m^2 = \frac{1 + \sqrt5}{2} = 2\cos 36^\circ$. So $\theta = 36^\circ$, and after $10$ rounds every pair is back. (Indeed $m = 2\sin 18^\circ$.) This step forgets.
:::

## Still open

**Fractions.** Among the step lengths one kind of number is missing: the fractions between $0$ and $2$. A fraction is its own twin. For no fraction in this part of the line does anybody know that it remembers. Roger Lyndon and Joseph Ullman asked whether all of them forget. For $m = \frac sr$ with $s$ from $1$ to $5$ this is a consequence of a theorem by [Sang-hyun Kim and Thomas Koberda](https://arxiv.org/abs/1901.06375) from $2019$. In a [paper that was last changed in July 2026](https://arxiv.org/abs/2512.20524) Wonyong Jang and Dongryung Yi call it a long-standing open problem.

**Two machines.** Whether $x \mapsto \lambda x$ and $x \mapsto \mu x + 1$ forget, for two given fractions: no method is known that always gives an answer. For steps with *three* numbers, where each new number is a sum of multiples of the old ones with whole factors, it is even known that there is no such method. David Klarner, Jean-Camille Birget and Wade Satterfield published this in $1991$. A gap in their proof was closed [thirty years later](https://arxiv.org/abs/2112.02408), but by then Julien Cassaigne, Tero Harju and Juhani Karhumäki had already proved more in another way. For steps with two numbers it is an open question.

:::answer 3
**When does the end know the whole way?** Where would you look first, if somebody gave you two steps that you have never seen?
:::

:::ours
The end knows the way if and only if the steps obey no rule of their own: no two histories have the same effect. (If steps can be taken back, a step and its opposite cancel. That does not count, and it is the only rule.) Such steps are called *free*.

To *prove* it, look for a place where the last step shows. The larger number, the left or the right half of the line, the jump out of one part of the plane into another. If the last step always shows, everything shows. If you see no such place, the steps may have a twin where it can be seen.

To *disprove* it, one word is enough. It may be a law that holds for everybody, as for turns and shifts. It may come from a special length, as with the rounds that close. It may be hidden until the twenty-seventh step.

Between the two there is no method that always works. Two bricks are the happy exception: they remember everything, or they are repetitions of one word.
:::
