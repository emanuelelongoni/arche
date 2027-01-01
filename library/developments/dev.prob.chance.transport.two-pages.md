---
id: dev.prob.chance.transport.two-pages
title: What does a random variable forget?
status: draft
commission: the reading "what-does-variable-forget" of the inquiry "chance-means" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.chance.transport.two-pages/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.symmetry.nine-or-ten, dev.set.maps.there-and-back.questions-at-a-distance]
---

You throw a fair die a hundred times, each throw independently of the others, and write down the number on the top. A friend lies under the glass table and writes down the number on the bottom. Now each of you has a page with a hundred numbers.

A stranger finds one of the two pages, with nothing on it but the numbers. Can the stranger tell whose it is?

And then the stranger finds the other page, and lays them side by side. What can be seen now?

:::write guess line | Your guess
What can the stranger find out from one page, and what from two?
:::

## Sand slides down to the values

An outcome is a side of the die, and we name it by the number that is painted on it when it lies on top. Each of the six outcomes has the weight $\frac16$, since [turning the die changes no chance](/read/dev.prob.chance.symmetry.nine-or-ten). Your page and your friend's page ask each outcome a question. Yours is $X(\omega) = \omega$. On a die opposite sides have the sum $7$, so your friend's is $Y(\omega) = 7 - \omega$.

A map from the set of outcomes to some other set is called a *random variable*. [The name is old and misleading][^name], for it is a map like any other. What is random is only where we stand when we apply it.

[^name]: *Neither random nor a variable.* The word comes from a time when one thought of a number that chance makes jump about. Think of a question that is put to the outcome. The question is fixed, and only the outcome varies.

What does a page show in the long run? It shows how often each value comes. So look at the values and ask how much chance lies on each. Again think of the chance as sand on the outcomes. The map $X$ is a bundle of slides, one from each outcome $\omega$ to its value $X(\omega)$, and the sand runs down. [Where slides meet, their sand is added.][^slides]

[^slides]: ![slides]
  Toss a fair coin three times, each time independently of the others, and count the heads. Eight outcomes of weight $\frac18$ slide to four values. The heaps are $\frac18, \frac38, \frac38, \frac18$.

So the value $s$ gets the weight $P(X = s)$, the sum of the weights of all outcomes that $X$ sends to $s$. And a set $B$ of values gets $P_X(B) = P(X \in B)$. This is again a probability, but one on the values. It is called the *law* of $X$, or its *distribution*.

:::pause no
Your page and your friend's page belong to two different maps. Are their laws different?
+++
No. Each value from $1$ to $6$ comes from exactly one side, both for $X$ and for $Y$. So both laws give the weight $\frac16$ to each value.
:::

The same is true of whole pages. As the throws are independent, all lists of a hundred numbers have the same chance. Paint the die anew, and write $7 - x$ on each side in place of $x$. The die does not care which number is painted where, so this changes no chance, and it exchanges your page with your friend's. So each page of a hundred numbers is as likely for you as for your friend. *The stranger with one page cannot tell whose it is.* 

## What the law still knows

The law has forgotten the outcomes. Which questions about $X$ can it still answer?

Take the three tosses of a fair coin, with $X$ as the number of heads. Somebody pays you $(X - 1)^2$ coins. How much is that on average? Go back to the outcomes: add the payments for the eight words, each of which has the weight $\frac18$.

$$\underset{TTT}{1} + \underset{HTT}{0} + \underset{THT}{0} + \underset{TTH}{0} + \underset{HHT}{1} + \underset{HTH}{1} + \underset{THH}{1} + \underset{HHH}{4} = 8 .$$

Times $\frac18$ this is $1$. We call it the *expectation* $E\bigl((X-1)^2\bigr)$. In general, for a random variable $Z$ whose values are numbers, $E(Z)$ is the sum of $Z(\omega)P(\omega)$ over all outcomes.

:::pause
You have lost the list of the eight words. All you have is the law of $X$, the weights $\frac18, \frac38, \frac38, \frac18$ on $0, 1, 2, 3$. Can you still find the average payment? Why does it come out the same?
+++
Yes: $1 \cdot \frac18 + 0 \cdot \frac38 + 1 \cdot \frac38 + 4 \cdot \frac18 = 1$.

The payment is the same for all words with the same number of heads. So in the long sum we may put these words together first. The words with the value $s$ contribute $(s - 1)^2$ times the sum of their weights, and this sum is $P(X = s)$.
:::

This step is worth looking at closely, for every calculation with averages rests on it. *Each outcome has exactly one value. So any sum over the outcomes can be sorted by the values:*

$$\sum_{\omega} f(\omega) = \sum_{s} \; \sum_{X(\omega) = s} f(\omega) .$$

On the right every outcome occurs once, with its own value $s = X(\omega)$. The set of all $\omega$ with $X(\omega) = s$ is the *fibre* of $X$ over $s$. A map cuts the set of outcomes into its fibres, [and what it forgets is where in a fibre one was](/read/dev.set.maps.quotient.what-a-map-forgets). Here the fibres also have weights.

Now let $g$ be any map on the values. In the variable $g(X)$ the sand slides twice, first with $X$ and then with $g$. It arrives where $g(X(\omega))$ is, and nobody sees whether it rested on the way.

:::atom prob.chance.transport | Chances and averages from the law alone
Let $X$ be a random variable on a finite set of outcomes, with values in a finite set $S$.

With the weights $P(X = s)$ the set $S$ is itself a finite probability space.

For a map $g$ on $S$ the law of $g(X)$ depends only on $g$ and on the law of $X$: a set $C$ gets the weight $P(g(X) \in C) = P_X(g^{-1}(C))$.

If the values of $g$ are real numbers, then
$$E(g(X)) = \sum_{s \in S} g(s)\,P(X = s) .$$
:::

:::pause
Show the three parts. For the first and the last one use the sorted sum. For the middle one say what $g(X(\omega)) \in C$ means for the value $X(\omega)$.
+++
Take $f(\omega) = P(\omega)$. Sorted by the values, the sum $1$ of all weights becomes the sum of all $P(X = s)$. So these are weights $\ge 0$ with the sum $1$.

$g(X(\omega)) \in C$ [means the same as](/read/dev.set.maps.there-and-back.questions-at-a-distance) $X(\omega) \in g^{-1}(C)$. So the two events are equal, and they have the same chance.

Take $f(\omega) = g(X(\omega))P(\omega)$. On the fibre over $s$ the first factor is $g(s)$ everywhere, and it can be taken out. What remains is $g(s)$ times the sum of the weights in this fibre, $g(s)P(X = s)$.
:::

People use the last formula so naturally that they often forget that there is something to prove. So it has got a teasing name, the *law of the unconscious statistician*.

::drills heaps

## Two pages side by side

No stranger will notice if one page takes the place of the other. So the two variables are as good as equal, aren't they? Let us make use of that. You add the number on the top to both pages. The first page then shows $X + X$, and the second one shows $Y + X$. As $X$ and $Y$ have the same law, the new pages should have the same law too.

:::pause
Do they? Write down the new numbers for each side of the die.
+++
$X + X = 2X$ is one of $2, 4, 6, 8, 10, 12$, each with the chance $\frac16$. But $Y + X = 7$, always. The second page is a hundred times the number seven.
:::

So something was wrong with "as good as equal". And in fact $X$ and $Y$ are *never* equal, for $X + Y = 7$ is an odd number.

:::atom prob.chance.false-same-law | The same law is not the same variable
*It is false* that one may replace a variable by another one with the same law, if a third variable is there, too. The top $X$ and the bottom $Y$ of a die have the same law. But $X + X$ takes six different values, and $Y + X$ is always $7$.
:::

What has been lost? The law of $X$ says how much sand lies on each value, and it does not say *which* sand. The value $2$ of $X$ and the value $5$ of $Y$ come from the same side of the die. One page alone never shows which numbers belong together, and [both together do][^square]: wherever a $2$ stands on yours, a $5$ stands on your friend's.

[^square]: ![square]
  Where the sand lies on the pairs: on the left $(X, X)$, on the right $(X, Y)$. Every column holds one sixth, and so does every row. From the margins alone one cannot tell the two pictures apart.

*To ask about two variables, make them one.* Send each outcome to the pair $(X(\omega), Y(\omega))$. This is one map with pairs as its values, and so it has a law, the *joint law* of $X$ and $Y$. It lies on a square, and the laws of $X$ and of $Y$ are what is left if one sweeps the square together into columns, or into rows. Then the theorem applies again: the joint law determines the law of everything that one calculates from the pair, like $X + Y$, and the chance of everything that one can say about its value, like $X = Y$.

:::pause no
The stranger now has both pages, and sees that any two numbers side by side have the sum $7$. Can the stranger tell at last which of the two pages is yours?
+++
No. Paint $7 - x$ in place of $x$ on each side once more. This exchanges the two pages and changes no chance. So the pair $(Y, X)$ has the same law as the pair $(X, Y)$. The joint law tells how the two lie together. Whose is whose it has forgotten, too.
:::

:::pause
Without the joint law, is there anything left that one can know about $X + Z$ from the laws of $X$ and $Z$? Compare the averages of $2X$ and of $X + Y$ for the die.
+++
Both averages are $7$. The average of a sum is the sum of the averages, $E(X + Z) = E(X) + E(Z)$, since one can add outcome by outcome. So the average of a sum is always known from the two laws, although the law of the sum in general is not. This small fact is stronger than it looks. [It solves problems that seem hopeless.](/read/dev.prob.independence.only-sums.ten-million-hats)
:::

Now make a variable of your own. Below, you say which number each side of the die gets. Then a second variable $Y$ is made that has the same law as yours, and you choose how the two lie together. Can you find other numbers than those of a die for which the sum is always the same?

::live prob-chance/own-variable

:::pause
For which of your variables $X$ can the sum $X + Y$ be always the same number $c$?
+++
Then $Y$ has to be $c - X$. So it works exactly if $c - X$ has the same law as $X$. So look at your six numbers for $X$: each number $s$ must occur as often as $c - s$. The heaps of $X$ then look the same in a mirror that stands at $\frac c2$, and this is the average of $X$. (The drawing shows the heaps of the sum. There a single heap is left, at $c$, if you let large meet small.)
:::

How many variables with your law are there? One can hand out the same six numbers to the six sides in another order, and this is the only freedom. If your six numbers are all different, [there are $6! = 720$ ways](/read/dev.comb.tally.multinomial.how-many-choices), and fewer if some are equal. *So this is what the law forgets: which of these it came from.*

::drills together

## Forgetting is a freedom

One can turn the loss into a gain. If a question can be answered from the law of $X$ alone, then we may replace $X$ by any variable with the same law. So we choose one that is good for us.

What is the average of a die? Do not add anything. Your page and your friend's page have the same law, so they have the same average $m$. But together they always show $7$. So $m + m = 7$, and $m = \frac72$.

:::pause
Throw three fair dice, independently of each other. How likely is it that the sum is at most $10$? You need not count a single outcome.
+++
One half. Let $S$ be the sum of the tops and $T$ the sum of the bottoms. All $216$ outcomes are equally likely, and turning all three dice upside down exchanges tops and bottoms. So $S$ and $T$ have the same law, and $S + T = 21$. So $S$ is at most $10$ exactly if $T$ is at least $11$. This is just as likely as that $S$ is at least $11$. One of the two events "$S \le 10$" and "$S \ge 11$" always happens, and never both. So each has the chance $\frac12$.
:::

Sometimes the good partner has to be built first. Two coins are not fair. The first shows heads with the chance $\frac25$, the second with the chance $\frac35$. Each is tossed $100$ times, and its tosses are independent of each other. Clearly the second one is more likely to show at least $50$ heads. *Clearly?* To calculate both chances one has to add long sums, and then to compare them.

Instead, take a fair die with ten sides, numbered from $1$ to $10$. Throw it once for each toss, independently, and let *both* coins be read from it: the first shows heads if the number is at most $4$, and the second if it is at most $6$. Each coin has the chance that it should have, and its hundred tosses are independent. So each series of heads and tails has the right chance for it. Now whenever the first shows heads, the second does so too. After $100$ throws the second has at least as many heads as the first, in every single outcome. So whenever the first has reached $50$, the second has too. And if every throw shows a $5$, only the second has. This happens with the chance $10^{-100}$, which is tiny and not $0$. So its chance is truly larger.

The chance of at least $50$ heads for the first coin only depends on the law of its own tosses, and the same holds for the second one. So the comparison is right for any two such coins, also if they lie in different cities and have never met. This trick is called a *coupling*: one lets two variables with given laws live on the same outcomes, side by side, as one likes it best.

:::write whole-proof proof | Averages from the law
Let $X$ be a random variable on a finite probability space with values in a finite set $S$, and $g$ a map from $S$ to the real numbers. Prove without looking back that $E(g(X)) = \sum_{s \in S} g(s)\,P(X = s)$. Then say in one sentence why two variables with the same law have the same average of $g$.
+++ hint
Sort the outcomes by their values.
+++
By definition $E(g(X)) = \sum_\omega g(X(\omega))P(\omega)$. Every outcome $\omega$ belongs to exactly one $s \in S$, namely to $s = X(\omega)$. So the sum is
$$\begin{aligned} \sum_{s \in S} \; \sum_{X(\omega) = s} g(X(\omega))P(\omega) &= \sum_{s \in S} g(s) \sum_{X(\omega) = s} P(\omega) \\ &= \sum_{s \in S} g(s)\,P(X = s) . \end{aligned}$$
A value $s$ that is never taken gives an empty inner sum, and $P(X = s) = 0$ too.

The right side contains only $g$ and the weights $P(X = s)$. So if $Y$ has the same weights, $E(g(Y))$ is the same number.
:::

:::recall guess
From one page the stranger learns the law of the die, as well as a hundred throws can show it, and nothing about the side of the table. From two pages the stranger sees that each pair of numbers has the sum $7$, which no single page contains. But whose page is whose, the stranger never learns. You wrote:
:::

[When somebody tells you an average, is it always clear which weights they used?](/read/dev.prob.chance.functional.two-buses)

There is another way to keep the law of a die: as the coefficients of a polynomial, in which the chance of the number $s$ stands before $t^s$. If two dice are independent, the polynomial of their sum is the product of the two polynomials. This is how one finds [two dice with strange numbers whose sum has the same law as that of two ordinary dice](/read/dev.comb.genfun.operations.series-multiply).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A random variable is a map. It carries the weight of each outcome to its value, and what arrives is its law.
- To add over the outcomes, sort them by their values.
- The law tells how likely the values of this one variable are, and every average that one can calculate from them. For a question about two, look at the pair as one variable.
- Two variables with the same law need not be equal, not even once. But if only the law matters, choose the one that makes the question easy.
:::

## Problems

::problem x.prob.chance.three-dice-in-a-circle

:::write closest proof | As equal as possible
Let $X$ and $Y$ be random variables with values in a finite set $S$, on one finite probability space. Write $p_s = P(X = s)$ and $q_s = P(Y = s)$.

(a) Show that $P(X = Y) \le \sum_{s \in S} \min(p_s, q_s)$.

(b) Let $X$ be the number of heads in two independent tosses of a fair coin, and let $Y$ take the values $0, 1, 2$ with the chance $\frac13$ each. How large can $P(X = Y)$ be at most, by (a)? Fill a square of $3 \times 3$ places with weights that have these two laws as column sums and row sums and reach the bound.

(c) Show that for any two laws on $S$ there are such weights that reach the bound in (a).
+++ hint
(a) Sort the event $X = Y$ by the common value.
+++ hint
(c) First put $\min(p_s, q_s)$ on each place $(s, s)$ of the diagonal. What is left over in the columns, what in the rows, and can one share it out?
+++
(a) The event $X = Y$ is cut by the common value into the events "$X = s$ and $Y = s$". Such an event is contained in $X = s$ and in $Y = s$, so its chance is at most $p_s$ and at most $q_s$. Add over $s$.

(b) The weights are $\frac14, \frac12, \frac14$ and $\frac13, \frac13, \frac13$. The bound is $\frac14 + \frac13 + \frac14 = \frac56$. Put these three numbers on the diagonal. The column for $X = 1$ still needs $\frac12 - \frac13 = \frac16$. The rows for $Y = 0$ and $Y = 2$ still need $\frac1{12}$ each. So put $\frac1{12}$ on the places $(1, 0)$ and $(1, 2)$. All other places get $0$.

(c) Let $m_s = \min(p_s, q_s)$ and put $m_s$ on the place $(s, s)$. The column $s$ still needs $a_s = p_s - m_s \ge 0$, and the row $t$ still needs $b_t = q_t - m_t \ge 0$. Both have the same sum $d = 1 - \sum_s m_s$. If $d = 0$ we are done. Otherwise add $\frac{a_s b_t}{d}$ to each place $(s, t)$. The column $s$ gets $\frac{a_s}{d}\sum_t b_t = a_s$ in addition, and the row $t$ gets $b_t$. For each $s$ one of $a_s, b_s$ is $0$, so nothing is added on the diagonal. With these weights on the pairs, the two coordinates have the right laws, and they agree with the chance $\sum_s m_s$.

*The number $d$ tells how far apart two laws are: the smallest chance with which two variables with these laws can differ. It is called the distance in total variation.*
:::
