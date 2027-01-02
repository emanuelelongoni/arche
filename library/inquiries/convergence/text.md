title: Sooner or later
question: What replaces a sequence?
design: convergence
needs: limits of sequences of numbers, harmonic sums and the logarithm; countable and uncountable sets; open and closed sets in two places
colour: #3d6b00
form: chapters

# Three phones
@ Can something settle down although there is no clock?

Three people share a counter on their phones. Whoever buys an apple presses a button, and all want to know how many apples have been bought. But the phones are not always connected. Messages arrive late, in the wrong order, and some of them twice.

:::piece phones
:::

*Try the simple rule first*: whoever receives a message adds the number in it to their own. Press each button once, and then send messages. Can you bring all three phones to the same number again? Here each message arrives at once. So whoever receives one shows more than the sender, and you cannot.

There is no first message and no last one that all three would agree on. Each phone has its own story. And yet we want to say: sooner or later all will show the right number.

:::try twice
Find a rule with which it works, whatever the order of the messages is and however often they arrive. Each phone may remember more than a single number.
+++ A hint
What goes wrong if the same message arrives twice? With which way of joining two numbers does it do no harm if one joins the same number once more?
+++ Ours
Each phone keeps three numbers: how many apples the first person has bought, how many the second, how many the third, as far as this phone knows. One's own number grows with one's own button only. A message contains all three numbers. Whoever receives it keeps, for each person, the *larger* of the two numbers, the old one and the new one. The display shows the sum of the three.

For one person the larger number is always the more recent one. So nothing is counted twice, and nothing is lost. Once each phone has heard, directly or through others, of the last press of each button, all show the same, and it is the truth.
:::

The plus sign was to blame. With "the larger one" three things hold that one needs here. Write $a \vee b$ for what comes of joining $a$ and $b$.

:::law In whatever order
Let a way of joining have these properties: $a \vee b = b \vee a$, and $(a \vee b) \vee c = a \vee (b \vee c)$, and $a \vee a = a$. Then the result of joining depends only on *which* things have been joined, and not on the order, the grouping or the number of times.
:::

*Proof.* By the first two rules one may leave out the brackets and change the order. So bring equal things together. By the third rule two equal ones in a row count as one. What remains is each thing once. $\square$

Computer scientists [build shared calendars and texts on this law](https://en.wikipedia.org/wiki/Conflict-free_replicated_data_type).

:::try removal
Three people share a list of things to buy. Joining two lists means to take everything that is on one of the two. That obeys the three rules. Now somebody crosses out the milk. What happens when the next message comes? Find a remedy.
+++ A hint
The phone that receives an old list does not know whether the milk is missing there or has been crossed out here.
+++ Ours
The milk comes back: on some other phone it is still on the list, and joining brings it in again.

Keep two lists, one with all that has ever been written down and one with all that has ever been crossed out. Both only grow, and one joins both. On the list is what is in the first and not in the second. So crossing out wins for ever. Whoever wants milk again has to write down a new entry with a name of its own, say "milk, the second time". The price is that one can never forget the entries that are crossed out.
:::

:::try gossip
Four phones each know one piece of news that the others do not know. Two phones can call each other, and afterwards both know all that either of them knew. Bring all the news to all four with four calls. Then show that three calls are never enough.
+++ A hint
Which pairs do you let speak first? For the second part ask who can know everything after the second call.
+++ Ours
Call the phones $a, b, c, d$. First $a$ with $b$, then $c$ with $d$, then $a$ with $c$, then $b$ with $d$. After the third call $a$ and $c$ know everything, after the fourth also $b$ and $d$.

After one call each phone knows at most two pieces. A phone that knew all four after the second call would have to speak in this call with one that knows the two others, and for that two calls were needed before. So after two calls nobody knows everything. The third call gives the whole news to at most two phones, namely to the two that speak. The other two do not have it.
:::

What is the "sooner or later" here? Not a number of seconds. It is a *stage*: a set of messages that have arrived. Let us call a stage *later* than another one if it contains all its messages. Of two stages neither need be later. But they always have a common later one, the one at which both sets have arrived. And this is all that one needs in order to say that something settles.

Look at one phone, and count a press of its own button as a message too. At each stage $i$ it shows a number $a_i$.

:::law What settles
Let there be stages, at least one, such that any two have a common later one. Let a number $a_i$ belong to each stage $i$. We say that the numbers *settle at* $L$ if for each $\varepsilon > 0$ there is a stage from which on, at it and at all later ones, the distance from $a_i$ to $L$ is less than $\varepsilon$. They cannot settle at two different numbers.
:::

:::try one
Prove the last sentence. Then show: if the numbers never fall from a stage to a later one, and if they all stay below some bound, then they settle.
+++ A hint
For the second part take the least of all bounds.
+++ Ours
Suppose that they settle at $L$ and at $M$, with $L \neq M$. Take $\varepsilon = \frac12|L - M|$. There is a stage from which on all are nearer to $L$ than $\varepsilon$, and one from which on all are nearer to $M$. At a common later stage both hold, and this is impossible.

For the second part let $L$ be the least number that is not exceeded by any $a_i$. For $\varepsilon > 0$ the number $L - \varepsilon$ is exceeded by some $a_i$, as $L$ is the least bound. At all stages later than $i$ the numbers are at least $a_i$ and at most $L$. So they are nearer to $L$ than $\varepsilon$.
:::

The phones are such a case. With the good rule the number on a phone never falls, and it is at most the number of apples.

The places $1, 2, 3, \dots$ of a sequence are stages too, lined up. Here it is clear that one never needed the line. Nobody asked how many stages come before, and nobody asked which one comes next.

:::read R:dev.top.net.recover.stages | Stages that are not lined up
:::

:::answer 0
A first answer, however rough. **What replaces a sequence?** What do the phones have in place of a clock?
:::

# What share begins with a one?
@ Can a simple question about all numbers have no answer?

Of the numbers $1, 2, 3, \dots$ half are even. Of the numbers up to $n$ the share of the even ones is $\frac12$ or a little less, and it settles at $\frac12$.

What share of the numbers begins with the digit $1$? These are $1$, then $10$ to $19$, then $100$ to $199$, and so on.

:::piece share
:::

*Move along.* Up to $9$ it is one of nine. From $10$ to $19$ the share climbs to more than a half. Then it sinks slowly until $99$, where it is again exactly $\frac19$. And so on for ever.

:::try bounds
Show that the share is exactly $\frac19$ for $n = 10^k - 1$. What does it come near to for $n = 2 \cdot 10^k - 1$, if $k$ grows? So does it settle?
+++ Ours
Up to $10^k - 1$ there are $1 + 10 + \dots + 10^{k-1} = \frac{10^k - 1}9$ numbers that begin with $1$. That is one ninth.

Up to $2 \cdot 10^k - 1$ there are $\frac{10^{k+1} - 1}9$ of them, out of $2 \cdot 10^k - 1$. The quotient tends to $\frac{10}{18} = \frac59$.

So the share comes again and again to $\frac19$ and again and again near to $\frac59$. It does not settle.
:::

One does not give up so quickly. If something swings, take the average. Let $s_n$ be the share up to $n$, and let $m_n = \frac1n(s_1 + \dots + s_n)$. This is the average of all shares so far, and it swings less.

:::try again
Does $m_n$ settle? Compare the average of the $s_j$ for $j$ from $10^k$ to $2 \cdot 10^k$ with the average for $j$ from $5 \cdot 10^k$ to $10 \cdot 10^k$.
+++ A hint
If $m_n$ settled at $c$, then the average of the $s_j$ for $j$ from $n$ to $2n$ would settle at $c$ too, for it is about $2 m_{2n} - m_n$.
+++ Another hint
Write $j = t \cdot 10^k$. For $1 \le t \le 2$ the share is about $\frac{1/9 + (t - 1)}{t}$, and for $2 \le t \le 10$ it is about $\frac{10/9}{t}$.
+++ Ours
Suppose that $m_n$ settles at $c$. The sum of the $s_j$ for $n < j \le 2n$ is $2n\,m_{2n} - n\,m_n$. Divided by $n$ it is $2m_{2n} - m_n$, and this settles at $2c - c = c$.

For $n = 10^k$ this average comes near to the area under $\frac{1/9 + t - 1}{t} = 1 - \frac{8}{9t}$ for $t$ from $1$ to $2$. That is $1 - \frac89 \ln 2 \approx 0.384$. For $n = 5 \cdot 10^k$ it comes near to a fifth of the area under $\frac{10}{9t}$ for $t$ from $5$ to $10$, and that is $\frac29 \ln 2 \approx 0.154$. These are different numbers. So $m_n$ does not settle.
:::

And the averages of the averages? They swing still less, and they do not settle either. Betty Flehinger [studied this in 1966](https://doi.org/10.1080/00029890.1966.11970894). However often one averages, the upper and the lower end remain apart. But they come nearer and nearer to each other, and between them lies always the same number, $\log_{10} 2 \approx 0.301$.

One can come to this number in one step, if one weighs in another way.

:::law With the weights one over k
Give the number $k$ the weight $\frac1k$. The weight of all numbers up to $n$ that begin with $1$, divided by the weight of all numbers up to $n$, tends to $\log_{10} 2$.
:::

:::try weights
Prove it.
+++ A hint
What do the numbers from $10^j$ to $10^{j+1} - 1$ weigh together? And those among them that begin with $1$?
+++ Ours
The sum of $\frac1k$ for $k$ from $a$ to $b - 1$ lies between $\ln \frac ba$ and $\ln \frac ba + \frac1a - \frac1b$, as one sees by comparing it with the area under $\frac1x$. So the numbers from $10^j$ to $10^{j+1} - 1$ weigh nearly $\ln 10$ together, with an error below $10^{-j}$. Those with a $1$ in front, from $10^j$ to $2 \cdot 10^j - 1$, weigh nearly $\ln 2$.

All errors together stay below $\frac{10}9$. The last block may be cut off, and that changes each of the two weights by less than $4$. So up to $n$, with $k$ digits, the one weight is $k \ln 2$ and the other one $k \ln 10$, up to errors that stay below a fixed bound. The quotient tends to $\frac{\ln 2}{\ln 10} = \log_{10} 2$.
:::

:::try digits
Let $d$ be one of the digits from $1$ to $9$. What does the same way of weighing say about the numbers that begin with $d$? Add up what you get for all nine digits.
+++ Ours
Among the numbers from $10^j$ to $10^{j+1} - 1$ those with $d$ in front go from $d \cdot 10^j$ to $(d + 1) \cdot 10^j - 1$. They weigh nearly $\ln \frac{d+1}{d}$. So the answer is $\log_{10}\bigl(1 + \frac1d\bigr)$. For $d = 9$ this is only about $0.046$.

The sum over all nine digits is the logarithm of $\frac21 \cdot \frac32 \cdots \frac{10}9 = 10$, so it is $1$, as it should be.
:::

Is that now the right answer, or only another one? At least it does not contradict the first.

:::try agree
Let $A$ be a set of whole numbers such that the share of $A$ up to $n$ settles at $c$. Show that the share with the weights $\frac1k$ settles at $c$ too.
+++ A hint
Let $s_k$ be the share up to $k$. Among $1, \dots, k$ there are $k s_k$ members of $A$. So $k$ itself contributes $k s_k - (k - 1) s_{k-1}$.
+++ Ours
The weight of the members of $A$ up to $n$ is the sum over $k \le n$ of $\frac1k\bigl(k s_k - (k-1)s_{k-1}\bigr)$. Collect what belongs to the same $s_k$: for $k < n$ it is $s_k\bigl(1 - \frac{k}{k+1}\bigr) = \frac{s_k}{k+1}$, and at the end $s_n$ remains. So the weight is
$$s_n + \frac{s_1}2 + \frac{s_2}3 + \dots + \frac{s_{n-1}}n .$$
This is an average of the $s_k$, up to the factor $1 + \frac12 + \dots + \frac1n$, by which we divide in the end. The $s_k$ are near $c$ from some place on. The few before that place do not matter, because the sum of all weights grows beyond all bounds. So the quotient tends to $c$.
:::

So the second way answers more questions than the first and never gives a different answer where both have one. Is there a third way that answers still more? And a last one that answers them all?

:::try none
Find a set of numbers for which the weights $\frac1k$ do not help either.
+++ A hint
In the sum of the weights the number of digits is what counts. Repeat the trick.
+++ Ours
Take all numbers for which the *number of digits* begins with $1$. So numbers with $1$ digit belong to it, and those with $10$ to $19$ digits, with $100$ to $199$ digits, and so on. Numbers with $d$ digits weigh about $\ln 10$ together, whatever $d$ is. So the share with these weights, up to the end of the numbers with $d$ digits, is about the share of the numbers up to $d$ that begin with $1$. And that does not settle.

There are weights that become small a little faster and can deal with this set as well, for example $\frac1{k \ln k}$ for $k \ge 2$. But as long as the sum of the weights grows beyond all bounds, and each weight is small beside the sum of those before it, some set stays open: take numbers in until the share is above $\frac23$, leave numbers out until it is below $\frac13$, and so on.
:::

:::read R:dev.ana.tauberian.methods.doubling-for-ever | How one gives a value to a sum that does not settle
:::

# Somebody has to decide
@ Can every bounded sequence get a value?

Each way of averaging that we tried leaves some questions open. Let us ask for everything at once, and see what it costs.

We look for a rule LIM that gives a number to *each* bounded sequence $a = (a_1, a_2, a_3, \dots)$, and such that

1. if $a$ settles at $L$, then $\operatorname{LIM} a = L$;
2. $\operatorname{LIM}(a + b) = \operatorname{LIM} a + \operatorname{LIM} b$ and $\operatorname{LIM}(a \cdot b) = \operatorname{LIM} a \cdot \operatorname{LIM} b$, where one adds and multiplies place by place.

So that one can calculate with it as with limits.

:::try bits
What can $\operatorname{LIM} a$ be if only the numbers $0$ and $1$ occur in $a$? For a set $A$ of places let $a$ be $1$ at the places in $A$ and $0$ at the others, and call $A$ *strong* if this $a$ has the value $1$. What do you learn about the strong sets?
+++ A hint
If $a$ consists of $0$ and $1$, then $a \cdot a = a$.
+++ Ours
Let $v = \operatorname{LIM} a$. As $a \cdot a = a$, we have $v^2 = v$. So $v$ is $0$ or $1$.

The sequence $0, 0, 0, \dots$ has the value $0$, so the empty set is not strong. If $A$ and $B$ are strong, then the product of their sequences has the value $1 \cdot 1$, and it belongs to the common part of $A$ and $B$. So the common part is strong. Exactly one of $A$ and the rest of the places is strong, for the two sequences add up to $1, 1, 1, \dots$, and one of the two values must be $1$ and the other one $0$. If $A$ is strong and $B$ is larger, $B$ is strong: otherwise the rest of $B$ would be strong, and it has nothing in common with $A$. And no finite set is strong, since its sequence settles at $0$.
:::

So whoever wants such a rule has to hold a vote among the places $1, 2, 3, \dots$ For each question with yes or no there has to be a decision which side is the majority. We call a family of strong sets with all these properties a *voting rule*:

- the empty set is not strong, and no finite set is;
- what two strong sets have in common is strong;
- what contains a strong set is strong;
- of a set and the rest exactly one is strong.

The usual name is an *ultrafilter* without finite sets. [Such rules exist](A:top.compact.ultrafilter), if one accepts the axiom of choice. Nobody can write one down. That is not a lack of skill: there are worlds of sets without that axiom in which there is none.

If $p$ is a voting rule, we say "for $p$-most $n$" when the set of all $n$ for which something is true is strong for $p$. This phrase obeys a wonderful grammar. Each sentence is true for most $n$, or its contrary is. Two things that are true for most $n$ are both true for most $n$.

:::law A value for everybody
Let $p$ be a voting rule. For each bounded sequence $a$ there is exactly one number $L$ such that for each $\varepsilon > 0$, for $p$-most $n$, the distance from $a_n$ to $L$ is less than $\varepsilon$. We write $\operatorname{LIM}_p a = L$. This rule has the properties 1 and 2.
:::

:::try halving
Prove that there is such an $L$, and only one.
+++ A hint
Let all $a_n$ lie between $u$ and $v$. Is $L$ in the left half of this stretch or in the right one? Who could decide that?
+++ Ours
Cut the stretch from $u$ to $v$ into two halves, where the middle belongs to the left one. Each $a_n$ lies in exactly one of them. So for one half the set of the $n$ with $a_n$ in it is strong. Go on with this half, and so on. The halves shrink to a number $L$. For $\varepsilon > 0$ some half is shorter than $\varepsilon$ and lies near $L$. For $p$-most $n$ the number $a_n$ lies in it, so nearer to $L$ than $\varepsilon$.

If $M \ne L$ had the same property, take $\varepsilon = \frac12|L - M|$. For $p$-most $n$ the number $a_n$ would be near to $L$ and near to $M$. But the common part of these two sets of places is empty, and the empty set is not strong.
:::

:::piece vote
:::

*Be the voting rule yourself.* Say for each set whether it is strong. As long as your answers fit together there is a voting rule that gives all of them. Often you have no choice any more.

The proofs for sums and products are those that one knows from limits, with "for $p$-most $n$" in place of "from some place on".

So every question has an answer now. What share of the numbers begins with $1$? Take $\operatorname{LIM}_p$ of the shares $s_n$. It is a number between $\frac19$ and $\frac59$. Which one? It depends on $p$.

:::try price
What is the value of $0, 1, 0, 1, \dots$? And that of $1, 0, 1, 0, \dots$? Show that no rule with the properties 1 and 2 can always give the same value to $a_1, a_2, a_3, \dots$ and to $a_2, a_3, a_4, \dots$
+++ Ours
For a voting rule one of the values is $0$ and the other one $1$, depending on whether the even or the odd places are strong.

Let a rule give $v$ to $a = 0, 1, 0, 1, \dots$ If it gave the same value to $1, 0, 1, 0, \dots$, then $v + v = 1$, since the sum of both is $1, 1, 1, \dots$ So $v = \frac12$. But $a \cdot a = a$ demands $v^2 = v$. Both cannot be true.
:::

So there is a price. *One can have products, or one can have the same value after a shift, but not both.* If one gives up products, the shift can be saved.

:::try mean
Let $\operatorname{M} a$ be the $\operatorname{LIM}_p$ of the averages $\frac1n(a_1 + \dots + a_n)$. Show that M respects sums and does not change if the first term is left out. What does it say about $0, 1, 0, 1, \dots$?
+++ Ours
The averages of a sum of two sequences are the sums of the averages. So M respects sums.

Let $b$ be the sequence without its first term. The $n$-th averages of $a$ and $b$ differ by $\frac1n(a_1 - a_{n+1})$. As $a$ is bounded, this settles at $0$. So the values are the same.

For $0, 1, 0, 1, \dots$ the averages settle at $\frac12$. So the value is $\frac12$, and $\operatorname{M}(a \cdot a) = \frac12$ is not $\operatorname{M} a \cdot \operatorname{M} a = \frac14$.
:::

:::answer 1
Answer again. **What replaces a sequence?** First there were stages, now there is a vote. What does a vote know that the stages do not know?
:::

# Two numbers at random
@ Does it matter which limit comes first?

With the means M one can do something that seemed impossible: draw a whole number at random, all alike. Say that the chance that the number lies in $A$ is the value M of the sequence that is $1$ on $A$ and $0$ elsewhere. So the chance to get an even number is $\frac12$, and each single number has the chance $0$. If $A$ and $B$ have nothing in common, the chances add up.

Ada and Ben each draw a whole number in this way, independently of each other. Whoever has the larger one wins. Nobody has seen anything yet, and the game is fair.

Ada looks at her number. It is large, say $8\,000\,000\,000$. But there are only finitely many numbers below it, and infinitely many above it. The chance that Ben's number is below hers, or equal, is $0$. So the chance that she has not lost is $0$. Meanwhile Ben has looked at his number, and he knows the same about himself.

:::piece draw
:::

*Draw as often as you like.* A computer cannot draw from all numbers. So here they are drawn up to a bound. If first Ada's bound is fixed and Ben's grows, Ben wins nearly always. If it is the other way round, Ada does.

:::try fair
What is wrong? Let $f(m, n)$ be $1$ if $m < n$ and $0$ otherwise. Calculate the limit for $n \to \infty$ first, and then the one for $m \to \infty$. Then the other way round.
+++ Ours
For fixed $m$ we have $f(m, n) = 1$ for all $n > m$. So the limit for $n \to \infty$ is $1$ for each $m$, and the limit of these is $1$.

For fixed $n$ we have $f(m, n) = 0$ for all $m \ge n$. So the limit for $m \to \infty$ is $0$ for each $n$, and the limit of these is $0$.

Ada, who knows $m$, calculates the first. Ben calculates the second. Each of them is right about the question that he or she asks. But there is no single chance for "Ada's number is smaller" that both could mean. That both draw independently does not say in which order the limits are to be taken. For finitely many numbers the order does not matter, and one never had to say it.
:::

So "for most $m$, for most $n$" and "for most $n$, for most $m$" are different sentences. With voting rules this is not a nuisance. It is a tool, if one keeps to the order.

Here is a first use. In a crowd of infinitely many people, numbered $1, 2, 3, \dots$, any two either know each other or do not.

:::try crowd
Show with a voting rule that there are infinitely many people of whom all pairs know each other, or infinitely many of whom no pair does. (Frank Ramsey proved this in 1930, [in another way](A:comb.ramsey.infinite).)
+++ A hint
Each person $m$ can ask: do I know most of the others? Then let the persons vote on their answers.
+++ Ours
Let $p$ be a voting rule. Call $m$ *sociable* if for $p$-most $n$ the persons $m$ and $n$ know each other. Otherwise $m$ does not know $p$-most $n$. For $p$-most $m$ the answer is the same. Say that the set $S$ of all sociable persons is strong. The other case is alike.

Let $S_m$ be the set of all $n$ that $m$ knows. It is strong for each $m$ in $S$. Choose $m_1$ in $S$. Choose $m_2 > m_1$ in the common part of $S$ and $S_{m_1}$, then $m_3 > m_2$ in the common part of $S$, $S_{m_1}$ and $S_{m_2}$, and so on. Each time these are finitely many strong sets, so their common part is strong, and so it is infinite. So there is always somebody left to choose. Any two of the chosen know each other, for the later one was chosen from the acquaintances of the earlier one.
:::

Look at how little one had to think. There is no clever bookkeeping. At each step one only has to know that the next person can be chosen from "most".

# All sums in one colour
@ Can a limit be added to itself?

Now a much harder task. Each whole number $1, 2, 3, \dots$ is red or blue. We look for numbers $x_1 < x_2 < x_3 < \dots$ such that not only they themselves have one colour, but also *all sums* of different ones among them: $x_1 + x_2$, $x_1 + x_3$, $x_1 + x_2 + x_3$, and so on.

:::piece sums
:::

*Try to find four numbers whose fifteen sums have one colour.* For the first three colourings there is a trick. For the last one, which has no plan, one can only search. But is there always something to find?

:::law All sums
However the numbers $1, 2, 3, \dots$ are coloured with finitely many colours, there is an endless sequence $x_1 < x_2 < x_3 < \dots$ such that all sums of finitely many different members of it have the same colour.
:::

Ronald Graham and Bruce Rothschild had guessed it. Neil Hindman proved it in 1974, with a long and complicated proof. Fred Galvin had seen that a single point of a very strange kind would be enough, and Steven Glazer then saw that there is such a point. Their way begins with an absurd question: *can one add two voting rules?*

Let $p$ and $q$ be voting rules. Draw $m$ according to $p$ and then $n$ according to $q$, and add. So say that a set $A$ is strong for $p + q$ if
$$\text{for } p\text{-most } m, \text{ for } q\text{-most } n, \quad m + n \text{ lies in } A .$$
The order of "most" is part of the definition.

:::try plus
Check that $p + q$ is a voting rule again. Then explain why $(p + q) + r = p + (q + r)$.
+++ Ours
*Empty and finite sets.* If $A$ is finite, then for each $m$ only finitely many $n$ have $m + n$ in $A$. So this is true for $q$-most $n$ for no $m$, and $A$ is not strong.

*Common parts.* Let $A$ and $B$ be strong. For $p$-most $m$ we have both: $m + n \in A$ for $q$-most $n$, and $m + n \in B$ for $q$-most $n$. So for $p$-most $m$, for $q$-most $n$, the sum lies in both.

*Larger sets* are clear. *The rest.* If $A$ is not strong, then for $p$-most $m$ it is not true that $m + n$ lies in $A$ for $q$-most $n$. So for $p$-most $m$, for $q$-most $n$, the sum does not lie in $A$. So the rest is strong. Both cannot be strong, as their common part is empty.

*Brackets.* Unfold the left side. The set $A$ is strong for $(p + q) + r$ if for $(p + q)$-most $s$ we have $s + n \in A$ for $r$-most $n$. And "for $(p + q)$-most $s$" means: for $p$-most $k$, for $q$-most $m$, with $s = k + m$. The right side is unfolded in the same way. So on both sides $A$ is strong exactly if for $p$-most $k$, for $q$-most $m$, for $r$-most $n$, the sum $k + m + n$ lies in $A$.
:::

:::try swap
Let $E$ be the set of the numbers $1, 4, 16, 64, \dots$ and $O$ the set of the numbers $2, 8, 32, 128, \dots$ Let $E$ be strong for $p$ and $O$ strong for $q$. Show that $p + q$ and $q + p$ are different.
+++ A hint
Look at the larger one of the two summands.
+++ Ours
Let $A$ be the set of all sums $x + y$ with $x$ in $E$, $y$ in $O$ and $x < y$. For each $x$ in $E$ all but finitely many $y$ in $O$ are greater than $x$. So for $p$-most $m$, for $q$-most $n$, the sum $m + n$ lies in $A$. So $A$ is strong for $p + q$.

For $q + p$ one first draws $y$ from $O$ and then $x$ from $E$, and for $p$-most $x$ we have $x > y$. Each number is in at most one way a sum of two different powers of $2$. So $y + x$ with $x > y$ does not lie in $A$. So $A$ is not strong for $q + p$.
:::

Now suppose for a moment that there is a voting rule with $p + p = p$. Then whatever is true for most numbers is true for most sums of two numbers, taken one after the other. This is all one needs.

:::try build
Let $p + p = p$, and let the numbers be coloured with finitely many colours. Find the sequence $x_1 < x_2 < \dots$
+++ A hint
One colour is strong. Let $A$ be the set of its numbers. What does $p + p = p$ say about $A$?
+++ Another hint
For $p$-most $m$ the set of all $n$ with $m + n$ in $A$ is strong. Choose such an $x_1$ in $A$, and then replace $A$ by a smaller strong set.
+++ Ours
One of the colours is strong: otherwise the rests of all of them would be strong, and their common part is empty. Let $A_0$ be the set of its numbers.

As $A_0$ is strong for $p + p$, for $p$-most $m$ the set of all $n$ with $m + n \in A_0$ is strong. And $p$-most $m$ lie in $A_0$. So we can choose $x_1$ in $A_0$ such that
$$A_1 = \{\, n \text{ in } A_0 : x_1 + n \text{ in } A_0 \,\}$$
is strong. Do the same with $A_1$: choose $x_2 > x_1$ in $A_1$ such that $A_2 = \{n \text{ in } A_1 : x_2 + n \text{ in } A_1\}$ is strong. And so on. There is always a choice, since strong sets are infinite.

*All sums lie in $A_0$.* We show more: a sum of different members of which the first has the number $j$ lies in $A_{j-1}$. For a single $x_j$ this is so by the choice. Otherwise the sum is $x_j + y$, where $y$ is a sum that begins later. By what was shown for shorter sums, $y$ lies in some later $A_i$, so also in $A_j$, for the sets become smaller. And $y$ in $A_j$ means that $x_j + y$ lies in $A_{j-1}$.
:::

So Hindman's theorem is a few lines, *if* there is a voting rule that is its own double. Where does one get it? From a limit, once more. Here the voting rules themselves are the points of a space.

For a set $A$ of numbers let $[A]$ be the set of all voting rules for which $A$ is strong. Call a set of voting rules *closed* if it consists of all $p$ that belong to each of some given sets $[A]$. Two facts make this space good.

- *It is compact.* If closed sets are given and any finitely many of them have a common member, then all of them have one. For then any finitely many of the sets $A$ that describe them have infinitely many numbers in common. This remains so if one adds all sets that leave out only finitely many numbers. So [there is a voting rule](A:top.compact.ultrafilter) for which all of them are strong, and finite sets are not.
- *Adding is continuous on the left.* For fixed $q$ the set of all $p$ with $p + q$ in $[A]$ is of the same kind again. It is $[B]$, where $B$ is the set of all $m$ with $m + n \in A$ for $q$-most $n$.

:::try itself
Show that there is a $p$ with $p + p = p$. This is a lemma of Robert Ellis.
+++ A hint
Consider closed sets $T$ of voting rules, not empty, such that with $p$ and $q$ also $p + q$ lies in $T$. Take a smallest one.
+++ Another hint
For $p$ in $T$ look at the set $T + p$ of all $q + p$ with $q$ in $T$.
+++ Ours
The set of all voting rules is such a $T$. If one goes to smaller and smaller ones, each in the one before, then their common part is again one, and it is not empty, as the space is compact. So by [Zorn's lemma](A:grp.order.zorn) there is a smallest $T$.

Let $p$ be in $T$. The set $T + p$ lies in $T$. It is not empty, and it contains sums of its members, for $(q + p) + (r + p) = (q + p + r) + p$. It is closed, as the image of a closed set in a compact space under a continuous map into a space in which different points can be separated. (If $A$ is strong for $p$ and not for $q$, then $[A]$ and $[\text{rest}]$ separate them.) So $T + p$ is such a set too, and as $T$ is a smallest one, $T + p = T$.

So $p$ itself has the form $q + p$ with $q$ in $T$. Let $Q$ be the set of all $q$ in $T$ with $q + p = p$. It is not empty. It is closed, because adding $p$ is continuous on this side. With $q$ and $r$ it contains $q + r$, for $q + r + p = q + p = p$. So $Q = T$ once more, and $p$ lies in $Q$. That says $p + p = p$.
:::

:::try thousand
Let $p + p = p$, and let $k$ be a whole number, say $1000$. Show that the set of the multiples of $k$ is strong for $p$. What does this say about the sequence in the law on sums?
+++ A hint
Each number leaves one of the remainders $0, 1, \dots, k - 1$ when it is divided by $k$. Let the places vote on the remainder.
+++ Ours
For exactly one remainder $r$ the set of all numbers with this remainder is strong for $p$. So for $p$-most $m$, for $p$-most $n$, the sum $m + n$ leaves the same remainder as $2r$. So the set of the numbers with the remainder of $2r$ is strong for $p + p$, which is $p$. So $2r$ and $r$ leave the same remainder. So $r$ is divisible by $k$, and $r = 0$.

So in the proof one can begin with the multiples of $1000$ in the strong colour. The sequence can be chosen such that, besides, all its members are divisible by $1000$.
:::

Consider what has happened. The theorem speaks of numbers and colours. The proof speaks of a point that nobody can name, in a space that nobody can list, found with the axiom of choice. And then it gives back a sequence of plain numbers. James Baumgartner found a short proof without voting rules in the same year. There one has to keep account of much that is hidden here in the word "most". *A limit can be a way to be spared the bookkeeping.*

:::answer 2
Answer a third time. **What replaces a sequence?** What can one do with a voting rule that one cannot do with a sequence?
:::

# A light that no walker reaches
@ Can one come as near as one likes and still not arrive?

An endless field has columns $1, 2, 3, \dots$ and in each column endlessly many posts, one above the other. Far away there is a light. The posts and the light are the points of a space. We have to say what is near the light.

*A region is near the light if, from some column on, it contains all posts of each column except for finitely many.* In some first columns it may contain none. In the other columns it has to contain all posts above some height. This height may be different for each column, and the heights may grow as fast as they like.

:::piece field
:::

*Choose a walker.* One climbs up in a single column. One goes along the lowest posts, one along the diagonal, one visits every post there is. Each time one can take posts away in such a way that what remains is still a region near the light, and the walker is outside it again and again.

:::try touch
Show that each region near the light contains posts. So the light *touches* the field.
+++ Ours
From some column on the region contains all but finitely many posts of each column. There are endlessly many posts in a column. So it contains some, even endlessly many in endlessly many columns.
:::

:::try walker
Show that no walker arrives: for each sequence of posts there is a region near the light such that infinitely many members of the sequence lie outside.
+++ A hint
Either the walker is in some column infinitely often, or the walker is in each column only finitely often.
+++ Ours
In the first case leave out this whole column, and keep everything else. From the next column on all posts are there, so this is a region near the light. Infinitely often the walker is outside.

In the second case leave out all posts that the walker ever visits. In each column these are finitely many. So the rest is a region near the light, and the walker is never in it.
:::

With finitely many walkers it is no better. And yet the light is near. There are only countably many posts, all can be put on one list. So it is not the number of points that makes the trouble.

:::read R:dev.top.filters.first-countable.a-lamp-for-every-number | A case where there are too many points for a list
:::

What is there too much of?

:::try grow
Let $f_1, f_2, f_3, \dots$ be functions that give a height to each column. Find a function $g$ that is greater than each of them from some column on. What does this say about lists of regions near the light?
+++ A hint
In the column $i$ you have to care only about the first $i$ functions.
+++ Ours
Let $g(i)$ be greater than $f_1(i), \dots, f_i(i)$. Then $g(i) > f_k(i)$ for all $i \ge k$.

Let $R_1, R_2, \dots$ be regions near the light. Let $f_k(i)$ be a height above which $R_k$ contains all posts of the column $i$, if there is one, and $0$ otherwise. Take away in each column all posts up to the height $g(i) + 1$. What is left is a region near the light. It contains none of the $R_k$, since in the column $i$, for large $i$, the post at the height $g(i) + 1$ lies in $R_k$ and not in it.

So no list of regions near the light is enough, such that each region contains one of the list. *There are too many ways to come near.* If a list were enough, a walker could meet one demand after the other, and would arrive. So where no walker arrives, no list is enough. (The converse is false. If a region had to contain nearly all posts of *every* column, no list would be enough either, but one could climb up a single column.)
:::

How many demands does one need, then? As many as functions are needed so that each function is exceeded by one of them from some column on. More than a list, by what was just shown. Whether one needs as many as there are functions at all, the usual axioms of set theory do not decide. This was found with the method that Paul Cohen invented in 1963.

But one can go to the light all the same, if one may take two limits, one after the other. Go up in the column $i$ and see what happens; then let $i$ grow.

:::try two
Let $p$ be a voting rule on $1, 2, 3, \dots$ Say that a set of posts is strong if for $p$-most $i$, for $p$-most $j$, the post at the height $j$ in the column $i$ belongs to it. Show that every region near the light is strong. What does this say about a function $f$ on the field that is continuous at the light and bounded on the posts?
+++ Ours
Let $R$ be a region near the light. For all columns $i$ from some column on, so for $p$-most $i$, it contains the posts at all heights $j$ but finitely many, so for $p$-most $j$. So $R$ is strong.

Let $f$ be continuous at the light, where it has the value $c$. For $\varepsilon > 0$ the posts at which $f$ differs from $c$ by less than $\varepsilon$ contain a region near the light. So they are strong. That means: for $p$-most columns, $f$ differs from $c$ by less than $\varepsilon$ at $p$-most heights, and so the limit over the heights differs from $c$ by at most $\varepsilon$. This is so for each $\varepsilon$. So $c$ is the double limit: first $\operatorname{LIM}_p$ over the heights, then $\operatorname{LIM}_p$ over the columns. No single sequence of posts gives this for all $f$. The two limits in the right order do.
:::

If one exchanges the order, first the columns and then the heights, one arrives somewhere else: the set of all posts below the diagonal would be strong, and its rest is a region near the light. Here the order of "most" has become a place.

# Your turn
@ Can you get to the end without a clock?

Four problems, about phones, votes and sums.

:::try order
**Joining makes an order.** Let a way of joining have the three properties from the beginning, $a \vee b = b \vee a$, $(a \vee b) \vee c = a \vee (b \vee c)$ and $a \vee a = a$. Say that $b$ *knows* $a$ if $a \vee b = b$. Show that this is an order: each knows itself; if $b$ knows $a$ and $c$ knows $b$, then $c$ knows $a$; and if two know each other, they are equal. Then show that $a \vee b$ is the least that knows both $a$ and $b$.
+++ Ours
$a \vee a = a$ says that each knows itself. Let $a \vee b = b$ and $b \vee c = c$. Then $a \vee c = a \vee (b \vee c) = (a \vee b) \vee c = b \vee c = c$. If $a \vee b = b$ and $b \vee a = a$, then $a = b$ by the first rule.

$a \vee (a \vee b) = (a \vee a) \vee b = a \vee b$, so $a \vee b$ knows $a$, and in the same way it knows $b$. Let $c$ know both. Then $(a \vee b) \vee c = a \vee (b \vee c) = a \vee c = c$. So $c$ knows $a \vee b$.

So the states of the phones are stages, and any two have a common later one, even a first one among these. Whoever invents a rule for joining has invented an order, and conversely: an order in which any two have a least common later one gives a rule for joining.
:::

:::try cluster
**Which values can a vote give?** Let $a$ be a bounded sequence. Show: for each voting rule $p$ the number $\operatorname{LIM}_p a$ is the limit of a part of the sequence, $a_{n_1}, a_{n_2}, \dots$ with $n_1 < n_2 < \dots$ And each limit of such a part is the value for some voting rule.
+++ Ours
Let $L = \operatorname{LIM}_p a$. For each $k$ the set of all $n$ with $|a_n - L| < \frac1k$ is strong, so it is infinite. So we can choose $n_1 < n_2 < \dots$ with $|a_{n_k} - L| < \frac1k$.

Conversely, let $a_{n_1}, a_{n_2}, \dots$ tend to $L$. Consider the set $N$ of all $n_k$ and all sets of places that leave out only finitely many. Any finitely many of them have a common member. So [there is a voting rule](A:top.compact.ultrafilter) for which all are strong. (No finite set is strong for it, as its rest is.) For $\varepsilon > 0$ all but finitely many members $n$ of $N$ satisfy $|a_n - L| < \varepsilon$. So these $n$ contain the common part of two strong sets. So $\operatorname{LIM}_p a = L$.

For the shares of the numbers that begin with $1$ every number from $\frac19$ to $\frac59$ occurs. For the share changes in small steps and goes up and down between the two, again and again.
:::

:::try times
**Products.** Each of the numbers $2, 3, 4, \dots$ has one of finitely many colours. Show that there is an endless sequence of numbers such that all products of finitely many different members have the same colour.
+++ A hint
Among the powers of $2$ products are sums.
+++ Ours
Give the number $n$ the colour of $2^n$, for $n = 1, 2, 3, \dots$ By the law on sums there are $x_1 < x_2 < \dots$ such that all sums have one colour. So all products of different ones of the numbers $2^{x_1}, 2^{x_2}, \dots$ have one colour, for $2^{x} \cdot 2^{y} = 2^{x + y}$.

That one sequence has all its sums and all its products in the same colour cannot be promised. Hindman [found a colouring](https://doi.org/10.1090/S0002-9947-1979-0517693-4) that prevents it.
:::

:::try repeat
**With repetition.** In the law on sums each member occurs at most once in a sum. Why? Colour the numbers $1, 2, 3, \dots$ with two colours such that for no number $x$ the numbers $x$ and $x + x$ have the same colour. Then show that with two colours, for each colouring, there is an endless sequence with $x_i + x_j$ in one colour for all $i < j$. What remains to be asked?
+++ A hint
How many digits has $2x$ in base two, compared with $x$?
+++ Ours
Let $x$ be red if it has an odd number of digits in base two, and blue otherwise. As $2x$ has one digit more, the colours are different. So one cannot allow $x + x$ together with $x$ itself.

The second statement is a part of the law on sums. (It is also easier: take a voting rule and the sums as colours of pairs, as with the crowd.)

What remains is the case between the two: the sums $x_i + x_j$ with $i = j$ allowed, but not the $x_i$ themselves. Then $2x_i$ and $x_i + x_j$ are to have one colour. James Owings asked this for two colours. In July 2026 six mathematicians [announced a proof](https://arxiv.org/abs/2607.17333) that the answer is yes. For three colours Hindman had found long before that it can fail.
:::

## Still open

We used the axiom of choice to find a voting rule with $p + p = p$. For Hindman's theorem itself one can do without it. But how hard is it to *find* the sequence? One can ask this exactly: if a computer can calculate the colours, how much must one know beyond that in order to name such a sequence?

In 1987 Andreas Blass, Jeffry Hirst and Stephen Simpson found two bounds. From below: for some of these colourings every sequence as in the theorem contains so much information that one can find out from it which programs stop. From above: it is enough if one can have such questions answered, then the same kind of questions about the answers, and so on, endlessly often. The truth lies between "once" and "endlessly often". In July 2026 Lu Liu and Ludovic Patey [showed](https://arxiv.org/abs/2607.17666) that the upper bound is not the best possible. Whether some fixed number of rounds is enough for all such colourings is not known, as far as we could find in January 2027.

:::answer 3
**What replaces a sequence?** Answer for the last time. When is a sequence enough, when does one need stages, and when a vote?
:::

:::ours
**Our answer.** A sequence does two things at once. It says what comes later, and it lines everything up. Only the first is needed in order to settle down. Three phones without a common clock can agree, because any two states have a common later one. So stages replace the places $1, 2, 3, \dots$

Stages can leave a question open. The share of the numbers that begin with $1$ swings for ever, and each way of averaging that we tried leaves some other question open. A voting rule leaves none open. It costs a good deal: nobody can write one down, and it does not treat all places alike. But in return each statement or its contrary holds for most, and two that hold for most hold together. And one can add votes, because one may say what comes first and what comes second. So a hard theorem on sums gets a short proof.

And sometimes a sequence cannot do it even though there are only countably many points. The light in the field is touched by all the posts together, but for every walker there is a region around it that he or she is outside of again and again. Two limits in the right order arrive there.

So what replaces a sequence is an answer to the question what "from now on" means. A place in a line, a stage, a strong set. The sequence is the case in which the demands themselves can be lined up.
:::

:::found
- A rule for joining with which messages may arrive late, twice and in any order
- Why no share of the numbers begins with $1$, and why $\log_{10} 2$ is a good answer all the same
- A value for each bounded sequence, and what it costs
- Why Ada and Ben, each with a look at their own number, both give themselves the chance $0$ to win
- A limit that is its own double, and from it all sums in one colour
- A field with countably many posts and a light that no walker reaches
:::
