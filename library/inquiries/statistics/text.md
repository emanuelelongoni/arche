title: Four tickets
question: What does a sample say about where it came from?
design: statistics
needs: counting subsets, chances of independent events are multiplied, the mean of a random number and that means add, logarithms, the sum of a geometric series
colour: #0a5c52
form: chapters

# A box of tickets
@ How many were in it?

A box contains tickets with the numbers $1, 2, 3, \dots$ up to a last one, $N$, one of each. Nobody tells you $N$. You reach in without looking, take four tickets, and lay them on the table:
$$3 \qquad 30 \qquad 1 \qquad 2$$
How many tickets were in the box?

There is a sensible way to answer. All numbers in the box together have the average $\frac{N+1}2$. Your four have the average $9$. So $\frac{N+1}2$ is about $9$, and $N$ is about $17$.

It is a fine argument, and you hold the ticket with the number $30$ in your hand.

:::piece box
:::

*Look at the four tickets, guess, and open the box.* After a few boxes compare yourself with the two rules, and then let the rules play a thousand boxes without you.

:::answer 0
A first answer, however rough. **What does a sample say about where it came from?** Four numbers are on the table, and the box is closed. What do they say about the box, and what do they not say?
:::

## Four gaps and a last one

Nobody can work out $N$ from four tickets. There were many boxes from which they could have come. So we shall not ask whether an answer is right. We ask how a *rule* for answering would do, over and over again, whatever the box is.

:::try gaps
Draw $k$ tickets from a box with $N$ of them. Show that the largest one, $M$, is on average
$$\frac{k}{k+1}\,(N + 1) .$$
+++ A hint
Lay the numbers $0, 1, 2, \dots, N+1$ in a row and mark $0$, your tickets, and $N + 1$. How many gaps are there between neighbouring marks, and what do they add up to?
+++ Another hint
Is there any reason why the first gap should tend to be longer than the third?
+++ Ours
The marks $0$ and $N + 1$ and the $k$ tickets between them leave $k + 1$ gaps. Each gap is a whole number, at least $1$, and together they are $N + 1$. Conversely each list of $k+1$ such numbers with this sum belongs to exactly one draw. All draws have the same chance, so all lists have the same chance.

If one exchanges two numbers in a list, it is again such a list. So no gap is preferred, and all have the same mean. As they add up to $N + 1$, the mean of each is $\frac{N+1}{k+1}$. The largest ticket is $N + 1$ minus the last gap, so its mean is $(N + 1) - \frac{N+1}{k+1}$.
:::

So the largest ticket is too small, and we know by how much it is on average. With four tickets $M$ has the mean $\frac45(N+1)$. Turn this round:
$$G = \tfrac54 M - 1$$
has the mean $N$. For the four on the table it says $36.5$. One can also see it without a formula. Behind the largest ticket there is one more gap that you cannot see. You know the others, and this one is on average as long as they are.

Twice the average minus $1$ has the mean $N$ too, since a single ticket has the mean $\frac{N+1}2$. Both rules are *right on average*, whatever the box is. But for a box with $40$ tickets the first is typically off by $7.8$, and the second by $11.1$. (Take the square of the error, its mean, and the root.) And in more than one draw out of six the second rule names a number that is smaller than a ticket on the table.

This was once more than a game. In the Second World War the Allies wrote down the numbers on parts of captured German tanks. For June 1941 the statisticians said that $244$ tanks had been made in that month, and the secret services said $1550$. After the war the German books were opened. It was $271$.

# What the rest is good for
@ Which part of a sample may one throw away?

The better rule uses only one of the four tickets. It throws three away. Is this not careless? Something about the box must be in them.

:::try rest
Somebody tells you only the largest ticket, $M = 30$. What can you say about the other three? How much does it depend on $N$?
+++ A hint
List the sets of four tickets whose largest is $30$. Which chances do they have if $N = 30$, and which if $N = 1000$?
+++ Ours
The other three are any three of the numbers from $1$ to $29$. There are $\binom{29}3 = 3654$ possibilities. In a box with $N$ tickets each set of four has the chance $1/\binom N4$, so all these $3654$ possibilities have the *same* chance, whatever $N$ is.

So once $30$ is known, the other three are a random choice from $1, \dots, 29$. This holds in every box. They say nothing about $N$.
:::

One can put it more drastically. You see all four tickets, and I am told only the largest. I take a box of my own with the numbers from $1$ to $29$, draw three of them, and lay them beside the $30$. Now I have four tickets as well, and *nobody who knows the true box could tell from the chances which of us has the real ones*. Whatever you can do with your sample, I can do as well with mine.

A part of the sample, or a number made from it, is called *sufficient* if the chances of the samples that belong to it, once it is known, no longer depend on what is unknown. For the box it is the largest ticket. For a coin that is tossed ten times it is the number of heads, for all rows with seven heads have the same chance, however bent the coin is. The order may be thrown away.

And now something remarkable. What may be thrown away can still be of use, as a *means to improve a bad rule*.

:::law Average over what does not matter
Let $s$ be sufficient, and let $g$ be a rule that turns a sample into a number. Replace $g$ by the rule $h$ that gives the mean of $g$ over all samples with the same $s$, with the chances that they have when $s$ is known. Then for every possible source $h$ has the same mean as $g$, and the mean square of its error is not larger. (Here $g$ takes finitely many values.)
:::

:::try blackwell
Prove it. Why is $h$ a rule at all, that is, why can one compute it without knowing the source?
+++ A hint
Look at all samples with one fixed $s$. There $h$ is a constant, the mean of $g$. Compare the mean of $(g - \theta)^2$ with $(h - \theta)^2$, where $\theta$ is the true value.
+++ Ours
The chances of the samples once $s$ is known do not depend on the source. So $h$ can be computed by somebody who does not know the source.

Among the samples with a fixed $s$ write $g - \theta = (g - h) + (h - \theta)$. Here $h - \theta$ is a constant and $g - h$ has the mean $0$. So if one squares, the mixed part has the mean $0$, and
$$\text{mean of } (g-\theta)^2 = \text{mean of } (g-h)^2 + (h - \theta)^2 .$$
The left side is at least $(h - \theta)^2$. This holds for each $s$, so also on average over all $s$. The same splitting shows that the means of $g$ and $h$ agree.
:::

This is the theorem of Rao and Blackwell. The unimportant part of the sample makes a rule tremble, and if one averages over it, the trembling stops.

:::try improve
Improve "twice the average minus $1$" in this way. What comes out?
+++ A hint
If $M$ is known, the other three are spread over $1, \dots, M-1$. What is their mean?
+++ Ours
Each of the three has the mean $\frac M2$. So the average of all four has the mean $\frac14\left(M + \frac{3M}2\right) = \frac{5M}8$, and twice this minus $1$ is
$$\tfrac54 M - 1 .$$
It is the better rule. We did not have to find it. It was inside the bad one.
:::

And it goes on: *every* rule that is right on average leads to the same place.

:::try unique
Let $h(M)$ be a rule that sees only the largest of four tickets, and suppose that its mean is $N$ in every box with $N \ge 4$ tickets. Show that $h(M) = \frac54M - 1$.
+++ A hint
Let $d(M)$ be the difference of two such rules. Its mean is $0$ in every box. Begin with the smallest box.
+++ Ours
In the box with $4$ tickets the largest is surely $4$. So $d(4) = 0$. In the box with $5$ tickets it is $4$ or $5$, so the mean of $d$ is a positive chance times $d(5)$, and $d(5) = 0$. In this way one goes on. If $d$ is $0$ up to $N - 1$, then in the box with $N$ tickets the mean of $d$ is the chance of $M = N$ times $d(N)$, and that gives $d(N) = 0$.
:::

So take any rule that is right on average for every box. Average it over what does not matter, and it becomes $\frac54M - 1$ and not worse. *Among all rules that are right on average, this one has the smallest mean square error, in every box at once.*

## Must one be right on average?

It sounds like the least that one can ask. Look closer.

:::try shrink
Compare $G = \frac54M - 1$ with the rule $\frac65M - 1$, which is always a little smaller. The mean square error of $G$ is $\frac{(N-4)(N+1)}{24}$. In which boxes is the smaller rule the better one?
+++ A hint
$\frac65 M - 1 = \lambda(G + 1) - 1$ with $\lambda = \frac{24}{25}$. The mean square error of a rule is the square of the error of its mean plus the mean square of its trembling round this mean.
+++ Ours
The mean of $\frac65M - 1$ is $\lambda(N+1) - 1$, too small by $\frac{N+1}{25}$. Its trembling is $\lambda$ times that of $G$. So its mean square error is
$$\frac{(N+1)^2}{625} + \frac{576}{625}\cdot\frac{(N-4)(N+1)}{24} .$$
This is less than $\frac{(N-4)(N+1)}{24}$ exactly if $(N + 1) < \frac{49}{24}(N - 4)$. That is $25N > 220$, so $N \ge 9$.

In every box with nine tickets or more, the rule that is wrong on average is closer to the truth. For $N = 40$ it is $59.4$ against $61.5$. The gain is small, but it is there.
:::

Sometimes the demand is not only too strict but absurd. A telephone rings at random. In an hour it rings $k$ times with the chance $e^{-a}\frac{a^k}{k!}$, where $a$ is the unknown mean number of calls. You have listened for one hour. How likely is it that the next *two* hours will be silent? The true chance is $e^{-2a}$.

:::try absurd
Find the only rule $g(k)$ that is right on average for all $a > 0$.
+++ A hint
Write down the mean of $g(k)$, set it equal to $e^{-2a}$, and multiply by $e^a$. Compare two power series.
+++ Ours
$\sum_k g(k)\,e^{-a}\frac{a^k}{k!} = e^{-2a}$ means $\sum_k g(k)\frac{a^k}{k!} = e^{-a} = \sum_k (-1)^k\frac{a^k}{k!}$. Two power series that agree for all $a > 0$ have the same coefficients. So $g(k) = (-1)^k$.

After an hour with $6$ calls the rule says that the next two hours are surely silent. After an hour with $7$ calls it says that the chance of silence is $-1$. It is perfectly right on average, and nobody would ever use it.
:::

So "right on average" is a promise about the errors, that they cancel. It does not say that a single answer is sensible. We shall meet this again: *a promise about a method, and somebody who takes it for a statement about the case on the table.*

# Shopping with suspicion
@ When does a sample speak against a source?

Somebody claims that the box holds $100$ tickets. You have $1, 2, 3, 30$. If the claim is true, then a largest ticket of $30$ or less comes up with the chance
$$\frac{\binom{30}4}{\binom{100}4} = 0.0069\dots$$
Seven times in a thousand. So the claim is probably false?

:::try rare
Suppose you had drawn $17, 58, 71, 94$ instead. How likely are just these four in a box with $100$ tickets? What does the answer teach about the word "rare"?
+++ Ours
Their chance is $1/\binom{100}4$, less than one in $3.9$ million. That is far rarer than seven in a thousand. And nobody would doubt the claim because of them.

Each single sample is rare. If rare things counted against a claim, each sample would refute each claim. Something else must be meant.
:::

What is suspicious about a largest ticket of $30$ is not that it is rare with $100$ tickets. It is that it would be *less* rare with fewer. The sample does not speak against a source. It speaks for one source and against another.

## The best use of a small budget

Let us make this exact with two sources. A friend throws two dice behind a screen and calls out only the total. The dice are fair, or they are loaded, so that each shows a six with the chance $\frac12$ and every other number with the chance $\frac1{10}$. You may choose in advance for which totals you will cry "loaded!". But you want to accuse an honest friend wrongly with a chance of at most $\frac6{36}$.

So each total has a *price*, its chance with fair dice, and a *worth*, its chance with loaded ones. You have $\frac6{36}$ to spend.

:::piece shop
:::

*Press the totals that you want to buy.* Try to get as much worth as possible.

:::try shopping
What would a thrifty person buy first? Find the best choice, and explain why no other one can be better.
+++ A hint
What does each total give for its price?
+++ Ours
One buys what gives most for its price. The total $12$ costs $\frac1{36}$ and is worth $\frac14$, nine times its price. Then come $11$ with $1.8$ times and $10$ with $1.32$ times the price. Together they cost exactly $\frac{1 + 2 + 3}{36}$ and are worth $0.25 + 0.10 + 0.11 = 0.46$.

Look at the total $2$. It is as rare as $12$ with fair dice. But with loaded ones it is still rarer, only $0.01$. *A rare result is evidence only if something else makes it less rare.*
:::

:::law The best test
Let there be two possible sources, and finitely many possible results, each with a price, its chance under the first source, and a worth, its chance under the second. Let $c \ge 0$. Let $A$ contain all results whose worth is more than $c$ times the price, and none whose worth is less. Then no set of results that costs at most as much as $A$ is worth more than $A$.
:::

:::try lemma
Prove it. Let $B$ be another set, with a price of at most the price of $A$. Give each result the profit "worth minus $c$ times price".
+++ A hint
Which of the two sets has the larger total profit?
+++ Ours
$A$ contains every result with a positive profit and none with a negative one. So no set has a larger total profit than $A$. With $w$ for the worth and $p$ for the price of a set,
$$w(A) - c\,p(A) \ \ge\ w(B) - c\,p(B) ,$$
so $w(A) - w(B) \ge c\,\bigl(p(A) - p(B)\bigr) \ge 0$.
:::

This is the lemma of Neyman and Pearson, and it says what the voice of a sample is, if there are two sources: *the quotient of the two chances*, and nothing else. For the four tickets compare $N = 40$ with $N = 100$. As long as the largest is at most $40$, the quotient is $\binom{100}4/\binom{40}4$, about $43$, and otherwise it is $0$. So $30$ speaks for $40$ against $100$ exactly as loudly as $39$ does.

## A thousand ideas

The usual way looks at one source only. One computes how likely a result at least as extreme would be, if the claim were true. This number is called the *p-value*, and if it is at most $0.05$ one rejects the claim. Whoever does so rejects a true claim with a chance of at most $5\%$. For the claim of $100$ tickets the p-value is $0.007$. Is the claim then false with a chance of $99.3\%$?

:::try thousand
A laboratory tests a thousand ideas. In $900$ of them there is nothing. In $100$ there is something. If there is nothing, the test reports something in $5\%$ of the cases. If there is something, it notices it in $80\%$. How many of the reported discoveries are none?
+++ A hint
Fill in a table with two rows and two columns. How many reports come from each row?
+++ Ours
From the $900$ come $45$ false reports, and from the $100$ come $80$ true ones. So of $125$ reports $45$ are false, that is $36\%$, and not $5\%$.

The $5\%$ are a share of the $900$, and the $36\%$ are a share of the $125$. One cannot get the second from the first without knowing how many ideas were good from the beginning.
:::

# Watching
@ May one look until one is content?

A friend tosses a coin and wants to know whether it is fair. He knows the usual bar: after $n$ tosses let $S$ be heads minus tails. If the coin is fair, then $S$ exceeds $1.96\sqrt n$ in size with a chance of about $5\%$, for each large $n$. So he will say "bent!" when it does. But how many tosses should he make? He does not decide. He begins to look after $20$ tosses, and then after each further one, and stops when he is over the bar.

:::piece watch
:::

*Let one person toss, and then forty.* All the coins are fair. The lower dashed line is the usual bar.

:::try foregone
How many of them are over the bar after $20$ tosses, and how many have been over it at some time by the end? What would happen if they never stopped?
+++ Ours
At any one moment about one person in twenty is over the bar. But it is not always the same one. After $1000$ tosses about four in ten have been over it at some time, and after $100\,000$ tosses about seven in ten. It looks as if in the end everybody would get there.
:::

They all do. The proof needs only squares and fourth powers.

:::try quarter
Let $S$ be heads minus tails after $m$ tosses of a fair coin. The mean of $S^2$ is $m$, and the mean of $S^4$ is $3m^2 - 2m$. Show that $S \ge \frac12\sqrt m$ with a chance of at least $\frac3{32}$.
+++ A hint
Let $A$ be the event $S^2 \ge \frac m4$, with the chance $a$. How much do the cases outside $A$ contribute to the mean of $S^2$?
+++ Another hint
For the cases in $A$ use the inequality of Cauchy: the square of the mean of $S^2$, taken only over the cases in $A$, is at most $a$ times the mean of $S^4$.
+++ Ours
Outside $A$ we have $S^2 < \frac m4$. So these cases contribute at most $\frac m4$ to the mean $m$, and those in $A$ contribute at least $\frac34m$. By Cauchy's inequality
$$\left(\tfrac34 m\right)^2 \le a \cdot 3m^2 ,$$
so $a \ge \frac9{16}\cdot\frac13 = \frac3{16}$. Heads and tails can be exchanged, so $S \ge \frac12\sqrt m$ and $S \le -\frac12\sqrt m$ have the same chance, each at least $\frac3{32}$.
:::

:::try sure
Now show that a fair coin surely passes $S \ge 2\sqrt n$ at some time, wherever it stands now. *Surely* means with the chance $1$.
+++ A hint
Make $25$ equal stretches of $m$ tosses each. What happens if in each of them $S$ gains at least $\frac12\sqrt m$? How likely is it at least?
+++ Another hint
The chance is tiny. But it is always the same, and one may try again and again.
+++ Ours
Let $n_0$ tosses be done. Then $S \ge -n_0$. Make $25$ stretches of $m$ tosses. With a chance of at least $\left(\frac3{32}\right)^{25}$ each of them brings at least $\frac12\sqrt m$, and then
$$S \ \ge\ -n_0 + \tfrac{25}2\sqrt m .$$
The number of tosses is now $n = n_0 + 25m$, and $2\sqrt n$ is close to $10\sqrt m$ if $m$ is large. So for a large $m$ we are over the bar.

If it fails, begin again with the new, larger $n_0$ and choose a new $m$. Each attempt succeeds with a chance of at least $\left(\frac3{32}\right)^{25}$, whatever came before. This is a very small number, but it is the same number each time. So surely one attempt succeeds.
:::

So the friend will prove of every fair coin that it is bent. He needs only patience. His $5\%$ were a promise about one look, at a moment fixed in advance.

It is not even clear what his result says when he stops. Here is a row of twelve tosses with nine heads and three tails, and the last toss is tails.

:::try plans
Is the coin bent towards heads? One person had planned to toss twelve times. Another had planned to toss until the third tail. Both saw the same row. Compute both p-values.
+++ A hint
"At least as extreme" means for the first person: at most three tails in twelve tosses. For the second it means: it took twelve tosses or more. What must then hold for the first eleven?
+++ Ours
First person: $\frac{1 + 12 + 66 + 220}{4096} = 0.073$. Second person: at most two tails in the first eleven tosses, and this has the chance $\frac{1 + 11 + 55}{2048} = 0.033$.

The coin has done the same in both cases. One of them may publish and the other may not. The p-value depends on what they would have done if the coin had shown something else.
:::

## Bet against it

Is there evidence that one may watch as long as one likes? If you do not believe that a coin is fair, *then bet against it*. Begin with one euro. Before each toss divide all your money between heads and tails. The winning side is paid double, and the other is lost. If the coin is fair, this game is fair, however cleverly you divide. If you become rich all the same, then something is wrong with the coin.

:::law The fortune in a fair game
Begin with the fortune $1$, and let every bet be fair, so that the mean of the fortune after it is the fortune before it. One can never owe anything. Then the chance that the fortune *ever* reaches the number $a \ge 1$ is at most $\frac1a$.
:::

:::try ville
Prove it.
+++ A hint
Change the plan. As soon as the fortune is $a$ or more, stop playing and keep the money. What is the mean fortune after $n$ rounds?
+++ Ours
To stop playing is also fair. So with the new plan the mean fortune after $n$ rounds is still $1$. If the old fortune reached $a$ in the first $n$ rounds, then the new one is at least $a$ at the end, and otherwise it is at least $0$. So $1 \ge a$ times the chance that it was reached in the first $n$ rounds. This chance is at most $\frac1a$ for every $n$, and so the chance that it is ever reached is at most $\frac1a$ as well.
:::

Jean Ville proved this in 1939. So one may cry "bent!" as soon as the fortune is $20$, at any time, after any number of looks. An honest coin will be accused with a chance of at most $5\%$ in all eternity.

How should one divide the money? If you think that heads come with the chance $q$, put the share $q$ on heads. Then your fortune after $n$ tosses is the chance of the row under your belief, divided by its chance $2^{-n}$ with a fair coin. *It is the quotient of the two chances again*, the voice of the sample. If you have no belief, learn while you play: after $m$ tosses with $k$ heads put the share $\frac{k+1}{m+2}$ on heads.

:::try learner
Show that the learner's fortune after $n$ tosses with $k$ heads is $\dfrac{2^n}{(n+1)\binom nk}$, whatever the order. What is it for nine heads and three tails? What becomes of it in the long run, with the chance $1$, if the coin is bent?
+++ A hint
Multiply the shares that were put on the winning sides. Which numbers stand in the numerators, and which in the denominators?
+++ Another hint
For the long run: let $s = \frac kn$. Then $\binom nk s^k(1-s)^{n-k} \le 1$, since it is a chance.
+++ Ours
The denominators are $2, 3, \dots, n+1$. The numerators of the heads are $1, 2, \dots, k$, and of the tails $1, 2, \dots, n-k$. So the shares have the product $\frac{k!\,(n-k)!}{(n+1)!}$, and each round doubles what was put on the winner. This gives the formula.

For nine heads and three tails it is $\frac{4096}{13 \cdot 220} \approx 1.43$, for both persons with their two plans. That is nearly nothing.

By the second hint the fortune is at least $\frac{\left(2\,s^s(1-s)^{1-s}\right)^n}{n+1}$. The number $2\,s^s(1-s)^{1-s}$ is more than $1$ unless $s = \frac12$. If the coin is bent, the share $s$ of heads settles, with the chance $1$, at a number other than $\frac12$. So the fortune grows beyond every bound, like a power.
:::

Go back to the watchers. The upper dashed line is the place at which the learner has $20$ euros. Compared with $\sqrt n$ it rises, very slowly, and this little is enough.

:::answer 1
**What does a sample say about where it came from?** You have rules that are judged by what they would do, and two sources that are compared. What would you now say about the four tickets and the claim of $100$?
:::

# Behind the curtain
@ What does ninety-five per cent refer to?

A number is hidden behind a curtain. Two fair coins are tossed there. To the number the first coin adds $1$ for heads and takes away $1$ for tails, and so does the second. You hear the two results.

If they are $7$ and $9$, the number is $8$. If they are $9$ and $9$, it is $8$ or $10$. In such a case you always say one less than what you heard, here $8$.

:::try curtain
How often is this rule right? You have just heard $7$ and $9$. How sure are you? And after $9$ and $9$?
+++ Ours
The two results differ in half of the cases, and then the rule is surely right. In the other half both coins showed the same, and the rule is right if both were heads, so half of the time. Together it is right in $\frac34$ of the cases, whatever the hidden number is.

After $7$ and $9$ you are certain. After $9$ and $9$ you know nothing better than one half, if nothing else speaks for $8$ or for $10$. *In neither case are you sure to three quarters.*
:::

The rule keeps its promise. The promise belongs to the rule, and it was made before the coins fell. Now that you have heard the results, you know more about your own case than the promise says.

## Rows and columns

Back to the box. We want a list of all $N$ that the four tickets leave possible. For each $N$ take a test that rejects this $N$ wrongly with a chance of at most $5\%$. Here it is enough to look at the largest ticket: reject $N$ if a largest ticket as small as yours, or smaller, has a chance of at most $5\%$ in the box with $N$ tickets. And reject $N$, of course, if your largest ticket is not in the box at all.

:::piece column
:::

*Each row is a box, and its dark part shows the largest tickets that do not count against it.* The tests are made row by row. You have one result. *Pull the line to it, and read the column.*

:::try column
Which $N$ remain for $M = 30$ at the level of $95\%$? Let the true box have $80$ tickets. With which chance does the list contain $80$?
+++ A hint
For the first question: $\binom{30}4/\binom N4 > 0.05$. For the second look at the row $80$, not at the column.
+++ Ours
$\binom{30}4/\binom{61}4 = 0.0525$ and $\binom{30}4/\binom{62}4 = 0.0491$. So the list is $30, 31, \dots, 61$.

The list contains $80$ exactly if the result lies in the dark part of the row $80$. By the choice of the test this has a chance of at least $95\%$.
:::

:::law Tests make a list
For each possible value $\theta$ of the unknown let there be a test that rejects $\theta$ with a chance of at most $\alpha$ if $\theta$ is the truth. Then the list of all values that are not rejected contains the truth with a chance of at least $1 - \alpha$, whatever the truth is.
:::

The proof is one sentence: the truth is missing from the list exactly if its own test rejects it. Such a list is called a *confidence set*.

:::try sentences
The list is $30, \dots, 61$. Which of these sentences follow?
1. The number of tickets lies between $30$ and $61$ with a chance of $95\%$.
2. If the true $N$ is $80$, then we have been unlucky, in a way that happens at most once in twenty times.
3. Among a thousand people who use this method, each with a box of their own, about $950$ or more will have the truth in their list.
+++ Ours
The first does not follow. The box was there before the draw, and nothing was said about chances for boxes. The sentence can even be plainly wrong in a given case, as behind the curtain.

The second follows. The third follows as well, if they draw independently. The number may be a little smaller by chance. It does not matter whether their boxes are alike.
:::

:::try silly
Here is a method without any tickets. Throw a die with twenty faces. If it shows $1$, name the empty list. Otherwise name the list of all whole numbers. Does it keep the promise of $95\%$?
+++ Ours
Yes, for every box. The promise forbids only one thing, that the truth is missing too often. That a list should be short, and that it should say something, one has to ask for separately.
:::

A small case that everybody meets: a new medicine was given to $100$ people, and nobody had the feared reaction. How frequent may it be all the same?

:::try nothing
Find the list for the unknown chance $p$ of a reaction, at the level of $95\%$. Find a simple rule for $n$ people without a reaction.
+++ A hint
Reject $p$ if no reaction among $100$ people would have a chance of at most $0.05$.
+++ Ours
The chance that nobody of $100$ has a reaction is $(1-p)^{100}$. This is more than $0.05$ as long as $p < 0.0295$. So reactions in nearly three of a hundred people are not excluded.

As $(1 - p)^n \le e^{-pn}$ and $e^{-3} < 0.05$, every $p \ge \frac3n$ is rejected. *Nothing seen in $n$ cases: then hardly more than three in $n$.*
:::

# Weighed boxes
@ May one put chances on the sources?

The sentence that did not follow is the one that everybody wants. *How likely is it that $N$ lies between $30$ and $61$?* For this one must have chances for boxes before the tickets are drawn.

Suppose that you know the printer. He makes boxes with $30$ up to $100$ tickets, and all these sizes are equally common. Imagine very many boxes, and four tickets drawn from each. Keep only the tables on which $1, 2, 3, 30$ lie. What was in those boxes?

:::try bayes
How large is the share of the boxes with $N$ tickets among those that are kept? In which proportion do $N = 30$ and $N = 60$ remain?
+++ A hint
A box with $N$ tickets gives just these four with the chance $1/\binom N4$.
+++ Ours
There were equally many of each size, and of those with $N$ tickets the share $1/\binom N4$ is kept. So the sizes remain in the proportions $1/\binom N4$. There are $\binom{60}4/\binom{30}4 = 17.8$ times as many boxes with $30$ tickets as with $60$.

If the sizes were not equally common, one multiplies their first shares by these numbers.
:::

:::law The rule of Bayes
Give each possible source a chance before the sample is seen. Then, once it is seen, the chance of a source is proportional to
$$\text{its chance before} \times \text{the chance that it gives to the sample} .$$
:::

*Proof.* The product is the chance that this source was chosen *and* gave this sample. Divide by the sum of these products over all sources, which is the chance of the sample. (It must not be $0$.) $\square$

For the printer's boxes the size lies between $30$ and $61$ with the chance $0.92$. This is a chance for $N$, and it is not the $95\%$ of the list. It answers another question, and it had to be paid for with knowledge about the printer.

:::piece weigh
:::

*Choose what you believed before, and draw further tickets from the same box.* The bars show the chances of the sizes after what was seen.

:::try flat
Somebody has no printer to ask and says: "I assume nothing, so I take all sizes as equally likely." What do you say?
+++ A hint
A square has a side between $0$ and $1$, and somebody "assumes nothing" and takes all sides as equally likely. What does this person believe about the area?
+++ Ours
All sizes *up to where*? Up to $100$ the mean size after the four tickets is $41.0$, and up to $1000$ it is $43.5$. For all whole numbers without an end there are no equal chances at all. They would add up to $0$ or to infinity, and not to $1$.

And the square: the area is less than $\frac14$ if the side is less than $\frac12$. So whoever finds all sides equally likely finds it as likely that the area is below $\frac14$ as above. Another person who assumes nothing about the *area* would say one quarter. Equal chances are a belief too.
:::

So the price of a chance for the truth is a belief. How much does the belief matter?

:::try duel
Letters come independently, always from the same source. There are finitely many letters and two possible sources, with different chances $p_i$ and $q_i$ for them, and the first is the true one. Let $R_n$ be the chance of the first $n$ letters under $q$ divided by their chance under $p$. Show that surely $R_n \to 0$.
+++ A hint
Look at $\sqrt{R_n}$. What is its mean for a single letter?
+++ Another hint
Let $\rho = \sum\sqrt{p_iq_i}$. Show $\rho < 1$. Then the mean of $\sqrt{R_n}$ is at most $\rho^n$. How likely is it that $\sqrt{R_n}$ exceeds $\rho^{n/2}$?
+++ Ours
From $\left(\sqrt{p_i} - \sqrt{q_i}\right)^2 \ge 0$ we get $\sqrt{p_iq_i} \le \frac{p_i + q_i}2$, and for some letter it is strictly less. Add up: $\rho < 1$.

For one letter the mean of $\sqrt{q/p}$ is the sum of $p_i\sqrt{q_i/p_i}$ over the letters with $p_i > 0$, and that is at most $\rho$. The letters are independent, so the mean of $\sqrt{R_n}$ is at most $\rho^n$. The cases with $\sqrt{R_n} \ge \rho^{n/2}$ contribute at least $\rho^{n/2}$ times their chance to this mean. So their chance is at most $\rho^{n/2}$. (If $\rho = 0$, then $R_n = 0$ from the first letter on.)

The sum of these bounds over all $n$ is finite. So the chance that it happens at all after the letter $m$ is at most the rest of a finite sum, and it tends to $0$. Surely it happens only finitely often. From then on $R_n < \rho^n$, and this tends to $0$.
:::

:::law The truth overtakes
Let finitely many different sources be possible, each with a positive chance before. If the letters come independently from one of them, then the chance of this one, given the first $n$ letters, surely tends to $1$.
:::

*Proof.* By the duel each wrong source falls behind the true one by a factor that tends to $0$. There are finitely many, and the chances before are fixed positive numbers. $\square$

So two people with different beliefs end up with the same conviction, *if neither of them has excluded the truth from the beginning*. What had the chance $0$ before has it for ever.

## A source that is not there

Now two machines, each printing white and black.

The first is a coin with a secret. When it was made, its chance $c$ for white was chosen at random between $0$ and $1$, all numbers equally. Since then it has tossed itself, always with this $c$.

The second is an urn without a secret. In the beginning it contains one white and one black ball. It draws a ball at random, prints its colour, and puts it back *together with a new ball of the same colour*. And so on.

:::piece urns
:::

*Let both print, and decide which one is the urn.* You can be right or wrong as often as you like.

:::try polya
Show that the urn prints any given row with $k$ white and $n - k$ black with the chance $\dfrac1{(n+1)\binom nk}$.
+++ A hint
Follow a row like white, white, black. Which fractions are multiplied? You have seen this product already.
+++ Ours
Before a draw after $m$ balls, $j$ of them white, the urn contains $j + 1$ white balls among $m + 2$. So a white one has the chance $\frac{j+1}{m+2}$. These are exactly the shares of the learner who bet on the coin. The product is $\frac{k!\,(n-k)!}{(n+1)!}$, whatever the order.
:::

:::try billiard
Show that the coin with the secret prints the same row with the same chance.
+++ A hint
Make the coin out of darts. Throw a first dart at the numbers between $0$ and $1$; it marks $c$. How can one print "white" with the chance $c$ with another dart?
+++ Another hint
Then there are $n + 1$ darts, all thrown alike. Which place does the first one have among them, counted from the left?
+++ Ours
Print white whenever a further dart lands to the left of the first one. That has the chance $c$, independently each time. So $k$ of the $n$ results are white exactly if the first dart is number $k + 1$ from the left among all $n + 1$. All darts are alike, so each place has the same chance, $\frac1{n+1}$. And all $\binom nk$ rows with $k$ white ones are equally likely, for one may exchange the later darts. So each row has the chance $\frac1{(n+1)\binom nk}$.
:::

The two machines give *every* row the same chance. No sample can tell them apart, neither a short one nor one with a billion letters. In the one a number was there from the beginning, and in the other there never was one. Only the draws themselves decide, little by little, where the share of white will settle.

Bruno de Finetti showed how general this is. If the order of the results in an endless row of white and black means nothing to somebody, so that all rows of the same length with equally many white ones are equally likely to them, then [their chances are just those of a coin with a secret](A:prob.statistics.de-finetti), for some distribution of the secret. Whoever believes that the order tells nothing need not decide whether there "really" is a source behind it.

:::answer 2
**What does a sample say about where it came from?** You can weigh the sources now. What comes from the sample, what comes from you, and what has turned out not to be a question at all?
:::

# The staircase and the rest
@ What does a sample never say?

So far we had a short list of possible sources. Now we allow everything. Numbers come independently, always with the same law, and we know nothing about it.

Draw a staircase: over each number $t$ let its height be the share of the sample that is at most $t$. Let $F(t)$ be the true chance that a number is at most $t$. For one single $t$ the share comes close to $F(t)$ when there are many numbers. For a single place the share is off by $\delta$ or more with a chance of at most $\frac1{4n\delta^2}$, as for every coin. But there are infinitely many places $t$. Is there perhaps always one that lags behind?

:::try staircase
Let $K$ be a whole number, at least $2$. Choose $K - 1$ places $t_1 \le t_2 \le \dots$, where $t_j$ is the first place at which $F$ reaches $\frac jK$. Suppose that at each of them the shares "at most $t_j$" and "less than $t_j$" are both off by less than $\frac1K$. How far can the staircase be from $F$ anywhere?
+++ A hint
Both climb and never fall. Between two neighbouring places, how much can $F$ grow?
+++ Ours
Let $t$ lie between $t_j$ and the next place, $t_{j+1}$. There $F(t) \ge \frac jK$, and the chance of "less than $t_{j+1}$" is at most $\frac{j+1}K$. The staircase at $t$ is not higher than the share "less than $t_{j+1}$", so it is less than
$$\frac{j+1}K + \frac1K \ \le\ F(t) + \frac2K .$$
From below it is the same with the share "at most $t_j$". To the left of the first place and to the right of the last one the argument works too, with $0$ and $1$ in the place of the missing share. So the staircase is nowhere off by $\frac2K$ or more. It does not even come arbitrarily near to this: if $\delta < \frac1K$ is the largest of the finitely many errors, it is nowhere off by more than $\frac1K + \delta$.
:::

There are at most $2K$ shares to watch, and each is off by $\frac1K$ or more with a chance of at most $\frac{K^2}{4n}$. So all of them behave, except with a chance of at most $\frac{K^3}{2n}$.

:::law The whole staircase at once
Let $n$ numbers be drawn independently with the same law. For each whole number $K \ge 2$ the staircase of the sample differs from the true $F$ by less than $\frac2K$ at all places at once, except with a chance of at most $\frac{K^3}{2n}$. This holds for every law.
:::

With $K = 200$ and enough numbers one knows the whole curve up to one per cent, *without having assumed anything about the source*. That a statement holds for every law, with the same $n$, is much more than one could hope for. The true errors are far smaller than our bound says.

So a large sample says everything? Then surely it says also the simplest thing of all, the mean.

:::piece stairs
:::

*Take a source, and enough numbers.* One of the two sources gives a number between $0$ and $1$. The other does the same, except once in ten thousand times, when it gives a million.

:::try hopeless
Suppose somebody has a method that makes an upper bound $U$ for the mean out of $n$ independent numbers. It keeps its promise for *every* law on the numbers $\ge 0$ with a finite mean: $U$ is at least the mean with a chance of at least $95\%$. Show that for every such law and every number $B$, $U$ is at least $B$ with a chance of at least $95\%$.
+++ A hint
Change the law a little. With a tiny chance $\eta$ replace the number by a gigantic one. How large can you make the mean? How likely is it that the sample notices?
+++ Ours
Let $\eta > 0$ be small, and let $h$ be so large that $\eta h \ge B$. The new source gives $h$ with the chance $\eta$, and otherwise a number from the old one. Its mean is at least $B$. So for the new source $U \ge B$ has a chance of at least $95\%$.

With the chance $(1-\eta)^n$ no gigantic number comes among the $n$, and then one has simply a sample from the old source. So the chances of an event for the two sources differ by at most $1 - (1 - \eta)^n$. For the old source $U \ge B$ therefore has a chance of at least $0.95 - \left(1 - (1-\eta)^n\right)$. This holds for each $\eta > 0$, and so the chance is at least $95\%$.
:::

:::law No bound for the mean
A method that gives an upper bound for the mean from $n$ independent numbers, and keeps the level of $95\%$ for every law on the numbers $\ge 0$ with a finite mean, gives a number beyond every given bound with a chance of at least $95\%$, *even if only zeros come*.
:::

So it says nothing. R. R. Bahadur and Leonard Savage published theorems of this kind in 1956. The reason is not that we have not found the right method. The two sources in the piece differ by a hair on the staircase, by at most one ten-thousandth at every place. The means differ by about a hundred. The mean depends on something that a sample of a given size need not have met.

One may look at it from the other side. An upper bound is impossible, but a lower one is easy.

:::try lower
All numbers are $\ge 0$ and have the mean $\mu$, and $x$ is one of them. Find a lower bound for $\mu$ that is right with a chance of at least $95\%$.
+++ A hint
How often can a number that is never negative be twenty times as large as its mean?
+++ Ours
If $\mu > 0$, the cases with $x \ge 20\mu$ contribute at least $20\mu$ times their chance to the mean $\mu$. So their chance is at most $\frac1{20}$. In all other cases $\mu > \frac x{20}$. If $\mu = 0$, then $x$ is surely $0$. So $\frac x{20}$ is a lower bound that is right with a chance of at least $95\%$.
:::

*What was seen can prove that there is much. What was not seen cannot prove that there is little*, unless one knows a bound from elsewhere. If one knows that no number is larger than $1$, everything is different, and the average is off by $\delta$ or more with a chance of at most $\frac1{4n\delta^2}$ again. This knowledge does not come from the sample.

# Your turn
@ Where does the chance come in?

In each of these problems one has to find the sources that are compared, and the place where the chance enters.

## Four problems

:::try tea
**Eight cups.** Muriel Bristol said that she could taste whether the milk or the tea had been poured into the cup first. Ronald Fisher described a test: eight cups, four of each kind, are brought in a random order, and she has to pick out the four with the milk first. How likely are four right cups if she tastes nothing? How likely are at least three? She had nothing random about her. So where does the chance come from? What becomes of the calculation if the cook brings the cups in an order that he likes?
+++ A hint
How many ways are there to choose four of eight?
+++ Ours
There are $\binom84 = 70$ choices. If she tastes nothing, whatever she does is one of them, and the shuffled order makes each equally often the right one. So all four are right with the chance $\frac1{70}$, that is $1.4\%$. Exactly three right ones and a wrong one: $4 \cdot 4 = 16$ choices. So at least three has the chance $\frac{17}{70}$, nearly one in four, and that would convince nobody.

The chance comes from *the shuffling*. Nothing needs to be known about tongues, or tea, or how a person guesses. If the cook chooses the order, the $\frac1{70}$ means nothing: he and she may simply share a taste for certain patterns. Whoever wants to use chance in the proof should put it in with their own hands.
:::

:::try fish
**How many fish?** You catch $100$ fish in a pond, mark them, and put them back. A week later you catch $60$, and $15$ of them carry the mark. For which number $N$ of fish is this result most likely? What have you assumed?
+++ A hint
Let $L(N)$ be the chance of the result. Look at the quotient $L(N)/L(N-1)$, in which nearly everything cancels.
+++ Ours
$L(N) = \binom{100}{15}\binom{N-100}{45}\big/\binom N{60}$, for $N \ge 145$. So for $N \ge 146$
$$\frac{L(N)}{L(N-1)} = \frac{(N-100)(N-60)}{(N - 145)\,N} .$$
This is at least $1$ exactly if $N^2 - 160N + 6000 \ge N^2 - 145N$, that is, $N \le 400$. So $L$ rises up to $399$, has the same value at $400$, and then falls. The quarter with the mark agrees with $100$ out of $400$.

Assumed is that marked and unmarked fish are caught equally easily and that all marked ones are still there. If fish that were caught once are shy of the net, there are fewer than you think. The sample cannot say so.
:::

:::try secret
**An embarrassing question.** You want to know how many people have once done something that nobody admits. Each person tosses two coins, which only they see. If the first shows heads, they answer truly. If it shows tails, they say "yes" if the second shows heads and "no" if it shows tails. Out of $1000$ people $350$ say "yes". What share has done it? How much does a "yes" betray about the one who says it?
+++ A hint
If the share is $p$, what is the chance of a "yes"? And what are the two chances of a "yes" for one person, with and without the deed?
+++ Ours
A "yes" has the chance $\frac p2 + \frac14$. From $0.35$ one gets $p = 0.2$. The share of "yes" typically trembles by at most $\frac1{2\sqrt{1000}} = 0.016$, and so $p$ is known up to about twice as much.

Whoever has done it says "yes" with the chance $\frac34$, and whoever has not with the chance $\frac14$. So a "yes" multiplies the odds that somebody has done it by $3$, and by no more, whatever one knew about this person before. It is a sample with one single letter, and one has decided in advance how loudly it may speak. Stanley Warner proposed the first method of this kind in 1965.
:::

:::try betmean
**Bet on a mean.** Independent numbers $\ge 0$ come one after the other. Somebody claims that each of them has a mean of at most $1$. You cannot compute any chance, for you know nothing else about their laws. Find a way to watch them and to reject the claim with a chance of at most $5\%$ if it is true. What do you say after $4, 0, 3, 5, 2, 6$?
+++ A hint
Buy a share. It costs $1$ euro and pays the number that comes, in euros.
+++ Another hint
If you put everything into it, the first $0$ ruins you. Do not put in everything.
+++ Ours
Begin with $1$. Each time put half of your fortune into shares. If the number $x$ comes, the fortune is multiplied by $\frac{1 + x}2$. If the claim is true, the mean of this factor is at most $1$, so the game is fair or worse than fair. The proof about fortunes in fair games works for this as well. So the chance that the fortune ever reaches $20$ is at most $\frac1{20}$.

For the six numbers the factors are $2.5,\ 0.5,\ 2,\ 3,\ 1.5,\ 3.5$, with a product of about $39.4$. After the fifth it was $11.25$, and the sixth decides. You may reject the claim. And no assumption was made about the shape of the laws.
:::

## Still open

**A sample that speaks too softly.** At a party with $n$ people a coin was tossed for each pair, and it decided whether the two know each other. Or somebody first chose $k$ people in secret and made all of them know one another, and only the other pairs were left to the coin. You see who knows whom. Which of the two happened? With a million people chance alone as good as never makes a group of $40$ in which everybody knows everybody. So the sample says it, as soon as $k$ is $40$. One only has to go through all groups of $40$. This cannot be done, for there are more than $10^{190}$ of them. All quick methods that anybody knows need a group of about $\sqrt n$, here about a thousand. It is widely believed that below this no quick method exists, and nobody can prove it. So between $40$ and $1000$ the answer lies open before us, and as far as we know, nobody can read it.

**How unusual is a large total?** Let $n$ independent numbers $\ge 0$ have the mean $1$ each. How likely is it at least that their sum stays below $n + 1$? One number can already be $2$ with the chance $\frac12$ and $0$ otherwise. Uriel Feige conjectured that the chance is never below $\frac1e$, however different the numbers are. In July 2026 Zipei Nie and Jiaye Wei made a short proof public, and it takes an idea from bounds for an unknown mean. And for the sum to stay below $n + \delta$, with any $\delta > 0$? Two examples come to mind. All numbers but one are always $1$, and the last is $1 + \delta$ with the chance $\frac1{1 + \delta}$ and $0$ otherwise. Then the chance is $\frac\delta{1 + \delta}$. Or each number is $n + \delta$ with the chance $\frac1{n + \delta}$ and $0$ otherwise. Then it is $\left(1 - \frac1{n + \delta}\right)^n$, which comes close to $\frac1e$ for large $n$. In a preprint of autumn 2026 Zhi Ling announces a proof that nothing is worse than the worse of these two. If it stands, this question is no longer open.

:::answer 3
**What does a sample say about where it came from?** Answer for the last time. Say what it can compare, what a promise of $95\%$ belongs to, what one has to bring along oneself, and what no sample can say.
:::

:::ours
**Our answer.** A sample seldom names its source. It gives each possible source a chance, and what it says about two of them is the quotient of these two chances. If some part of it has the same chances for all sources once the rest is known, this part says nothing, and one does well to average over it.

One can judge a rule by what it would do for each source, before the sample is seen. From this come the promises of statistics: right on average, an honest coin accused at most once in twenty times, the truth in the list with a chance of $95\%$. They belong to the method and to the plan. They say nothing about the case on the table, and one who looks again and again until it suits breaks them. A fortune won in a fair game may be watched as long as one likes.

A chance for the source itself can be had only if one brings chances for the sources along. If these are finitely many different ones, each with a positive chance, and the observations come independently from one of them, then in the end it surely outweighs the others, whatever the weights were.

And there are limits that no patience removes. Two sources that give the same chances to all samples cannot be told apart, and it can even be that one of them contains a secret number and the other does not. A large sample shows for every law how the numbers are distributed, everywhere nearly right at the same time. But without a bound that comes from elsewhere it does not say how large the mean can be.
:::

:::found
- The largest ticket, the unseen gap, and the best rule that is right on average
- Why one may throw away a part of a sample, and how it still improves a rule
- That a rule which is wrong on average can be nearer to the truth
- The best way to choose between two sources
- Why whoever looks often enough always finds something, and a kind of evidence with which one may
- What ninety-five per cent refer to
- Chances for the sources, what they cost, and how fast the truth overtakes finitely many rivals
- An urn that nobody can tell from a coin with a secret
- The whole staircase of a law, known up to a small error, and a mean that remains unknown
:::
