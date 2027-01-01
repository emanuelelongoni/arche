---
id: dev.prob.independence.stopped-sum.first-girl
title: When may a gambler stop?
status: draft
commission: the reading "when-may-gambler-stop" of the inquiry "independence" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.independence.stopped-sum.first-girl/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.independence.only-sums.ten-million-hats, dev.prob.independence.room.the-lamp, dev.prob.chance.tail-sum.double-until-you-win]
---

A gambler who goes home after the first win hopes to end ahead. Here is the same trick with children.

In a country each child is a girl or a boy with the same chance, whatever came before. Each couple has children until the first girl, and then no more, but at most ten children. So no family has two girls. But a family can have nine boys.

:::write guess line | Your guess
Are there more boys than girls in this country, on average? Or more girls?
:::

## Count by rounds

Let us not go from family to family. Call all first children of the country to one place, then all second children, and so on.

:::pause
How many girls are there among the first children, on average? And among the second children? Does it matter that only some families have a second child?
+++
With $F$ couples there are $\frac F2$ girls among the first children, on average, and $\frac F4$ among the second, since a second daughter needs first a boy and then a girl. And this is half of what a round can give: a second child is born only if the first one was a boy, but once it is born, it is a girl with the chance $\frac12$, like any other. So whichever families take part in a round, the average number of girls in it is half the number of these families, even if there are none.
:::

[In each round there are as many girls as boys][^rounds] on average. So it is the same in the whole country. *The couples decide how many children are born. They do not decide what a child will be.*

[^shares]: The average over the families is $\frac12 \cdot 0 + \frac14 \cdot \frac12 + \frac18 \cdot \frac23 + \dots + \frac1{2^{10}} \cdot \frac9{10} + \frac1{2^{10}} \cdot 1 \approx 0.307$. The last term is for ten boys. In the other average the number of boys that a family has on average is divided by the number of children that it has on average. This is not the average share of boys in one small country. If it had a single family, that would be $0.307$ again.

[^rounds]: ![rounds]
  A column for each of sixteen families, a row for each round. Filled: a girl, and the family leaves the table. Open: a boy. Given the families that take part in a round, the average number of girls in its row is half the number of these families, even if nobody takes part.

But now ask each family which *part* of its children are boys, and take the average over the families. With the first girl as child $j$ the part is $\frac{j-1}j$, and with ten boys it is $1$. The average is about $0.31$, and not one half.

:::pause
Is this a contradiction? Who is counted how often?
+++
No. A family has only one child, a girl, with the chance $\frac12$, and then it reports $0$. A family with nine boys and a girl reports $\frac9{10}$, and counts just as much as a family with one child. If one counts children, its ten children count ten times as much. [These are two averages with different weights](/read/dev.prob.chance.functional.two-buses), and both are right. The first gives [each possible family its chance][^shares] as its weight. The second gives it its chance times the number of its children, and then the boys have exactly one half.
:::

So a newspaper may write "In the average family less than a third of the children are boys", and another one "On average as many boys are born as girls", about the same country. Real families are not like this model, of course.

## What the rule may know

What have we used? That the decision to go on is made *before* one knows the next child. This can be said exactly.

Let $X_1, \dots, X_n$ be the results of the rounds, and let $\tau$ be the number of rounds that are played. It is called a *stopping time* if for each $t = 0, 1, \dots, n$ one can tell from $X_1, \dots, X_t$ alone whether $\tau \le t$. A rule that looks into the future is not a stopping time.

:::pause
Which of these are stopping times, for ten independent tosses of a fair coin? *Stop at the first heads, or after ten tosses. Stop at the last heads, or after ten tosses if there is none. Stop one toss before the first tails, or after ten tosses if there is none.*
+++
Only the first one. Whether a heads is the last one depends on the tosses that are still to come. And whoever stops before the first tails must know that tails is coming.
:::

:::atom prob.independence.stopped-sum | The sum up to a stopping time
Let $X_1, \dots, X_n$ be real random variables on a finite probability space, all with the same expectation $\mu$. For $2 \le t \le n$ let $X_t$ be independent of the list $(X_1, \dots, X_{t-1})$. Let $\tau$ be a stopping time with values in $\{0, \dots, n\}$. Then
$$E(X_1 + \dots + X_\tau) = \mu\,E(\tau) ,$$
where the sum is $0$ if $\tau = 0$.
:::

:::pause
Prove it in the way of the country. Let $Z_t$ be $1$ if round $t$ is played, and $0$ if not. Write the total as a sum over *all* rounds. What does $Z_t$ depend on?
+++
The total is $X_1Z_1 + \dots + X_nZ_n$. Round $t$ is played if one has not stopped after $t - 1$ rounds. So $Z_t$ is a function of $X_1, \dots, X_{t-1}$, and $Z_1$ is constant. Hence $X_t$ and $Z_t$ are independent, and $E(X_tZ_t) = \mu\,P(\tau \ge t)$.

[Expectations may be added](/read/dev.prob.independence.only-sums.ten-million-hats), and $P(\tau \ge 1) + \dots + P(\tau \ge n) = E(\tau)$ is [the mean of a waiting time](/read/dev.prob.chance.tail-sum.double-until-you-win).
:::

This is known as *Wald's identity*. *A rule for stopping can choose how long one plays. It cannot choose what a round is worth.* If a round is worth nothing on average, then so is every rule for which the number of rounds has a bound that is fixed beforehand.

Do not believe it at once. Here are all the ways in which four independent tosses of a fair coin can go. Heads wins one coin, tails loses one. Click where you would go home.

::live prob-independence/own-rule

You can make it likely to go home with a win. [You pay with a few bad evenings](/read/dev.prob.chance.tail-sum.double-until-you-win), always exactly.

And what would the future be worth? Somebody who knows all four tosses beforehand can go home at the best moment. [This brings $\frac{19}{16}$ of a coin][^future] on average, in the same fair game. *Cleverness is worth nothing here, and only the future is worth money.*

[^future]: The best moment may be before the first toss, with $0$. Among the sixteen rows of tosses the highest win is $4$ once, $3$ once, $2$ four times, $1$ four times and $0$ six times. Together this is $4 + 3 + 8 + 4 = 19$.

::drills rules

## A goal, and ruin

You have $a$ coins and want to have $N$, with $0 < a < N$. In each round you win or lose one coin with the chance $\frac12$, independently of the past. You stop when you have $N$ coins, or none. How likely is it that you reach your goal?

:::pause
Stop after $n$ rounds at the latest. What is your average fortune then? What happens when $n$ grows?
+++
Each round is worth $0$, so by the theorem the average fortune is still $a$, for every $n$. The chance that the game lasts longer than $n$ rounds tends to $0$, since any $N$ wins in a row would end it. And while it lasts, the fortune is less than $N$. So these unfinished games add less and less to the average.

What is left in the limit is $N \cdot P(\text{goal}) + 0 \cdot P(\text{ruin}) = a$.
:::

So *the chance of reaching the goal is $\frac aN$.* Who wants to make a hundred coins out of ten succeeds in one of ten cases. It takes patience: [the game lasts $a(N - a)$ rounds on average][^long], here $900$.

[^long]: The [theorem on the gambler's ruin](/atom/prob.finite.ruin) says it, for the fair game. With one coin and the goal $1000$ one plays $999$ rounds on average, although half of these games end after the first round.

And if the game is just a little unfair? At roulette one wins a bet on red with the chance $\frac{18}{37}$. Then the chance of making $100$ out of $10$, one coin at a time, is about $\frac1{309}$. *A disadvantage that one hardly feels in a single round decides nearly everything in a long game.* Whoever always puts down ten coins at once, until there are $100$ or none, plays a much shorter game. This succeeds [about once in $13$ times][^ruin].

[^ruin]: With $r = \frac{1-p}p$ the chance is $\frac{1 - r^a}{1 - r^N}$ for $0 < p < 1$ and $p \ne \frac12$. Here $r = \frac{19}{18}$, with $a = 10$ and $N = 100$. With ten coins as the unit one has $a = 1$ and $N = 10$. It is again a fair game in disguise: $r$ to the power of one's fortune keeps its average.

## Fair, given the past

Look at the proof once more. We did not really need that the rounds are independent. It was enough that the next round is worth $0$ on average, *whatever has happened so far*. The stakes may depend on the past, and so may the game.

On a finite probability space, a sequence of real random variables $M_0, M_1, \dots, M_n$ in which $M_t$ is determined by the first $t$ observations, and in which the average of $M_{t+1}$, given any such observations of positive chance, is $M_t$, is called a *martingale*. Stopping times are now meant for the same observations. It is the fortune in a fair game.

:::atom prob.finite.optional-stopping | No rule for stopping beats a fair game
Let $M_0, \dots, M_n$ be a martingale on a finite probability space, and let $\tau$ be a stopping time with values in $\{0, \dots, n\}$. Then $E(M_\tau) = E(M_0)$.
:::

The proof is the old one. The fortune at the end is $M_0$ plus the changes $M_{t+1} - M_t$ in the rounds that are played. Whether a round is played is known before it, and given all that is known, the change is $0$ on average.

The bound $n$ for the number of rounds can't simply be left out. [Who may double for ever](/read/dev.prob.chance.tail-sum.double-until-you-win) ends with one coin more, out of nothing but fair bets.

## Gamblers as a clock

Toss a fair coin, each toss independent of the others, until two heads come one after the other. Or toss it until tails comes directly after heads. Which takes longer, on average? Both words, $HH$ and $HT$, have the chance $\frac14$ at any two places.

:::pause
Make a guess before you go on.
+++
Many people say that it takes equally long. It doesn't. Let us ask the gamblers.
:::

Before each toss a new gambler comes into the casino with one coin. This gambler bets it on $H$. Who loses goes home with nothing. Who wins has two coins, and bets both on the second letter of the word. Who wins again has four. All bets are fair. So the coins that the gamblers own, less the coins that they have brought, form a martingale, and *on average the gamblers together own as many coins as they have brought, and this is the number of tosses.*

:::pause
The casino closes as soon as $HH$ appears. What do the gamblers own at this moment? And what do they own if it closes at the first $HT$?
+++
*At $HH$:* the last but one has won twice and has $4$ coins. The last one came before the last toss, bet on $H$ and has $2$. All others have lost. Together they own $6$ coins.

*At $HT$:* the last but one has $4$ coins. The last one bet on $H$, and $T$ came. Together they own $4$.
:::

So *one waits six tosses for $HH$ on average, and only four for $HT$.* The gamblers are a clock that shows the average time. [The bound that the theorem needs][^cap] does no harm here.

[^cap]: Close after $n$ tosses at the latest. Then the theorem holds, and the coins on the table are on average as many as the tosses. If the word comes after $T$ tosses, this number of tosses has the average $P(T \ge 1) + \dots + P(T \ge n)$, which tends to $E(T)$. And the gamblers never own more than $6$ coins together. The chance that the word has not come after $n$ tosses tends to $0$, for each new pair of tosses is the word with the chance $\frac14$. So the coins have in the limit the average that they have when the word has come.

Now let two friends watch *the same* row of tosses. One waits for $HH$, the other for $HT$.

:::pause
Who of them is more likely to be served first?
+++
Neither. Nothing can happen before the first $H$, which comes with the chance $1$. Then the next toss decides, and it is fair, whatever came before.
:::

*So $HT$ does not come first more often, and still it comes sooner on average.* How can this be? The difference arises afterwards. If $HH$ came first, the other friend only waits for the next tails, two tosses on average. But if $HT$ came first, its $T$ is useless for $HH$, and the first friend begins again from nothing, with six tosses to go on average.

A monkey hits the $26$ letters of a typewriter at random, all alike and independently. Here a fair bet pays $26$ times the stake, and somebody who has guessed $k$ letters in a row owns $26^k$ coins. When the word is complete, those gamblers own something for whom the last $k$ letters of the word are also its first $k$ letters. This is so for $k = 11$, $4$ and $1$. By the same reasoning it takes $26^{11} + 26^4 + 26$ letters on average until ABRACADABRA is written. *The word ends as it begins, with ABRA and with A, and for this one has to pay.*

::drills clock

:::recall guess
There are as many boys as girls, on average. The rule decides how many children there are, and how they are spread over the families. It does not decide what the next child is. You wrote:
:::

:::write whole-proof proof | The value of a round
Let $X_1, \dots, X_n$ have the same expectation $\mu$ on a finite probability space, and let each $X_t$ with $t \ge 2$ be independent of the list of the earlier ones. Let $\tau$ be a stopping time with values from $0$ to $n$. Show without looking back that the average of $X_1 + \dots + X_\tau$ is $\mu\,E(\tau)$. Where do you use that the rule does not look into the future?
+++ hint
Give every round a variable that is $1$ if the round is played.
+++
Let $Z_t$ be $1$ if $\tau \ge t$, and $0$ otherwise. Then $X_1 + \dots + X_\tau = \sum_{t=1}^n X_tZ_t$.

The event $\tau \ge t$ is the opposite of $\tau \le t - 1$. *Here the rule comes in:* this event is determined by $X_1, \dots, X_{t-1}$. So $Z_t$ is a function of these variables, and it is constant for $t = 1$. Therefore $X_t$ and $Z_t$ are independent, and $E(X_tZ_t) = E(X_t)\,E(Z_t) = \mu\,P(\tau \ge t)$.

Adding over all rounds gives $\mu\sum_{t=1}^n P(\tau \ge t) = \mu\,E(\tau)$. The last step is the formula for the mean of a waiting time: $\tau = \sum_t Z_t$.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Count by rounds and not by players. Whether a round is played is known before it, and so the rule cannot change what the round is worth on average.
- If the number of rounds has a bound that is fixed beforehand, and each round has the same average $\mu$ and is independent of the past, the average total is $\mu$ times the average number of rounds.
- In a fair game with steps of one coin one comes from $a$ to $N$ before ruin with the chance $\frac aN$.
- To find an average time, bring one new coin into the game in each round, and let the gamblers bet fairly. Then compare on average what they own at the end with the number of rounds: first with a fixed last round, and then check that both averages pass to the limit.
:::

## Problems

::problem x.prob.independence.before-the-six

:::write next-card proof | Say "now"
A pack of $52$ cards, $26$ red and $26$ black, is well shuffled, so that all orders are equally likely. The cards are turned over one after the other, and you watch. At any moment you may say "now!", once. If the next card is red, you win. If you have said nothing before the last card, the last card counts.

You may wait until more black cards than red ones have gone. Then more red ones than black ones are left.

(a) You say "now" before the first card. How likely is it that you win?

(b) Let $M_t$ be the share of red cards among those that are left after $t$ cards, for $t = 0, \dots, 51$. Show that it is a martingale.

(c) What is the best strategy, and how likely is a win with it?

(d) Find a reason for (c) that needs no calculation at all. Suppose that in place of the next card the *last* card of the pack decides.
+++ hint
(b) Let $r$ of the $m$ cards that are left be red. What is the share after the next card, if it is red, and if it is black?
+++ hint
(d) What is known, when you say "now", about the next card and about the last one?
+++
(a) $\frac12$.

(b) Let $r$ of $m \ge 2$ cards be red. The next card is red with the chance $\frac rm$, and then the share is $\frac{r-1}{m-1}$. Otherwise it is $\frac r{m-1}$. The average is
$$\frac rm \cdot \frac{r-1}{m-1} + \frac{m-r}m \cdot \frac r{m-1} = \frac{r(m-1)}{m(m-1)} = \frac rm .$$
This holds whatever the cards before were.

(c) If you say "now" after $\tau$ cards, you win with the chance $M_\tau$, given all that you have seen. Whether you say it depends only on the cards that you have seen, so $\tau$ is a stopping time with values from $0$ to $51$. Your chance to win is $E(M_\tau) = M_0 = \frac12$. *All strategies are equally good, and the most careful observer does as well as somebody who is asleep.* Suppose you wait until more red cards than black ones are left. When this happens, you win more often than not. But when it never happens, the last card is black, and you lose for certain.

(d) When you say "now", the cards that are left are in a random order, all orders being equally likely. So the next one and the last one are red with the same chance. Hence every strategy wins as often as if the last card of the pack decided. But that card lies there from the beginning, and before you have seen any card it is red with the chance $\frac12$. So this is your chance to win, with every strategy.
:::
