---
id: dev.prob.chance.functional.two-buses
title: Whose average is it?
status: draft
commission: the reading "whose-average" of the inquiry "chance-means" in docs/proposals/levels (issue 3774)
mathematics: dev.prob.chance.functional.two-buses/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: [dev.prob.chance.transport.two-pages]
---

Two buses drive to the sea. One carries $10$ children, the other one $90$. The company reports: *our buses carry $50$ children on average.*

At the sea somebody asks every child: how many children were on your bus? Ten children say $10$, and ninety say $90$. The average of the hundred answers is

$$\frac{10 \cdot 10 + 90 \cdot 90}{100} = 82 .$$

The company says $50$, and the children say $82$. Nobody has lied.

:::write guess line | Your guess
Who has made a mistake, the company or whoever asked the children? Or what is going on?
:::

## The same two buses, weighed twice

Both sides speak about the same number, the number of children on a bus. So let us write both averages as sums over the same two buses.

:::pause
The company takes $50 = \frac12 \cdot 10 + \frac12 \cdot 90$. Write $82$ as a sum of the same kind.
+++
$82 = \frac1{10} \cdot 10 + \frac9{10} \cdot 90$. A tenth of the children sat on the small bus and nine tenths on the large one.
:::

The outcomes are the two buses, and the random variable is the same. Only the *weights* are different. The company picks a bus and gives both the same chance. Whoever asks a child picks the large bus nine times as often. *An average is not a property of the buses. It belongs to the buses together with weights.* So nobody has made a mistake. They have answered two questions.

In general let $\Omega$ be a finite set of outcomes with [weights $P(\omega)$ that have the sum $1$](/read/dev.prob.chance.symmetry.nine-or-ten), and let $X$ be a random variable with real values. Its *expectation* is

$$E(X) = \sum_\omega X(\omega)\,P(\omega) .$$

The name is misleading, for no bus carries $50$ children, and nobody should expect to see one that does. A better picture is [a beam][^beam]. Put the weights on a line, each at the place of its value. The expectation is the point where the beam balances.

[^beam]: ![beam]
  Two weights at $10$ and at $90$. If they are equal, the beam balances at $50$. With $\frac1{10}$ and $\frac9{10}$ it balances at $82$.

:::pause
Show that $m = E(X)$ is the only number for which $\sum_\omega (X(\omega) - m)\,P(\omega) = 0$. Why does this say "balance"? And why can the balance point never lie to the right of all values, nor to the left of all?
+++
Since the weights have the sum $1$, the sum is $E(X) - m$, and this is $0$ only for $m = E(X)$. The number $X(\omega) - m$ is the lever arm, and the weight pulls down on its side. The pulls to the right and to the left cancel.

If $m$ were larger than all values, all lever arms would point to the left, and nothing could hold against them. The same goes for a number below all values.
:::

## Is every average of this kind?

Suppose an institute publishes averages and keeps its weights secret. But it lets you use its machine: you type in one number for each outcome, and the machine shows the average.

:::pause
What do you type in to learn the weight of the first outcome?
+++
A $1$ for the first outcome and a $0$ for all others. All terms but one vanish, and the machine shows you the weight itself. Then ask in the same way about the second outcome.
:::

So weights cannot be kept secret from anybody who may ask. But perhaps there are no weights in the machine at all. People average in many ways. Some take the middle one of all values in order, the *median*. Some take the point half way between the smallest and the largest value. Do these belong to some weights as well?

Let us not open the machine, but say what we want from an average. Take the outcomes $\Omega$ as given, a finite set that is not empty. An averaging rule $L$ gives a number $L(X)$ to every function $X$ from $\Omega$ to the real numbers. We ask for three things.

- *It respects sums and multiples:* $L(X + Y) = L(X) + L(Y)$, and $L(cX) = c\,L(X)$. If each bus takes two more children on and later doubles its number, the average should follow.
- *It respects order:* if no value of $X$ is negative, then $L(X)$ is not negative.
- *It is right about constants:* if $X$ is $1$ for all outcomes, then $L(X) = 1$.

Every expectation does all this. How many other rules are there? It seems hopeless to find out, for there are endlessly many functions $X$. So we ask the rule [only what we asked the machine][^basis].

[^basis]: *A linear map is known if one knows it on a basis.* The functions $1_{\{\omega\}}$ are a basis of the space of all functions on $\Omega$. See [what a linear map may do on a basis](/read/dev.lin.bases.maps.any-values). Here the two other wishes say which values are allowed.

:::pause
For an outcome $\omega$ let $1_{\{\omega\}}$ be the function that is $1$ at $\omega$ and $0$ elsewhere. Write any function $X$ with the help of these. What does $L(X)$ have to be? Where do you use the second wish, and where the third one?
+++
$X = \sum_\omega X(\omega)\,1_{\{\omega\}}$, for at each outcome exactly one term is left. By the first wish
$$L(X) = \sum_\omega X(\omega)\,L(1_{\{\omega\}}) .$$
So $L$ is the sum of the values times the numbers $P(\omega) = L(1_{\{\omega\}})$. By the second wish these numbers are not negative. And the sum of all functions $1_{\{\omega\}}$ is the constant $1$. So by the third wish the numbers $P(\omega)$ have the sum $1$. They are weights, and $L$ is the expectation that belongs to them.
:::

:::atom prob.chance.functional | An averaging rule is a choice of weights
Let $\Omega$ be a finite set that is not empty, and let $L$ give a real number to each function from $\Omega$ to the real numbers. Suppose that $L$ is linear, that $L(X) \ge 0$ whenever $X \ge 0$, and that $L$ gives $1$ to the constant function $1$.

Then there is exactly one probability on $\Omega$ for which $L$ is the expectation. Its weights are $P(\omega) = L(1_{\{\omega\}})$.
:::

So about every average with these three properties you may ask: *whose average is it, which weights?* There always is an answer, and only one.

:::pause
Take three outcomes, and let $L$ be the median. Ask it about $(1, 0, 0)$, $(0, 1, 0)$ and $(0, 0, 1)$. Which wish does it not fulfil?
+++
The median is $0$ each time. But the sum of the three functions is $(1, 1, 1)$, with the median $1$. So the median does not respect sums, and no weights belong to it. This does not make it a bad number. It answers another question.
:::

[Rules of this kind also exist where there are infinitely many outcomes][^riesz], and then it is not at all clear what the weights should be.

[^riesz]: For continuous functions on the interval from $0$ to $1$ a theorem of Riesz says that each such rule comes from a measure. The proof above breaks down there, because the function that is $1$ at one point and $0$ elsewhere is not continuous. So the rule cannot be asked about it.

::drills weights

## How much larger is the view from inside?

The children say $82$ and the company says $50$. Is it always the children who report more? And by how much?

Let $N(\omega)$ be the number of children on the bus $\omega$. If the company counts all buses alike and every child is asked once, the bus $\omega$ gets a weight in proportion to $N(\omega)$. But the company may also give other weights $P(\omega)$ to the buses, as long as $E(N) > 0$. Then the answer of each child has to count with the weight $P(\omega)$ of their bus. So in both cases the bus $\omega$ gets a weight in proportion to $N(\omega)\,P(\omega)$. These products have the sum $E(N)$. So, if the children report, all those on the bus $\omega$ together have the weight

$$P'(\omega) = \frac{N(\omega)\,P(\omega)}{E(N)} .$$

:::pause
Calculate the average $E'(N)$ with these weights. Then subtract the old average, and multiply the difference by $E(N)$. Do you recognise what you get?
+++
$$E'(N) = \sum_\omega N(\omega)\,\frac{N(\omega)\,P(\omega)}{E(N)} = \frac{E(N^2)}{E(N)} .$$
The difference to $E(N)$, times $E(N)$, is $E(N^2) - E(N)^2$. With $m = E(N)$ this is
$$E(N^2) - 2m\,E(N) + m^2 = E\bigl((N - m)^2\bigr) .$$
It is the average square of the distance from the average.
:::

This number is called the *variance* of $N$. It tells how much the buses differ. As an average of squares it is never negative, and it is $0$ only if $N$ equals $m$ wherever there is weight.

:::atom prob.chance.asking-inside | The average seen from inside
Let $N \ge 0$ be a random variable on a finite probability space with $E(N) > 0$, and give each outcome the new weight $P'(\omega) = \frac{N(\omega)\,P(\omega)}{E(N)}$. Then
$$E'(N) = E(N) + \frac{\operatorname{Var}(N)}{E(N)} .$$
So the new average is at least the old one. The two are equal only if $N$ has the same value at all outcomes with positive weight.
:::

For the buses the variance is $\frac{40^2 + 40^2}{2} = 1600$, and $50 + \frac{1600}{50} = 82$. One can also read it backwards, as a detective would.

:::pause
Another company has two buses. It reports $45$ children in a bus on average, counting both buses alike. Its children, all asked, give the average $50$. How many were on each bus?
+++
The variance is $45 \cdot (50 - 45) = 225$. Two buses that are counted alike are equally far from their average, and the square of this distance is the variance. So the distance is $15$, and the buses carried $30$ and $60$ children. Indeed $\frac{30 \cdot 30 + 60 \cdot 60}{90} = 50$.
:::

*Neither report mentions a single bus, and together they give both away.* With more than two buses they need not tell each number: $1, 1, 4$ and $0, 3, 3$ both give the averages $2$ and $3$. But they still tell the variance, which says how unequal the buses are.

Try it with three buses of your own.

::live prob-chance/own-buses

:::pause
Now the company is gone. It counted all its buses alike, and you can ask every child once. How can you find out the company's average from the answers?
+++
Each child on a bus with $n$ children gets the weight $\frac1n$. Then every bus that carries somebody counts once in all. So do not average the answers, but the numbers $\frac1n$:
$$\frac{10 \cdot \frac1{10} + 90 \cdot \frac1{90}}{100} = \frac2{100} = \frac1{50} .$$
This is one divided by the company's average. The same holds for other weights $P$, if all children on the bus $\omega$ together count with the weight $P'(\omega)$ from above, so each of them with $\frac{P(\omega)}{E(N)}$. If $N > 0$, then $E'\bigl(\frac1N\bigr) = \sum_\omega \frac1{N(\omega)} \cdot \frac{N(\omega)\,P(\omega)}{E(N)} = \frac1{E(N)}$.

But a child cannot tell you about a bus that was empty. If there were such buses, their number is lost.
:::

## You are always inside

The children's average is not a trick with buses. Whoever asks every member of every group weighs the groups by size. (Somebody who belongs to two groups answers twice, once for each.) It has got the name *size bias*, and it is everywhere.

*Seminars.* A university can say that its classes are small on average, while most of its students sit in crowded ones. Both can be true at once.

*Waiting.* A tram comes after $5$ minutes, then after $15$, then after $5$, and so on. The average gap is $10$ minutes. The timetable repeats itself every $20$ minutes. You come to the stop in one of the $20$ minutes of such a period, and all of them are equally likely. You fall into a long gap three times as often as into a short one. So the average gap that people find themselves in is $\frac14 \cdot 5 + \frac34 \cdot 15 = 12.5$ minutes. *It is not that trams hate you.* Long gaps catch more people.

*Friends.* Do your friends have more friends than you? People with many friends are on many lists of friends, so they are counted often. What exactly follows from this, and what does not, is the first problem below.

So the next time you hear an average, ask: *whose average is it?* Who was asked, and who could not be asked, because nobody was on their bus?

::drills inside

:::write whole-proof proof | Averages and weights
Let $\Omega$ be a finite set that is not empty. Let $L$ be a linear map from the real functions on $\Omega$ to the real numbers, with $L(X) \ge 0$ whenever $X \ge 0$, and with the value $1$ at the constant function $1$. Show without looking back that there is exactly one probability on $\Omega$ whose expectation is $L$.
+++ hint
What would the weight of the outcome $\omega$ have to be?
+++
*At most one.* If $L$ is the expectation for the weights $P(\omega)$, then $L(1_{\{\omega\}}) = P(\omega)$. So the weights are known from $L$.

*There is one.* Put $P(\omega) = L(1_{\{\omega\}})$. Since $1_{\{\omega\}} \ge 0$, we have $P(\omega) \ge 0$. The sum of all $1_{\{\omega\}}$ is the constant $1$, so $\sum_\omega P(\omega) = L(1) = 1$. For any $X$ we have $X = \sum_\omega X(\omega)1_{\{\omega\}}$. As $L$ is linear, $L(X) = \sum_\omega X(\omega)P(\omega)$, and this is the expectation of $X$.
:::

:::recall guess
Neither of them made a mistake. There are two choices of weights on the same two buses, and the word "average" hides which one is meant. You wrote:
:::

Here we have only looked at finitely many outcomes. If there are infinitely many that one can put in a list, an average becomes an endless sum, which need not have a value, and [infinitely many fair bets can then add up to a sure win](/read/dev.prob.chance.tail-sum.double-until-you-win). And the first of our three wishes, that averages of sums are sums of averages, was half a line here. [It will turn out to be the strongest tool of all.](/read/dev.prob.independence.only-sums.ten-million-hats)

An average need not be of numbers. If one puts weights on points of the plane, one gets their centre, and [all centres together fill the smallest convex set around the points](/read/dev.geo.between.hull.the-dog-is-home).

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- An average belongs to weights. If two honest people report different averages, write both as sums over the same outcomes and compare the weights.
- A rule that respects sums, multiples, order and constants on a finite set is an average with weights. Ask it about one outcome at a time, and it tells you the weights.
- Let all groups be counted alike, and let not all be empty. If every member answers once for each of their groups, large groups answer more often. The average grows by the variance divided by the old average, and it stays the same only if all groups are equally large.
- The two averages together tell how unequal the groups are. If there are only two groups, counted alike, they tell both sizes.
:::

## Problems

::problem x.prob.chance.friends

:::write clock-and-milestones proof | The clock and the milestones
A car drives for a while with changing speed: for the time $t_1 > 0$ with the speed $v_1 > 0$, then for the time $t_2 > 0$ with the speed $v_2 > 0$, and so on up to $t_n$ and $v_n$.

(a) One passenger looks at a moment of the drive, chosen uniformly from its whole duration. Another one looks at a point chosen uniformly from the whole way that the car has driven. (A road that is driven twice counts twice.) Each notes the speed there. Which weights do the two give to the $n$ stretches?

(b) Show that the average of the second passenger is at least that of the first one. When are the two equal?

(c) You drive to the sea at $30$ kilometres per hour, and back the same way at $90$. What does the clock say about your average speed, and what do the milestones say?

(d) Somebody knows only the speeds $v_i$ and the weights that the second passenger gives to them. How can they find the average by the clock?
+++ hint
(a) How long is each stretch in kilometres?
+++
(a) Let $T = t_1 + \dots + t_n$. The first passenger gives the stretch $i$ the weight $P(i) = \frac{t_i}T$. The stretch is $v_it_i$ kilometres long. So the second one gives it the weight $P'(i) = \frac{v_it_i}{v_1t_1 + \dots + v_nt_n}$.

(b) With $N(i) = v_i$ we have $E(N) = \frac{v_1t_1 + \dots + v_nt_n}T$, and $P'(i) = \frac{N(i)P(i)}{E(N)}$. So the milestones are the children and the moments are the company. The average grows by $\frac{\operatorname{Var}(N)}{E(N)}$, and the two are equal only if all speeds are equal, because every weight $\frac{t_i}T$ is positive.

(c) Going takes three times as long as coming back. So the clock says $\frac34 \cdot 30 + \frac14 \cdot 90 = 45$. The milestones say $\frac{30 + 90}2 = 60$. If you want to know when you will arrive, ask the clock.

(d) Average the numbers $\frac1{v_i}$ with the weights $P'(i)$ and take one divided by the result. For $E'\bigl(\frac1N\bigr) = \frac1{E(N)}$. In (c) the average is $\frac12\left(\frac1{30} + \frac1{90}\right) = \frac1{45}$, and this gives $45$. *One divided by the average of the numbers $\frac1v$ is called the harmonic mean of the numbers $v$. Here it is an ordinary average, seen from the other side.* (A few speeds noted on the way would only give an estimate.)
:::
