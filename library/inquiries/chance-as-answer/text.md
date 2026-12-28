title: Seventy per cent
question: When is a chance a good answer?
design: chance-as-answer
needs: chances and means of random numbers, logarithms and the function e to the x, derivatives and functions that bend upwards, vectors with d coordinates and their products
colour: #24557a
form: chapters

# It did not rain
@ Can a chance be wrong?

"Tomorrow it will rain with a chance of $70\%$", said the forecast. It stayed dry. Was the forecast wrong?

Nobody can say so. It would not have been wrong if it had rained either. A chance of $70\%$ allows both. So it seems that a forecaster who speaks only of chances can never be caught, whatever happens.

:::try caught
Think of a way to catch a bad forecaster all the same.
+++ A hint
One day is not enough. What should happen on all the days with the same forecast?
+++ Ours
Collect all days for which the forecast was $70\%$. If there are many of them, it should have rained on about seven out of ten. If it rained on only four out of ten, the number $70\%$ does not mean what it says.
:::

We call a forecaster *calibrated* on a stretch of days if it rained on exactly the share $q$ of the days with the forecast $q$, for each number $q$ that was used. In real life one asks for this only roughly.

In a certain valley it rains on three days of ten, and nobody has ever found a rule. Now three forecasters have come. In the picture each day has a column with its forecast, and the days with rain are dark.

:::piece days
:::

*Look at each of the three.* Below the days you see, for each number that the forecaster used, on what share of those days it rained.

:::try lazy
Which of the three is calibrated? Which one would you like to have in your village?
+++ Ours
The first one always says $30\%$, and this is exactly right on average. Such a forecaster is perfectly calibrated and tells you nothing that you did not know.

The second says $10\%$ or $80\%$, and both numbers keep their promise. This is the one to have.

The third speaks boldly, $0\%$ or $100\%$, and is right on most days. But on some days on which rain was excluded it rained, and on some days on which it was certain it stayed dry. No number keeps its promise.
:::

So there are two virtues. The numbers should mean what they say, and they should say something. A forecast that is always the same is honest and empty. A forecast that is always $0$ or $1$ says as much as one can say and may be worthless. How should one weigh the two against each other?

And there is a second question, a little unpleasant. A calibrated forecaster has kept a promise about *shares*. Does it follow that this person knows something about the weather?

:::answer 0
A first answer, however rough. **When is a chance a good answer?** Someone has told you a chance, and then the thing happened or it did not. What would you ask to see before you trust the next one?
:::

# An honest price
@ How does one pay a forecaster?

Suppose you pay the forecaster after each day, by how good the forecast was. Then a clever forecaster will not say what he or she believes. He or she will say what pays best. So the price must be made in such a way that it pays to be honest.

Write $x = 1$ if it rains and $x = 0$ if not. The forecast is $q$. An obvious idea is to charge the distance $|x - q|$.

:::try distance
A forecaster believes that it will rain with the chance $p = 0.7$. Which $q$ makes the charge $|x - q|$ smallest on average?
+++ A hint
Compute the mean of the charge. It is a linear function of $q$.
+++ Ours
The mean is $p(1 - q) + (1-p)q = p + (1 - 2p)q$. For $p = 0.7$ this is $0.7 - 0.4q$, and it is smallest for $q = 1$. So the forecaster says "certainly" and believes it no more than you do.

If this charge is used, everybody who believes in more than a half says $1$ and everybody who believes in less says $0$. All the fine differences are lost.
:::

:::try square
Now charge the square $(x - q)^2$. Which $q$ is the best for somebody who believes in $p$? What does he or she still pay on average?
+++ Ours
The mean is $p(1-q)^2 + (1-p)q^2 = q^2 - 2pq + p = (q - p)^2 + p(1-p)$. It is smallest for $q = p$ and only there. *Here it pays to say what one believes.* What remains is $p(1-p)$, and this is the price of the uncertainty itself. It is largest for $p = \frac12$.
:::

Glenn Brier proposed this measure for weather forecasts in 1950. Is it the only honest one? It is not. The logarithm works too: charge $-\ln q$ if it rains and $-\ln(1-q)$ if it does not.

:::piece pay
:::

*Choose a way to charge, choose what you believe, and look for the forecast that costs you least.* The curve shows what you pay on average for each forecast.

There is a picture in which one sees all honest ways at once. For this it is easier to speak of a payment than of a charge. Let $S(q, x)$ be the payment. If the forecaster believes in $p$, the mean payment for the forecast $q$ is $p\,S(q, 1) + (1-p)\,S(q, 0)$. As a function of $p$ this is a *straight line*, one line for each forecast $q$. So a forecaster who chooses $q$ chooses one of these lines.

:::law Honest payments are tangents
Let $G$ be a differentiable function on the interval from $0$ to $1$ that bends upwards, so that each tangent touches the graph at one point only and lies below it elsewhere. Pay
$$S(q, x) = G(q) + G'(q)(x - q) .$$
Then for each belief $p$ the forecast $q = p$ is the only best one. And every honest way of paying comes from one function that lies above all its lines: if $q = p$ is always the only best one, then the best mean payments $G(p)$ form a graph that is touched by the line of $p$ at $p$ only.
:::

:::try tangents
Prove it. Which $G$ belongs to the square?
+++ A hint
What is the mean payment for the forecast $q$ in the belief $p$, geometrically?
+++ Ours
The mean of $x$ is $p$, so the mean payment is $G(q) + G'(q)(p - q)$. This is the height at the place $p$ of the tangent that touches at $q$. It is at most $G(p)$, and it is $G(p)$ only for $q = p$.

Conversely, let some honest payment be given, and let $\ell_q(p)$ be the mean payment for the forecast $q$ in the belief $p$. Each $\ell_q$ is a straight line. Honesty says that $\ell_q(p) < \ell_p(p)$ for $q \ne p$. So with $G(p) = \ell_p(p)$ the line $\ell_q$ meets the graph of $G$ at $q$ and lies below it at all other places.

For the square the payment is $-(x - q)^2$, and $G(p) = -p(1-p)$, a parabola.
:::

Why should one prefer one of these functions to another? One can ask what the forecast is used for.

:::try umbrella
Many people read the forecast $q$. For each of them an umbrella costs a certain trouble $c$ between $0$ and $1$, and to get wet costs $1$. Everybody takes the umbrella if $q > c$. The troubles $c$ are spread evenly between $0$ and $1$. How much do the people suffer on average, if it rains, and if it does not?
+++ A hint
Those with $c < q$ pay $c$, whatever the weather is. The others pay $1$ if it rains.
+++ Ours
The first group suffers $\int_0^q c\,dc = \frac{q^2}2$. The others are the share $1 - q$, and they suffer $1 - q$ if it rains and nothing if it does not. In total that is $\frac{q^2}2$ on a dry day and $\frac{q^2}2 + 1 - q = \frac12(1-q)^2 + \frac12$ on a wet one. In both cases it is
$$\tfrac12(x - q)^2 + \tfrac12x .$$
The second part does not depend on the forecast. *So the square measures how much a village with many kinds of people suffers from its forecaster.* If the troubles were spread in another way, one would get another honest measure.
:::

Now we can weigh the two virtues of a forecaster against each other, to mean what one says and to say something. Take $n$ days. On $n_q$ of them the forecast was $q$, and among these it rained on the share $r_q$.

:::try murphy
Show that the sum of all charges $(x - q)^2$ is
$$\sum_q n_q\,(q - r_q)^2 + \sum_q n_q\,r_q(1 - r_q) .$$
What does each part measure? What happens to the second part if a forecaster splits the days with one forecast into two groups?
+++ A hint
Look at the days with one fixed forecast $q$. It is the calculation for the honest forecast once more.
+++ Ours
Among the $n_q$ days with the forecast $q$ the average charge is $r_q(1-q)^2 + (1 - r_q)q^2 = (q - r_q)^2 + r_q(1 - r_q)$. Multiply by $n_q$ and add up.

The first part is $0$ exactly for a calibrated forecaster. The second is what remains of the uncertainty within the groups. It is $0$ only if in each group it always rains or never.

The function $r(1-r)$ bends downwards. If a group with the share $r$ is split into two parts with the shares $r'$ and $r''$, then $r$ is their average, with weights that fit, and the average of $r'(1-r')$ and $r''(1-r'')$ is at most $r(1-r)$. It is smaller if $r' \neq r''$. So it pays to tell the days apart, if there is something to tell.
:::

# What a sign is worth
@ How does a chance change when one learns something?

One person in a thousand has a certain illness. There is a test. It finds $90\%$ of those who are ill, and it gives a false alarm in $5\%$ of those who are healthy. Your test has come out positive.

:::try alarm
How large is the chance that you are ill?
+++ A hint
Imagine a town with $100\,000$ people who all take the test. Count.
+++ Ours
In the town $100$ people are ill, and $90$ of them get an alarm. Of the $99\,900$ healthy ones $4995$ get an alarm. So there are $5085$ alarms, and $90$ of them are true. That is less than $2\%$.

The test is not bad. It has made the illness almost eighteen times as likely as before. But before it was very unlikely.
:::

:::piece crowd
:::

*Each dot is a person.* Change how common the illness is and how good the test is.

There is a way of writing chances for which such calculations become very easy. In the place of the chance $p$ take the *odds* $\frac p{1-p}$, the quotient of the chance for and the chance against. A chance of $\frac12$ has the odds $1$, a chance of $0.8$ has the odds $4$, and one in a thousand has the odds $\frac1{999}$.

:::law Odds are multiplied
Something is true with a chance that is neither $0$ nor $1$. A sign is seen. If the sign has the chance $a$ when the thing is true, and the chance $b > 0$ when it is not, then the sign multiplies the odds by $\frac ab$.
:::

:::try odds
Prove it, and do the test again with it. What does a *negative* test do to the odds?
+++ Ours
Before the sign the odds are $\frac p{1-p}$. The chance that the thing is true and the sign is seen is $pa$, and that it is not true and the sign is seen is $(1-p)b$. After the sign only these cases remain, and their quotient is $\frac p{1-p}\cdot\frac ab$.

A positive test has the factor $\frac{0.9}{0.05} = 18$. So the odds are $\frac{18}{999}$, about $1 : 55$. A negative one has the factor $\frac{0.1}{0.95}$, a little more than $\frac1{10}$. A person with a negative test is ill with odds of about $1 : 9500$.
:::

*The factor belongs to the sign and the odds before belong to the town.* One laboratory can find the factor once and for all. The odds before are different in each town, and nobody should print the final chance on the package.

If there are several signs that are independent in both cases, in the ill and in the healthy, their factors are multiplied. It is still more convenient to take logarithms. Then the signs are *added*, like weights on a scale.

:::try again
The same person repeats the test and it is positive again. May one multiply by $18$ once more?
+++ A hint
Why does the test give a false alarm?
+++ Ours
Only if the false alarms are a matter of pure chance, each time anew. Then the odds are $\frac{324}{999}$, so the chance is about $\frac14$. But perhaps the test reacts to something harmless in the blood of $5\%$ of the people. Then it gives the same false alarm again, and the second test says nothing at all: its factor is $1$. The rule is right in both cases. What changes is the chance of the second sign *after the first one has been seen*.
:::

Often the sign is a number. A doctor measures $x$, and the healthy and the ill have different laws for it, with the densities $f_0(x)$ and $f_1(x)$. Then the factor is $\frac{f_1(x)}{f_0(x)}$.

:::try bells
The values of the healthy are normal with the mean $m_0$, those of the ill are normal with the mean $m_1$, and both have the variance $1$. How do the logarithmic odds depend on $x$? And if the variances are different?
+++ A hint
The density is a constant times $e^{-(x - m)^2/2}$.
+++ Ours
The logarithm of the factor is $\frac{(x - m_0)^2}2 - \frac{(x - m_1)^2}2 = (m_1 - m_0)\,x + \frac{m_0^2 - m_1^2}2$. The squares of $x$ cancel. So the logarithmic odds are $a + bx$, a *straight line*, with the slope $b = m_1 - m_0$.

If the variances are different, the squares do not cancel, and one gets a parabola. Then both very small and very large values can be bad signs.
:::

So the chance itself is
$$s(a + bx) \qquad\text{with}\qquad s(t) = \frac1{1 + e^{-t}} ,$$
for this is the function that turns logarithmic odds into chances. It is a curve that climbs from $0$ to $1$, steep in the middle and flat at both ends. Nobody had to invent it for this purpose. It appears by itself when two bells of the same width are compared.

:::answer 1
**When is a chance a good answer?** You have now a measure for forecasts and a rule for learning. Of the odds after a sign, which part belongs to the sign, and which part had to be known before?
:::

# Half of them are ill
@ Can a sample with the wrong shares tell the truth?

An illness strikes one person in ten thousand. Does it have to do with a certain dust that some people breathe at work? If one wanted to follow people until about a hundred fall ill, one would need a million of them.

There is a cheaper way. Take the hundred patients that the hospitals know, and a hundred healthy people, and ask all of them about the dust. Suppose that the answers are

$$\begin{array}{r|cc} & \text{dust} & \text{no dust}\\ \hline \text{ill} & 60 & 40\\ \text{healthy} & 20 & 80 \end{array}$$

(The numbers are invented.) In this group half of the people are ill. Among those with the dust $60$ of $80$ are ill, that is $75\%$. This is nonsense as a chance. In truth hardly anybody is ill, with or without the dust.

*Is there anything in this table that is true outside the study?*

:::try survive
Write $A, B$ for the true numbers of ill people with and without the dust in the whole country, and $C, D$ for the healthy ones. All four are positive. The study has chosen a certain share of the ill, and another, much smaller share of the healthy, without looking at the dust. Which quotients of the four numbers can one read off from the study?
+++ A hint
The table of the study is about $sA, sB$ in the first row and $tC, tD$ in the second. Nobody knows $s$ and $t$. How can one get rid of them?
+++ Ours
Within each row the unknown share cancels: $\frac AB$ is about $\frac{60}{40}$, and $\frac CD$ is about $\frac{20}{80}$. So one also knows
$$\frac{AD}{BC} \approx \frac{60\cdot80}{40\cdot20} = 6 .$$
This is the quotient of the odds $\frac AC$ of being ill with the dust and the odds $\frac BD$ without it. *The odds themselves are out of reach, and their quotient is not.*

In logarithms: the choice adds the same number $\ln\frac st$ to the logarithmic odds of everybody. Differences remain.
:::

:::piece study
:::

*The country is on the left, the study on the right.* Change the shares that enter the study. Which of the numbers below moves, and which one stands still?

:::try rare
The quotient of the *chances*, $\frac{A}{A + C} : \frac{B}{B + D}$, is what one would really like to know: how many times more likely the dust makes the illness. In the study it is $\frac{0.75}{0.33} = 2.25$, which is wrong. Why is the $6$ nearly right for it, if the illness is rare?
+++ Ours
The quotient of the odds is the quotient of the chances multiplied by $\frac{1 - p_0}{1 - p_1}$, where $p_1$ and $p_0$ are the chances with and without the dust. If both are tiny, this factor is nearly $1$. For a common illness it is not. If $p_1 = 0.9$ and $p_0 = 0.6$, the chances have the quotient $1.5$ and the odds the quotient $6$. Whoever reads "the odds are six times as large" as "six times as likely" is badly mistaken there.
:::

The quotients $\frac AB$ and $\frac CD$ survive this study too. But another study chooses the other way round, so many people with the dust and so many without, and there both are lost. Is there another number that survives both kinds of study, perhaps a better one? There is none, apart from what one can calculate from $\frac{AD}{BC}$.

:::try only
A rule assigns a number to each table with four positive entries. It does not change if a row is multiplied by a positive number, and it does not change if a column is multiplied by a positive number. Show that it depends only on $\frac{AD}{BC}$.
+++ A hint
Bring every table to a form in which three of the entries are $1$.
+++ Ours
Divide the first row by $B$ and the second by $D$. Now the second column is $1, 1$, and the first one is $\frac AB, \frac CD$. Multiply the first column by $\frac DC$. The table is now
$$\begin{array}{cc}\frac{AD}{BC} & 1\\ 1 & 1\end{array}$$
and the rule gives the same number for it as for the first table. So the number depends on $\frac{AD}{BC}$ only.
:::

This has a surprising side. The rule may also not depend on the columns. So one gets the same number if one chooses people *by the dust* and waits who falls ill, and if one chooses them *by the illness* and asks about the dust. The one looks into the future and the other into the past, and they agree on this one number.

Richard Doll and Austin Bradford Hill published a large study of this kind in 1950, on smoking and cancer of the lung. Its message was confirmed later by studies that followed people into the future.

## What it does not say

The calculation needs one thing: the study must choose by illness only. If patients who breathed the dust are asked twice as often as other patients, for instance because they come to a special clinic, then the $6$ is really a $3$. No table shows this.

And even a true quotient does not say *why*. Perhaps the dust does no harm, and those who breathe it smoke more. Here are real numbers, from two treatments for kidney stones. They show how badly this can go.

$$\begin{array}{r|cc} & \text{A} & \text{B}\\ \hline \text{small stones} & 81 \text{ of } 87 & 234 \text{ of } 270\\ \text{large stones} & 192 \text{ of } 263 & 55 \text{ of } 80 \end{array}$$

(The first number counts the successes.)

:::try stones
Which treatment had more success with small stones, and which one with large stones? Which one had more success altogether? Which one would you take?
+++ Ours
Small: $93\%$ for A and $87\%$ for B. Large: $73\%$ for A and $69\%$ for B. So A is ahead both times. Altogether A has $273$ of $350$, that is $78\%$, and B has $289$ of $350$, that is $83\%$. So B is ahead!

The hard cases, the large stones, were mostly given to A. The totals compare the patients and not only the treatments. If the size of the stone is all that matters for the choice, take A, whatever your stone is. But the table alone cannot tell whether there is a third thing that was not written down.
:::

One would like to think that such trouble comes only from an unfair division. For the quotient of odds this is not so.

:::try collapse
In a town there are as many old people as young ones, and in both groups exactly half breathe the dust. Among the old the chance to fall ill is $0.9$ with the dust and $0.5$ without it. Among the young it is $0.5$ with it and $0.1$ without it. Compute the quotient of the odds for the old, for the young, and for the whole town.
+++ Ours
For the old $\frac{0.9/0.1}{0.5/0.5} = 9$. For the young $\frac{0.5/0.5}{0.1/0.9} = 9$. For the town the chances are $0.7$ and $0.3$, and the quotient is $\frac{0.7/0.3}{0.3/0.7} = \frac{49}9 = 5.4$.

Nobody was treated unfairly, and for everybody the dust multiplies the odds by $9$. For the town as a whole it multiplies them by $5.4$. Neither number is wrong. *The quotient of odds depends on what else one takes into account*, and so two honest studies can find different numbers.
:::

# Too clear a case
@ What if the data leave no doubt?

Now we go the other way. We do not know the chances, and want to learn them from answers yes and no. Some pupils have learnt for different numbers of hours, and passed an exam or not. We suppose that somebody who has learnt for $x$ hours passes with the chance $s(a + bx)$, independently of the others, and look for the $a$ and $b$ for which the answers that we have seen are most likely.

:::piece curve
:::

*Press a pupil to change the result.* Then look for the best curve with the two sliders, or let it climb by itself. At the beginning the pupils with one to four hours failed, and those with five to eight passed.

:::try steeper
What happens with the pupils as they are at the beginning? One program reports the slope $b = 47$ and another one $b = 212$. Which of them is right?
+++ A hint
Fix the middle of the curve at $4.5$ hours and make it steeper.
+++ Ours
Neither. With the middle at $4.5$ hours, $a = -4.5\,b$. All who passed have $a + bx > 0$, and all who failed have $a + bx < 0$. If one makes $b$ larger, each of them gets a larger chance for just the result that he or she had. So every curve of this kind can be improved, and all other curves too, as we shall see. The chance of the results comes as near to $1$ as one likes and never reaches it. *There is no best curve.* The two programs only stopped at different times.
:::

It is an odd situation. The data could not be clearer, and just for this reason the question has no answer. With one pupil more who failed after six hours there is a best curve at once. A doubt was missing.

:::law When there is a best curve
Let the places $x_1, \dots, x_n$ not all be the same. There are $a$ and $b$ for which the observed answers have the greatest chance, exactly if there are no numbers $u, v$, not both $0$, with
$$u + vx_i \ge 0 \text{ if the answer is yes}, \qquad u + vx_i \le 0 \text{ if the answer is no.}$$
:::

In other words: there must be no cut with all the yes on one side and all the no on the other, where one may put answers of both kinds exactly on the cut. (If all answers are the same, one can put the cut outside.)

:::try nobest
Prove one half: if there are such $u$ and $v$, then there is no best curve.
+++ A hint
Take any $a$ and $b$, and go from there in the direction $(u, v)$. What happens to the chance of each single answer?
+++ Ours
The chance of a yes at $x_i$ is $s(a + bx_i)$. If one replaces $(a, b)$ by $(a + u, b + v)$, the number in the bracket becomes larger by $u + vx_i \ge 0$, so the chance does not fall. For a no the chance is $1 - s(a + bx_i)$, and the bracket does not grow, so again it does not fall. As the places are not all the same and $u, v$ are not both $0$, some $u + vx_i$ is not $0$, and there the chance grows. So no pair $(a, b)$ is the best.
:::

The other half will come by itself in a moment, together with much more. Here is first what one knows about a best curve, if there is one.

:::try balance
Let $a, b$ be the best. Show that the sum of all predicted chances $s(a + bx_i)$ is equal to the number of yes. What is the second equation?
+++ A hint
The logarithm of the chance of all answers is a sum. What is the derivative of $\ln s(t)$, and of $\ln(1 - s(t))$?
+++ Ours
As $s' = s(1-s)$, the two derivatives are $1 - s(t)$ and $-s(t)$. Both can be written as $y - s(t)$, where $y$ is $1$ for yes and $0$ for no. So the derivative with respect to $a$ is $\sum(y_i - s(a + bx_i))$, and with respect to $b$ it is $\sum x_i(y_i - s(a + bx_i))$. At the top both are $0$:
$$\sum s(a + bx_i) = \sum y_i, \qquad \sum x_i\,s(a + bx_i) = \sum x_iy_i .$$
The curve expects as many passes as there were, and also as many hours learnt by those who pass. *So the best curve keeps its promise at least on the whole.*
:::

# One hill
@ What have so many calculations in common?

:::try three
Three small tasks. A coin shows heads $7$ times in $10$ tosses. A telephone rings $3$, $0$, $4$ and $1$ times in four hours, and the number for an hour is $k$ with the chance $e^{-m}\frac{m^k}{k!}$. Three lamps burn for $5$, $1$ and $6$ months, with the density $\frac1me^{-t/m}$. In each case look for the number, the chance of heads or the $m > 0$, for which the observations have the greatest chance (for the lamps, the greatest density).
+++ A hint
Take logarithms and look for the place where the derivative is $0$.
+++ Ours
The coin: $7\ln p + 3\ln(1-p)$ has the derivative $\frac7p - \frac3{1-p}$, which is $0$ for $p = 0.7$. The telephone: $8\ln m - 4m$ up to a constant, so $m = 2$. The lamps: $-3\ln m - \frac{12}m$, so $m = 4$.

Each time the sign of the derivative changes from plus to minus there, so it is the greatest value.
:::

Three different calculations, and three times the same answer. The best number is the one for which the *mean* is what one has seen: $7$ heads of $10$, two calls in an hour, four months. And the best curve for the pupils expected what had been observed. That cannot be an accident.

In all these cases the parameter and the observation meet in one place only, as a product in an exponent. Let there be finitely many possible observations $x$. To each belongs a positive weight $w(x)$ and a *summary* $T(x)$, a point in the space with $d$ dimensions. For each arrow $\beta$ in the same space let the chance of $x$ be
$$\frac{w(x)\,e^{\beta\cdot T(x)}}{Z(\beta)}, \qquad Z(\beta) = \sum_x w(x)\,e^{\beta\cdot T(x)} .$$

:::try fits
Show that the pupils are a case of this. What is $\beta$, and what is the summary of a row of answers?
+++ A hint
For one pupil the chance of the answer $y$ is $\frac{e^{y(a + bx)}}{1 + e^{a + bx}}$, for $y = 0$ and for $y = 1$.
+++ Ours
Multiply over all pupils. The product of the numerators is $e^{a\sum y_i + b\sum x_iy_i}$, and the product of the denominators does not depend on the answers. So $\beta = (a, b)$, the summary of the row of answers is $T(y) = \left(\sum y_i, \sum x_iy_i\right)$, and all weights are $1$. The two equations for the best curve speak just of this summary.
:::

:::law One hill
Let $x_0$ be the observation, and $T_0 = T(x_0)$ its summary.
- An arrow $\beta$ is the best, so that $x_0$ has the greatest chance, exactly if the mean of $T$ for this $\beta$ is $T_0$.
- There is a best $\beta$ exactly if there is no direction $h$ with $h\cdot T(x) \le h\cdot T_0$ for all $x$, and $<$ for at least one $x$.
:::

:::piece tilt
:::

*A die with the weights $e^{\beta x}$.* Its faces are the summaries. The curve is $\ln Z$, and its slope is the mean. Press an average that somebody has observed, and look for the $\beta$ that belongs to it. (Many throws of a die are again a case of the law, with the sum of all points as the summary.)

:::try hill
Prove the first part. Look at the function $f(\beta) = \ln\sum_x w(x)\,e^{\beta\cdot(T(x) - T_0)}$. What has it to do with the chance of $x_0$? Go along a straight line $\beta + th$.
+++ A hint
The chance of $x_0$ is $w(x_0)\,e^{-f(\beta)}$. Compute the first and the second derivative of $f(\beta + th)$ with respect to $t$.
+++ Another hint
The first derivative is a mean. The second is the variance of the same thing.
+++ Ours
The chance of $x_0$ is greatest where $f$ is smallest. Let $U(x) = h\cdot(T(x) - T_0)$. The derivative of $f(\beta + th)$ is
$$\frac{\sum w\,e^{\cdots}\,U}{\sum w\,e^{\cdots}} ,$$
the mean of $U$ for the parameter $\beta + th$. The second derivative is the mean of $U^2$ minus the square of the mean of $U$. This is a variance, so it is never negative.

So along each line $f$ bends upwards or is straight. If the slope is $0$ at $\beta$ in all directions $h$, then $f$ is nowhere smaller. If it is not $0$ in some direction, then $\beta$ is not the best. And the slope is $0$ in all directions exactly if the mean of $T - T_0$ is $0$.
:::

*There is one hill, and no second one on which one could get lost.* Whoever always climbs cannot be on the wrong mountain. It is only possible that the hill has no top.

:::try top
Prove the second part. First let there be such a direction $h$. Then suppose that there is none, and show that $f$ grows beyond every bound far out.
+++ A hint
If there is none, then for each direction $h$ either $h\cdot(T(x) - T_0) = 0$ for all $x$, or it is positive for some $x$.
+++ Another hint
Look first only at directions $h$ of length $1$ in the space $V$ that is spanned by all $T(x) - T_0$. The greatest of the numbers $h\cdot(T(x) - T_0)$ is a continuous function of $h$.
+++ Ours
If there is such an $h$, then each term $w(x)e^{\beta\cdot(T(x) - T_0)}$ becomes smaller or stays the same if one goes from $\beta$ to $\beta + h$, and at least one becomes smaller. So $f(\beta + h) < f(\beta)$, and no $\beta$ is the best.

Let there be none. If all $T(x) = T_0$, then $f$ is constant and every $\beta$ is the best. Otherwise let $V$ be as in the hint. For $h$ in $V$ of length $1$ let $g(h)$ be the greatest of the numbers $h\cdot(T(x) - T_0)$. Not all of them are $0$, since $h$ lies in $V$, and so $g(h) > 0$ by assumption. The arrows of length $1$ in $V$ form a closed and bounded set, and $g$ is continuous. So $g$ has a smallest value $c > 0$. If $w$ is the smallest weight, then $f(th) \ge \ln w + ct$ for all these $h$ and all $t \ge 0$. So $f$ is large far out in $V$, and it has a smallest value in $V$. Directions perpendicular to $V$ do not change $f$, so this is the smallest value of all.
:::

:::try return
Derive the missing half of the law on the best curve. And what does the law say about a die, if one has observed the average $6$?
+++ Ours
A direction is $h = (u, v)$, and $h\cdot T(y) = \sum y_i(u + vx_i)$. Among all rows of answers this is greatest for those with $y_i = 1$ where $u + vx_i > 0$ and $y_i = 0$ where it is negative. So $h\cdot T(y) \le h\cdot T_0$ for all $y$ means just that $u + vx_i \geq 0$ for each observed yes and $\le 0$ for each no. And $<$ holds for some row if not all $u + vx_i$ are $0$, which is so if $(u, v) \ne (0, 0)$ and the places are not all the same. So if there is no cut, there is a best curve.

For the die $6$ is the largest summary. In the direction $h = 1$ all others are smaller, so there is no best $\beta$. One can make the six more and more likely without end. For each average strictly between $1$ and $6$ there is a best one.
:::

The picture behind this: all possible summaries form a cloud of points, and one stretches a skin around it. *A best parameter exists exactly if the observed summary does not lie on the rim.* The clearer a case is, the closer it lies to the rim.

:::answer 2
**When is a chance a good answer?** By now chances have been made from data. What does the best fit always promise, and on which data does it not exist? What do you say to somebody whose data are perfectly clear?
:::

# Who beats whom
@ Has each player a strength?

In chess, tennis or football one meets strong players and weak ones, and the results are never certain. Suppose that each player $i$ has a strength $r_i > 0$, and that $i$ beats $j$ with the chance
$$\frac{r_i}{r_i + r_j} .$$
The odds are then $r_i : r_j$. (There shall be no draws.) Somebody gives you the results of many games. What are the strengths?

Ernst Zermelo, better known for his work on sets, asked this about chess tournaments in 1928. Bradley and Terry came to the same rule in 1952, and as far as one can see they did not know of him.

:::piece chess
:::

*Each arrow is a game and points from the winner to the loser.* Press an arrow to turn it. Below you see the strengths for which the results have the greatest chance, if there are such strengths.

:::try beaten
Some results have no best strengths. When does that happen? Look for the rule before you read on.
+++ A hint
What happens to somebody who has lost no game?
+++ Another hint
The same happens to a whole group.
+++ Ours
If somebody has lost no game and won at least one, then a greater strength for this player makes the results more likely, without end. It is the same for a group. If a group has never lost against the others and has won at least once against them, multiply all strengths in the group by the same number greater than $1$. The games within the group keep their chances, and those against the others become more likely.
:::

:::law When strengths exist
There are strengths for which the observed results have the greatest chance, exactly if there is no group of players which has won against the others at least once and never lost against them.
:::

:::try zermelo
Prove it with the law of the one hill.
+++ A hint
Write $r_i = e^{\beta_i}$. If $i$ beats $j$, the numerator is $e^{\beta_i}$. What is the summary of all results?
+++ Another hint
If there is a bad direction $h$, look at the players with the largest $h_i$, or at all players with $h_i$ above a certain height.
+++ Ours
The product of the numerators is $e^{\sum_i \beta_iW_i}$, where $W_i$ is the number of wins of the player $i$, and the denominators do not depend on the results. So the summary is the list of the wins. For a direction $h$ each game between $i$ and $j$ contributes $h_i$ or $h_j$ to $h\cdot W$. This is greatest for the observed results exactly if in each game the winner had an $h$ at least as large as the loser, and other results give less exactly if some game was played between players with different $h$.

If there is a group as in the law, take $h_i = 1$ in the group and $0$ outside. This is a bad direction. Conversely, let $h$ be a bad direction, and let $i$ have won against $j$ with $h_i > h_j$. Take as the group all players $k$ with $h_k \ge h_i$. It has won against the others at least once. It has never lost against them, since no winner has a smaller $h$ than the loser.
:::

The first part of the law of the hill says what the best strengths do: each player is expected to win exactly as many games as he or she has won.

:::try order
Everybody has played the same number of games against everybody else. Show that the best strengths, if there are any, put the players in the same order as the plain number of wins. What is then the use of all this?
+++ Ours
The expected wins of $i$ are a multiple of $\sum_{j \neq i}\frac{r_i}{r_i + r_j}$. Let $r_i > r_k$. Against each third player $i$ has a larger chance than $k$, and in the games between the two $i$ has more than half. So $i$ has the larger number of expected wins, and that is the number of wins. Players with equal strengths have equally many.

So in a full tournament counting is enough. The strengths are needed when people have *not* all played the same opponents. Then five wins against masters are worth more than ten against beginners, and counting does not see it.
:::

:::try elo
Chess players have a number $R$, and the odds are $10^{(R_i - R_j)/400}$. After each game the winner gets $K(1 - p)$ points and the loser gives as many, where $p$ is the chance that the winner had before the game, and $K$ is a fixed number. What is the chance to win with $200$ points more? And what has this rule to do with the hill?
+++ A hint
$R$ is a multiple of $\ln r$. What is the derivative of $\ln\frac{r_i}{r_i + r_j}$ with respect to $\ln r_i$?
+++ Ours
The odds are $\sqrt{10} = 3.16$, so the chance is $\frac{3.16}{4.16} = 76\%$.

With $\beta_i = \ln r_i$ the chance of the winner is $s(\beta_i - \beta_j)$. The derivative of its logarithm with respect to $\beta_i$ is $1 - p$, and with respect to $\beta_j$ it is $-(1-p)$. So after each game the numbers move a step *uphill*, on the hill that belongs to this one game. Nobody computes the top. As the strengths change with time, a rule that always climbs a little is more useful than a perfect answer about the past.
:::

Arpad Elo's rule has been used for chess players all over the world since the early 1970s. But is there really such a thing as a strength?

:::try cycle
Take three dice with the faces $2, 4, 9$ and $1, 6, 8$ and $3, 5, 7$, each number twice. The larger number wins. How often does the first die beat the second, the second the third, and the third the first? Can one give strengths to them?
+++ A hint
There are $9$ equally likely pairs of different numbers in each case.
+++ Ours
The first beats the second in the pairs with $2, 4, 9$ against $1$, and $9$ against $6$ and $8$: $5$ of $9$. The second beats the third with $6$ against $3$ and $5$, and $8$ against all: $5$ of $9$. The third beats the first with $3, 5, 7$ against $2$, and $5, 7$ against $4$: $5$ of $9$. Each of them is better than the next, in a circle.

With strengths we would need $r_1 > r_2 > r_3 > r_1$.
:::

:::law Strengths and circles
Let $o_{ij} > 0$ be the odds of $i$ against $j$, with $o_{ji} = \frac1{o_{ij}}$, for every two of the players. There are strengths with $o_{ij} = \frac{r_i}{r_j}$ exactly if $o_{ij}\,o_{jk}\,o_{ki} = 1$ for every three players.
:::

:::try circles
Prove it.
+++ Ours
With strengths the product is $\frac{r_i}{r_j}\cdot\frac{r_j}{r_k}\cdot\frac{r_k}{r_i} = 1$. Conversely choose one player, say $1$, and let $r_1 = 1$ and $r_i = o_{i1}$. For two other players $o_{ij}\,o_{j1}\,o_{1i} = 1$, so $o_{ij} = \frac{o_{i1}}{o_{j1}} = \frac{r_i}{r_j}$. If one of the two is the player $1$, it is clear.
:::

So the assumption that everybody has one strength can be tested. If it fails, the computer still gives numbers. It finds the top of a hill, and the best of all false answers.

# The forecaster who knows nothing
@ Can one be right on average without knowing anything?

An uncomfortable question is still waiting for us. Somebody was calibrated for many years. Does this person know something about the weather?

Imagine the worst. The weather is your enemy. It has read all your forecasts, and it does what it wants.

:::try spite
Every morning you announce a number $q$ by a fixed rule from the weather of the past. The weather knows the rule. How can it make sure that you are never calibrated, not even roughly?
+++ A hint
What should it do if you say $70\%$?
+++ Ours
If $q \geq \frac12$, it stays dry. If $q < \frac12$, it rains. Then on the days with forecasts of $\frac12$ and more it never rains, and on the others it always does. Each forecast is wrong by at least $\frac12$.
:::

So nobody can be calibrated against every possible weather. That is what one expects. But there is a hole in the argument. The weather had to know today's number. Now let the forecaster *toss a coin* in secret before speaking, between two neighbouring numbers, say $60\%$ and $70\%$. The weather may know everything about the past and how the coin is made. It does not know how it will fall today.

:::piece faker
:::

*You are the weather.* The forecaster uses the numbers $0\%, 10\%, \dots, 100\%$ and knows nothing. Try to spoil the calibration.

:::law Calibrated against everything
For each $\varepsilon > 0$ there is a list of forecasts, a number of days, and a way to choose among the forecasts with a coin, for which on average, whatever the weather does,
$$\frac1T\sum_q n_q\,|q - r_q| \le \varepsilon .$$
Here $T$ is the number of days, and on the $n_q$ days with the forecast $q$ it rained on the share $r_q$. The weather may depend on everything in the past.
:::

Dean Foster and Rakesh Vohra found this, and it was so surprising that at first it was hard to believe. The proof is short enough to be done here. Let the forecasts be $\frac0N, \frac1N, \dots, \frac NN$. For each of them keep an account
$$d_q = \text{sum of } (x - q) \text{ over all past days with the forecast } q .$$
It is positive if it rained too often for this number, and negative if it rained too seldom. We want all accounts to stay small.

:::try neighbours
Show: on each day some account $d_q$ is $0$, or there are two neighbouring forecasts $q$ and $q' = q + \frac1N$ with $d_q > 0 > d_{q'}$.
+++ A hint
Can the account of the forecast $0$ be negative?
+++ Ours
For $q = 0$ all $x - q$ are at least $0$, so $d_0 \ge 0$. For $q = 1$ in the same way $d_1 \le 0$. If no account is $0$, then the first is positive and the last is negative. Somewhere in between the sign changes from plus to minus.
:::

*If it rained too often for $60\%$ and too seldom for $70\%$, choose one of these two.* If it rains now, this is good for the account of $70\%$ and bad for that of $60\%$, and if it does not rain, it is the other way round. The coin must be made in such a way that the two effects cancel.

:::try coin
If some account is $0$, take that forecast. Otherwise choose $q$ with a chance proportional to $|d_{q'}|$, and $q'$ with a chance proportional to $|d_q|$. Let $D$ be the sum of the squares of all accounts. Show that $D$ grows in one day by at most $1 + \frac{\sqrt2}N\sqrt D$ on average.
+++ A hint
If the forecast is $q$, then $d_q^2$ becomes $(d_q + x - q)^2$.
+++ Another hint
Write $a = d_q$ and $b = |d_{q'}|$. Then $\frac{ab}{a + b}$ is at most the smaller of the two numbers, and that is at most $\sqrt{D/2}$.
+++ Ours
With the forecast $q$ the sum $D$ grows by $2d_q(x - q) + (x-q)^2$, and the last part is at most $1$. If $d_q = 0$, we are done. Otherwise the mean of the first part is
$$2\,\frac{b\cdot a(x - q) - a\cdot b(x - q')}{a + b} = \frac{2ab}{a + b}\,(q' - q) = \frac{2ab}{(a+b)N} .$$
The weather $x$ *has disappeared*. As $a^2 + b^2 \le D$, the smaller of the two is at most $\sqrt{D/2}$, and $\frac{ab}{a + b}$ is not larger. So the growth is at most $1 + \frac2N\sqrt{\frac D2}$.
:::

:::try finish
Complete the proof. Show first that after $t$ days the mean of $D$ is at most $\left(\sqrt t + \frac tN\right)^2$.
+++ A hint
The mean of $\sqrt D$ is at most the root of the mean of $D$. So if $M_t$ is the mean of $D$ after $t$ days, $M_{t+1} \le M_t + 1 + \frac{\sqrt2}N\sqrt{M_t}$.
+++ Another hint
For the end: the sum of $N + 1$ numbers $|d_q|$ is at most $\sqrt{N+1}\,\sqrt D$.
+++ Ours
For $t = 0$ it is right. For the step put $m = \sqrt t + \frac tN$. We need $m^2 + 1 + \frac{\sqrt2}Nm \le \left(\sqrt{t+1} + \frac{t+1}N\right)^2$. The left side is $t + 1 + \frac{2t\sqrt t + \sqrt{2t}}N + \frac{t^2 + \sqrt2\,t}{N^2}$, and the right side is $t + 1 + \frac{2(t+1)\sqrt{t+1}}N + \frac{(t+1)^2}{N^2}$. Compare the parts: $(t+1)\sqrt{t+1} \ge t\sqrt t + \sqrt t$, and $(t+1)^2 \ge t^2 + 2t$.

As $n_q|q - r_q| = |d_q|$, the sum in the law is $\frac1T\sum|d_q| \le \frac{\sqrt{N+1}}T\sqrt D$. Its mean is at most
$$\sqrt{N+1}\left(\frac1{\sqrt T} + \frac1N\right) .$$
First choose $N$ so large that $\frac{\sqrt{N+1}}N \le \frac\varepsilon2$, and then $T$ so large that $\frac{\sqrt{N+1}}{\sqrt T} \le \frac\varepsilon2$.
:::

This forecaster has never looked out of the window. The numbers were chosen only with a view to the forecaster's own record. And yet they keep their promise, in every weather. *So calibration is no proof of knowledge.* It is a promise about book-keeping, and one can keep it by book-keeping alone.

What such a forecaster cannot do is the other half, to tell the days apart. Against a weather that is really tossed anew every day, nobody can. Where somebody else can, it shows in the honest price: with a charge by the square, the sharper of two calibrated forecasters always pays less.

## Four problems

:::try voices
**Two voices.** In the long run it rains on every second day. Two calibrated forecasters both say $70\%$ for tomorrow. What should you say?
+++ A hint
If the two have looked at the same satellite picture, there is only one sign. What if they have looked at two different signs that are independent on rainy days and also on dry days?
+++ Ours
If both have the same source, $70\%$. If their signs are independent in both kinds of weather, then each of them has multiplied the odds $1$ by $\frac73$. Both together give $\left(\frac73\right)^2 = \frac{49}9$, so a chance of $\frac{49}{58} = 84\%$. Two moderate voices make one bold one.

And if it usually rains on $70\%$ of all days, both have said nothing at all, and the answer is $70\%$. In general, for independent signs, the odds are $\frac{o_1o_2}{o}$, where $o$ are the usual odds. Without any knowledge of how the two are connected, the two numbers do not determine an answer.
:::

:::try burning
**Lamps that still burn.** Five lamps are switched on, with the density $\frac1me^{-t/m}$ for the time that a lamp lasts, independently. After four months one has to stop. Two lamps failed, after $1$ and after $3$ months, and three still burn. Which $m$ is the best?
+++ A hint
A lamp still burns after $4$ months with the chance $e^{-4/m}$.
+++ Another hint
Multiply two densities and three chances.
+++ Ours
The product is $\frac1{m^2}\,e^{-(1 + 3 + 4 + 4 + 4)/m} = \frac1{m^2}e^{-16/m}$. Its logarithm $-2\ln m - \frac{16}m$ is greatest for $m = 8$. So divide the time that *all* lamps have burned together by the number of *failures*. If one had taken only the two that failed, one would have found $2$ months, and if one had counted the others as failed after four months, $3.2$. Both are far too small, for the best lamps would be punished for being good.
:::

:::try chain
**A chain of games.** Four players $A, B, C, D$. $A$ beat $B$ in $2$ of $3$ games, $B$ beat $C$ in $3$ of $4$, and $C$ beat $D$ in $1$ of $3$. Nobody else has played. What are the best strengths, and what do they say about a game between $A$ and $D$?
+++ A hint
Could one fulfil the wish of every pair at the same time?
+++ Ours
For one pair alone the results are most likely if the odds are the observed quotient of wins: $2$, $3$ and $\frac12$. As the pairs form a chain without a circle, all this can be had at once: $r_D = 1$, $r_C = \frac12$, $r_B = \frac32$, $r_A = 3$. So $A$ beats $D$ with the chance $\frac34$.

Here the assumption that there are strengths was not tested at all. In a chain the strengths fit everything. Only a circle can contradict them.
:::

:::try local
**Only what happened.** There are three or more possible results. The forecaster gives them the positive chances $q_1, \dots, q_n$ with the sum $1$. If the result $i$ comes, the payment is $f(q_i)$ and does not depend on what was said about the others. Let $f$ be differentiable on the interval from $0$ to $1$ without its ends, and let honesty pay: for all positive beliefs $p_1, \dots, p_n$ with the sum $1$, the mean $\sum p_if(q_i)$ is greatest for $q = p$. Show that $f$ is a logarithm, $f(q) = k\ln q + c$ with $k \ge 0$.
+++ A hint
Move a little of the chance from the result $1$ to the result $2$. At $q = p$ this must not bring anything.
+++ Another hint
What do you learn about the function $qf'(q)$?
+++ Ours
Replace $q_1, q_2$ by $p_1 - t, p_2 + t$ and leave the others at $p_i$. The derivative of the mean at $t = 0$ is $-p_1f'(p_1) + p_2f'(p_2)$, and it must be $0$. As there is a third result, $p_1$ and $p_2$ can be any two positive numbers with a sum below $1$. So $uf'(u) = vf'(v)$ whenever $u + v < 1$. For any two numbers $u$ and $v$ between $0$ and $1$ there is a number so small that its sum with each of them is below $1$, and thus $uf'(u)$ has the same value $k$ everywhere. So $f'(q) = \frac kq$, and $f(q) = k\ln q + c$. If $k$ were negative, the honest forecast would be the worst and not the best.

With only two results there are many others, for instance the square.
:::

## Still open

**How well can one fake it?** Against every weather, how small can the mean of $\sum n_q|q - r_q|$ be made after $T$ days, if one may choose the forecasts and the coins freely? Our proof gives something of the order $T^{3/4}$. Foster and Vohra had $T^{2/3}$, and for more than twenty years nobody could improve it. Then it was shown that the exponent can be a little smaller, and in October 2026 a preprint by Eric Dai and Maxwell Fishelson gave a first explicit number, $0.66295$. From below, Mingda Qiao and Gregory Valiant showed that the exponent is at least $0.528$. A preprint of December 2026 by Ethan Chen narrows the gap from both sides, to the numbers between $0.5548$ and $0.6558$. The true exponent is not known.

**What does the calibration of a machine mean?** Today chances are given by programs with very many parameters, which were fitted to very many examples. For the curve with two parameters we could say exactly when a best fit exists and that it is the only hill. For such programs the hill has many tops and valleys. When their chances keep their promise on new examples is studied by experiments, and there is no law as simple as the one on the one hill.

:::answer 3
**When is a chance a good answer?** Answer for the last time. Say what one can check about a chance, what one can only check about many of them, what it must bring besides honesty, and which part of it cannot come from the data that made it.
:::

:::ours
**Our answer.** A single chance can hardly be refuted. Many of them can: among all cases with the same number, the thing should happen about so often. This is a good deal, but it is not enough. Whoever always names the average keeps this promise too, and with a coin one can nearly keep it even against a weather that wants to spoil it. So a good chance also tells cases apart. An honest price like the square of the error measures both together, and it is made so that it pays to say what one believes.

A chance is changed by a sign, and the sign acts on the odds as a factor. The factor belongs to the sign. The odds before belong to the place where one stands, and a study in which the shares were chosen by hand cannot know them. That is why quotients of odds survive such a study and chances do not. Even a true quotient does not say what is a cause.

If chances are made from data, with parameters that meet the data in an exponent, there is only one hill, and at its top the model expects what was observed. The top is missing exactly if the data lie on the rim, so if some direction of the parameters makes them ever more likely. A perfectly clear case does not give a strong answer there. It gives none.

And behind each fitted chance stands a form that was chosen by a person: a line in the logarithmic odds, a strength for each player. The data can contradict it, if there are circles in them. They cannot replace it.
:::

:::found
- Why a forecast that keeps its promise can still be empty
- That honest payments are the tangents of a curve that bends upwards
- What the square of the error has to do with umbrellas
- How a sign multiplies the odds, and where the S-shaped curve comes from
- The only number that survives wrong shares of the ill and also wrong shares of the dust
- That a perfectly clear case has no best curve
- One hill for coins, telephones, pupils and tournaments, and when it has a top
- When players have strengths, and three dice that have none
- How to be nearly calibrated against every weather without knowing anything
:::
