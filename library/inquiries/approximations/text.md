title: Enough digits
question: How is a number known from its approximations?
design: approximations
needs: fractions and decimals; whole numbers with division and remainder; remainders modulo a number; the fourth and fifth chapters calculate with many remainders modulo powers of a prime; the sixth needs quadratic equations and one integral; the seventh the limit of nested intervals
colour: #5a1f4e
form: chapters

# How many were asked?
@ What does a rounded number still know?

A newspaper writes: "$44.19$ per cent of those who were asked said yes." It does not say how many were asked. A friend who works there remembers that there were not more than a hundred. Can you find out the rest?

:::piece survey
:::

*Choose how many people were asked.* The marks are all shares that are possible then. The coloured band holds everything that is rounded to the printed number. Print the share with fewer digits, and the band becomes wider.

:::try friends
Find the number of people, as well as it can be found. How many of them said yes?
+++ A hint
Among $n$ people the share is $\frac kn$ with a whole number $k$. It has to lie between $0.44185$ and $0.44195$.
+++ Another hint
The number $n$ is between $40$ and $50$. Once you have one solution, which others do you get for nothing?
+++ Ours
For $n = 43$ and $k = 19$ the share is $0.441860\ldots$, and this is printed as $44.19$ per cent. For twice as many people with the same opinions it is the same share, so $38$ of $86$ is possible too. The piece finds nothing else up to $100$. So the *share* is known exactly: it is $\frac{19}{43}$. The number of people is not. It is $43$ or $86$.
:::

Four digits have told us a fraction exactly, though there are infinitely many fractions in the coloured band. What excludes them is the friend's remark. But how do we know, without trying all numbers up to a hundred, that there is no second one?

:::try distance
Let $\frac ab$ and $\frac cd$ be two *different* fractions with whole numbers in them and with $b, d \ge 1$. How close can they be?
+++ A hint
Subtract them. What do you know about the numerator?
+++ Ours
The difference is $\frac{ad - bc}{bd}$. Its numerator is a whole number, and it is not $0$, because the fractions are different. So the distance is at least $\frac1{bd}$.
:::

:::law Fractions keep their distance
Two different fractions with the denominators $b$ and $d$ differ by at least $\frac1{bd}$. So if a fraction has a denominator of at most $N$, and one knows it up to an error of less than $\frac1{2N^2}$, then there is no other such fraction, and it is known exactly.
:::

The second sentence follows from the first. Two candidates would both be closer than $\frac1{2N^2}$ to the known value, and so closer than $\frac1{N^2}$ to each other.

There are two things in this law, and neither is enough alone. One is an *approximation*. The other is a *promise*: the number is a fraction, and its denominator is not larger than $N$. Without the promise no number of digits says anything about the exact value. With it, finitely many digits say everything.

:::try eleven
In another survey $36.4$ per cent said yes. Show that the number of people is a multiple of $11$, if there were at most ninety.
+++ A hint
Which simple fraction lies in the band? Compare all others with it.
+++ Ours
The fraction $\frac4{11} = 0.36363\ldots$ is in the band, which goes from $0.3635$ to $0.3645$. Let $\frac kn$ be in it as well, and different from $\frac4{11}$. Then both are closer than $\frac1{1000}$ to each other, and by the law their distance is at least $\frac1{11n}$. So $11n > 1000$ and $n > 90$.

So for $n \le 90$ we have $\frac kn = \frac4{11}$. Then $11k = 4n$, and $11$ divides $n$.
:::

Look at what happened. The promise "at most ninety" is weaker than what the law asks for, as $\frac1{90^2}$ is much smaller than the width of the band. It was enough because a fraction with a *small* denominator was in the band. Such a fraction drives the others away.

:::try economy
Is the law wasteful? Somebody wants to send fractions between $0$ and $1$ with denominators up to $100$, and would like to send only *three* digits after the point. Show that this must go wrong, whatever rule for rounding is used.
+++ A hint
How many messages with three digits are there? And count some of the fractions, those with a prime number as denominator.
+++ Ours
With three digits there are $1000$ messages. For a prime $p$ there are the $p - 1$ fractions $\frac1p, \dots, \frac{p - 1}p$, and all of these are different for all primes, since they cannot be reduced. There are $25$ primes below $100$, and their sum is $1060$. So there are at least $1035$ fractions, and two of them have to share a message.
:::

## A mean that cannot be

The law can also be turned against a printed number. In a study $28$ people gave marks from $1$ to $7$, in whole numbers. The printed mean is $5.19$.

:::try mean
Show that this cannot be true. For which numbers of people can no printed mean with two digits after the point be shown to be wrong in this way?
+++ A hint
The mean is a fraction with the denominator $28$. Which of these fractions lie near $5.19$?
+++ Ours
The sum of the marks is a whole number. If it is $145$, the mean is $5.178\ldots$, printed as $5.18$. If it is $146$, the mean is $5.214\ldots$, printed as $5.21$. Nothing lies between.

If there are $n \ge 100$ people, the possible means are at most $\frac1{100}$ apart. So one of them falls into each band of this width, and every mean between $1$ and $7$ can be right.
:::

For $5.19$ exactly half of all numbers of people from $1$ to $100$ are impossible. Nick Brown and James Heathers proposed this test in 2016, and it [is used on printed studies](https://en.wikipedia.org/wiki/GRIM_test). It needs no data, only the promise that the marks were whole numbers. It does not say who made the mistake, or why. The cause may be a slip of the pen.

:::answer 0
A first answer, however rough. **How is a number known from its approximations?** A rounded value holds infinitely many numbers. What has to come to it, so that only one is left?
:::

:::found
- Different fractions with denominators up to $N$ are at least $\frac1{N^2}$ apart
- Digits together with a promise about the denominator can determine a fraction exactly
- A simple fraction in the band drives all others away that are not much more complicated
:::

# The first point in the beam
@ How does one find the simplest fraction without trying?

The newspaper could be searched up to a hundred. If the promise were "at most a million", nobody would like to try. So here is the question: which fraction in a given interval has the smallest denominator?

Draw a fraction $\frac pq$ as a point, $q$ steps to the right and $p$ steps up. Seen from the corner, the point lies in the direction with the slope $\frac pq$. An interval of numbers becomes a beam of light between two directions. All fractions in the interval are the points with whole coordinates that are lit.

:::piece cone
:::

*Turn the two edges of the beam.* The marked point is the lit one that is farthest to the left. Is there ever a lit point that is lower?

One would think that there could be. Smallest denominator and smallest numerator are two different wishes, and two wishes are seldom granted by the same thing.

:::law One fraction is the simplest
Let $I$ be an interval of positive numbers that contains at least one fraction. Then there is a fraction $\frac pq$ in $I$ such that every fraction $\frac ab$ in $I$, with $a, b \ge 1$, has $a \ge p$ and $b \ge q$.
:::

So the lowest lit point is also the one farthest to the left. The proof finds it. It knows only two steps.

:::try whole
Suppose that there is a whole number in $I$. Show that the smallest one, $m = \frac m1$, is the simplest fraction.
+++ A hint
The denominator is clear. Let $\frac ab$ be in $I$ with $a < m$. Round $\frac ab$ up.
+++ Ours
Every denominator is at least $1$. Now suppose that $\frac ab$ is in $I$ and $a < m$. Let $c$ be the smallest whole number with $c \ge \frac ab$. Since $a$ is a whole number with $a \ge \frac ab$, we have $c \le a < m$. So $c$ lies between $\frac ab$ and $m$, which are both in $I$. Then $c$ is in $I$, and it is a smaller whole number than $m$. That cannot be.
:::

:::try turn
Now suppose that there is no whole number in $I$. Then all numbers in $I$ have the same whole part $n$. Each one can be written as $n + \frac1y$ with $y > 1$. Show how the simplest fraction for the numbers $y$ gives the simplest one in $I$. Why does this come to an end?
+++ A hint
If $\frac ab = n + \frac1y$, what are the numerator and the denominator of $y$?
+++ Another hint
Follow one fixed fraction of $I$ through the steps, and watch its denominator.
+++ Ours
Let $\frac ab$ be in $I$. Then $\frac ab - n = \frac{a - nb}b$, and $c = a - nb$ is at least $1$. So $y = \frac bc$. The numbers $y$ form an interval $J$. Let $\frac rs$ be the simplest fraction in $J$. It belongs to the fraction $n + \frac sr = \frac{nr + s}r$ in $I$. For every $\frac ab$ in $I$ we have $b \ge r$ and $c \ge s$, and so also $a = nb + c \ge nr + s$.

So it is enough to find the simplest fraction in $J$. Take a fixed fraction $\frac ab$ of $I$. In $J$ it becomes $\frac bc$ with $c < b$, since $\frac cb < 1$. At each turn its denominator becomes smaller. So after finitely many turns there is a whole number in the interval. Together with the first step this proves the law.
:::

Take away the whole part, and turn over. That is all. For the newspaper it goes like this:
$$\begin{aligned} 0.44185 \dots 0.44195 &\quad\text{whole part } 0, \\ 2.2627 \dots 2.2633 &\quad\text{whole part } 2, \\ 3.7992 \dots 3.8067 &\quad\text{whole part } 3, \\ 1.2397 \dots 1.2513 &\quad\text{whole part } 1, \\ 3.9807 \dots 4.1715 &\quad\text{contains } 4. \end{aligned}$$
Then back: $1 + \frac14 = \frac54$, then $3 + \frac45 = \frac{19}5$, then $2 + \frac5{19} = \frac{43}{19}$, and at last $\frac{19}{43}$.

:::try yourself
Somebody gives you $0.284$, rounded to three digits. Which is the simplest fraction?
+++ Ours
The interval goes from $0.2835$ to $0.2845$. Turned over it is $3.5149\dots 3.5274$, with the whole part $3$. The next ones are $1.8963\dots 1.9420$ with $1$, then $1.0615\dots 1.1157$ with $1$, and then $8.64\dots 16.24$, where the smallest whole number is $9$. Back: $1 + \frac19 = \frac{10}9$, then $1 + \frac9{10} = \frac{19}{10}$, then $3 + \frac{10}{19} = \frac{67}{19}$. So it is $\frac{19}{67} = 0.28358\dots$
:::

The numbers $0, 2, 3, 1, 4$ that were taken away are what Euclid's algorithm writes down for $19$ and $43$. Without the fraction at hand one can still take the steps, because both edges of the interval agree about the whole part. As soon as they disagree, the digits are used up. So an interval *is* a beginning of such a list, and its width decides how long.

:::read R:dev.nt.approx.convergents.name-for-every-number | How can every number be given a name in whole numbers?
What if the edges never disagree? Then the list does not end, and it is the name of an irrational number.
:::

:::try neighbours
Let $m$ be a positive whole number. Which is the simplest fraction *strictly* between $\frac1{m + 1}$ and $\frac1m$? And strictly between $\sqrt{m^2 + 1}$ and $m + 1$, for $m \ge 1$?
+++ A hint
For the second, take away the whole part and ask which fraction $\frac pq$ with $p < q$ comes first. Begin with the denominator $2$.
+++ Ours
Turned over, the first interval lies strictly between $m$ and $m + 1$. There the simplest fraction is $m + \frac12 = \frac{2m + 1}2$. So it is $\frac2{2m + 1}$.

The second interval has the whole part $m$. A fraction with the denominator $2$ in it can only be $m + \frac12$. Is this larger than $\sqrt{m^2 + 1}$? Its square is $m^2 + m + \frac14$, and this is larger than $m^2 + 1$ for $m \ge 1$. So $\frac{2m + 1}2$ has the smallest denominator, as no whole number lies strictly between, and by the law it is the simplest.
:::

Now the friend's promise can be used in the other direction. Find the simplest fraction in the band. If its denominator is larger than the promise, somebody was wrong. If it is smaller, then ask how far the next one is. And if nobody has promised anything? Then the simplest fraction is a guess. How good this guess is will have to be paid for with further digits.

:::try spare
A friend writes down the first six digits of a number: $0.269230$. The simplest fraction that fits is $\frac7{26} = 0.2692307\ldots$ Are you convinced that the number is $\frac7{26}$? How often would a number chosen by chance have, in its first six digits, a fraction with a denominator of at most $26$?
+++ A hint
There are at most $1 + 2 + \dots + 26$ fractions from $0$ up to $1$, without $1$ itself, with such denominators.
+++ Ours
These fractions are at most $351$. Each of them has one list of six first digits, if one does not round. So at most $351$ of the million lists belong to such a fraction. By chance this happens in at most one case of $2800$. That is no proof. But whoever does not believe in such an accident will believe in $\frac7{26}$. The fraction needs about as much room as three digits, and the other three are spare. They are the evidence.
:::

:::found
- In every interval of positive numbers with a fraction in it, one fraction has both the smallest numerator and the smallest denominator
- One finds it by taking away the whole part and turning over
- A guess is as good as the number of digits that it did not need
:::

# A hand on a clock
@ Can a remainder take the place of the digits?

A machine calculates only with remainders modulo $10\,007$, which is a prime number. It was to divide $1$ by $3$, and it shows $3336$. That is right, in its way: $3 \cdot 3336 = 10\,008$ leaves the remainder $1$. In the same sense the remainder $7151$ stands for $\frac{22}7$, since $7 \cdot 7151 = 50\,057 = 5 \cdot 10\,007 + 22$.

Here nothing is rounded. There is no first digit that would say how large the number is. Yet it is an approximation of another kind: many fractions share the remainder $3336$, and among them are $\frac13$, $3336$ and $-6671$. Which one was meant?

Let $M$ be the number with which one calculates. We say that the fraction $\frac ab$ *has the remainder* $r$ if $b$ and $M$ have no common divisor except $1$ and $rb$ leaves the same remainder as $a$.

:::try two
Suppose that two fractions $\frac ab$ and $\frac cd$ have the same remainder $r$ modulo $M$, and that all four numbers $a$, $b$, $c$, $d$ have a size of at most $N$. What can you say if $2N^2 < M$?
+++ A hint
Look at $ad - bc$ again.
+++ Ours
Modulo $M$ we have $ad - bc \equiv rbd - brd = 0$. So $M$ divides $ad - bc$. But this number has at most the size $2N^2$, and that is less than $M$. So $ad - bc = 0$, and the two fractions are equal.
:::

:::law A remainder and a promise
Let $2N^2 < M$. Then at most one fraction $\frac ab$ with $|a| \le N$ and $1 \le b \le N$ has a given remainder modulo $M$.
:::

It is the same proof as for the decimals, down to the letters. There the number $ad - bc$ was too large to be overlooked. Here it is too small to be a multiple of $M$. Both times it must be $0$. The promise has changed a little: now the numerator has to be small as well.

To *find* the fraction, lay the remainders round a clock with $M$ hours, with $0$ at the top. Let a hand jump by $r$ hours again and again.

:::piece clock
:::

*Let the hand jump.* After $b$ jumps it stands at $rb$. If it comes very close to the top, $a$ hours before or after it, then $\frac ab$ has the remainder $r$.

:::try hidden
In the piece $M = 1009$ and $N = 22$. Find the three fractions that are hidden in the remainders $78$, $655$ and $97$.
+++ A hint
Count the jumps until the hand first stands within $22$ hours of the top.
+++ Ours
For $78$ the hand stands after $13$ jumps at $1014 = 1009 + 5$. So it is $\frac5{13}$. For $655$ it stands after $20$ jumps at $13\,100 = 13 \cdot 1009 - 17$. So it is $-\frac{17}{20}$. For $97$ it stands after $21$ jumps at $2037 = 2 \cdot 1009 + 19$. So it is $\frac{19}{21}$. Since $2 \cdot 22^2 = 968 < 1009$, nothing else is possible.
:::

For a clock with a million hours nobody wants to count jumps. But we know a way to make remainders small: Euclid's. Write down $M$ and $r$, and divide with remainder, again and again. Beside each remainder note the number of jumps that lead to it. For $M = 10\,007$ and $r = 7151$:
$$\begin{array}{rr} 10007 & 0 \\ 7151 & 1 \\ 2856 & -1 \\ 1439 & 3 \\ 1417 & -4 \\ 22 & 7 \\ 9 & -452 \end{array}$$
Each line is the line two places above minus a multiple of the line above it. For example $10\,007 = 1 \cdot 7151 + 2856$, and $0 - 1 \cdot 1 = -1$. In each line stand a number $s$ and a number $t$ with $s \equiv rt$ modulo $M$. In the line $22, 7$ one reads $\frac{22}7$.

:::try stop
Let $2N^2 < M$ and $0 < r < M$. Go down to the *first* line $(s, t)$ with $s \le N$. Show: if there is a fraction $\frac ab$ in lowest terms with $|a| \le N$ and $1 \le b \le N$ that has the remainder $r$, then it is $\frac st$.
+++ A hint
Let $(s_0, t_0)$ be the line above, so $s_0 > N$. Show that every pair $(a, b)$ with $a \equiv rb$ is $x\,(s_0, t_0) + y\,(s, t)$ with whole numbers $x$ and $y$. This is so for the first two lines. Does it survive a step?
+++ Another hint
We want $x = 0$. The numbers $t$ in the table have alternating signs. What follows if $x$ and $y$ have the same sign, and what if they have opposite ones?
+++ Ours
*Two lines are enough.* If $a = rb + kM$, then $(a, b) = k\,(M, 0) + b\,(r, 1)$. So the first two lines give all pairs. In a step the lines $u, v$ are replaced by $v, u - cv$. Since $u = (u - cv) + cv$, nothing is lost.

*The signs.* The second numbers begin with $0, 1$, and each further one is the one before the last minus a positive multiple of the last. So their signs alternate, and $t \neq 0$.

Now let $(a, b) = x\,(s_0, t_0) + y\,(s, t)$ and suppose that $x \neq 0$. If $y$ is $0$ or has the same sign as $x$, then $|a| \ge s_0 > N$, which is not allowed. If the signs are opposite, then $xt_0$ and $yt$ have the same sign, or $t_0 = 0$. So $b = |x||t_0| + |y||t| \ge |t|$, and $|t| \le N$. But modulo $M$ we have $at - bs \equiv rbt - brt = 0$, and $|at - bs| \le 2N^2 < M$. So $at = bs$. Put in the two sums: $at - bs = x\,(s_0t - st_0)$. The number $s_0t - st_0$ is $M$ for the first two lines, and a step only changes its sign. So $xM = 0$ up to the sign, and $x = 0$ after all.

So $(a, b) = y\,(s, t)$. As $\frac ab$ is in lowest terms, $y$ is $1$ or $-1$, and $\frac ab = \frac st$.
:::

The rule gives a *candidate*. One has to look whether $|t| \le N$. If not, there is no such fraction.

## Exact without fractions

Two equations with whole numbers:
$$3x + 5y = 1, \qquad 7x - 2y = 4 .$$
Whoever solves many such equations exactly knows the trouble: the fractions on the way grow and grow, even if those at the end are small. With remainders nothing grows.

:::try system
Solve the two equations modulo $10\,007$. The inverse of $41$ modulo $10\,007$ is $6590$. Then find the fractions. Which promise can you make beforehand?
+++ A hint
Eliminate $y$, and then $x$. What is the largest denominator that can occur?
+++ Another hint
For $x$ the table of Euclid begins with $10007$ and $4882$.
+++ Ours
Twice the first equation plus five times the second gives $41x = 22$. Seven times the first minus three times the second gives $41y = -5$. So far this holds for fractions as well, and it is the promise: the denominator is at most $41$, and the numerators are at most $22$.

Modulo $10\,007$ one gets $x = 22 \cdot 6590 \equiv 4882$ and $y = -5 \cdot 6590 \equiv 7078$. The table for $4882$ has the lines $10007, 0$ and $4882, 1$ and $243, -2$ and $22, 41$. So $x = \frac{22}{41}$. The one for $7078$ leads to $5, -41$. So $y = -\frac5{41}$. And $2 \cdot 41^2 = 3362$ is less than $10\,007$, so the promise was good enough.
:::

With two unknowns this is a game. With a thousand it is a method: calculate with remainders of a fixed size, find the promise from the coefficients, and read off the fractions at the very end.

:::try chance
Take $N = 70$ and $M = 10\,007$. Somebody chooses a remainder by chance, and the table gives a fraction with $|a|, b \le 70$. Should that surprise you? Make a rough count of such fractions.
+++ A hint
How many pairs $(a, b)$ are there? About $61$ of a hundred pairs are in lowest terms.
+++ Ours
There are $141 \cdot 70 = 9870$ pairs, and about six thousand of them are in lowest terms. By the law they all have different remainders. So about $60$ per cent of all $10\,007$ remainders belong to a small fraction. It is no surprise at all. Here the law is used up to its edge, and nothing is spare. Whoever has no promise and wants evidence has to take a much larger $M$. With $M$ near a million a remainder chosen by chance passes the same test in about six of a thousand cases.
:::

:::answer 1
Now you have two kinds of approximation: a narrow band, and a remainder. **How is a number known from its approximations?** What is the same in both?
:::

:::found
- A remainder modulo $M$ determines a fraction whose numerator and denominator are at most $N$, if $2N^2 < M$
- Euclid's algorithm finds it: one stops at the first remainder that is at most $N$
- Equations can be solved exactly without any fraction on the way
:::

# Dividing by multiplying
@ What can one do with the last digits?

On a calculator multiply $12\,345$ by $66\,667$. The result is $823\,004\,115$. Look at the last five digits only: $04115$. That is $12\,345 : 3$. Try $600$ or $99\,999$.

:::try why
Why does this work for every multiple of $3$ with at most five digits?
+++ A hint
What is $3 \cdot 66\,667$?
+++ Ours
It is $200\,001$. Let $n = 3k$. Then $66\,667\,n = 200\,001\,k = 2k \cdot 100\,000 + k$. So its last five digits are those of $k$, and $k$ has at most five digits.
:::

So as far as the last five digits are concerned, $66\,667$ *is* one third. A machine that keeps $32$ binary digits and forgets all higher ones has its own third, the number $2\,863\,311\,531$. Three times this is $2 \cdot 2^{32} + 1$. Since multiplying is much faster than dividing, that is a useful thing to know.

:::try notmultiple
What comes out if $n$ is *not* a multiple of $3$? For $n = 100$ one gets the last digits $66700$. Show that one can recognise the multiples of $3$ among the numbers below $100\,000$: they are exactly those for which the result is at most $33\,333$.
+++ A hint
Can two different numbers below $100\,000$ give the same result?
+++ Ours
If $n$ gives the result $r$, then $3r$ and $n$ have the same last five digits. So $n$ is determined by $r$, and different $n$ have different results. The multiples of $3$ below $100\,000$ are $3k$ with $k = 0, 1, \dots, 33\,333$, and they give the results $k$. So all results up to $33\,333$ are used by them, and the other numbers have to give larger ones.
:::

Where does one get such a number? For the denominator $7$ we look for an $x$ for which $7x$ ends in $0001$, or in $1$ after even more zeros. The last digit is easy to guess: $7 \cdot 3 = 21$. Now there is a wonderful little formula. Replace $x$ by
$$x\,(2 - 7x) .$$
From $3$ one gets $3 \cdot (2 - 21) = -57$, and with the last two digits of this one works as well if one adds $100$: it is $43$. Then $7 \cdot 43 = 301$. Once more: $43 \cdot (2 - 301) = -12\,857$, and adding $20\,000$ gives $7143$. Then $7 \cdot 7143 = 50\,001$.

:::try double
Let $a$ be a whole number, and suppose that $ax$ ends in $1$ after $k - 1$ zeros, so that $10^k$ divides $1 - ax$. Show that for $x^\prime = x(2 - ax)$ already $10^{2k}$ divides $1 - ax^\prime$.
+++ A hint
Calculate $1 - ax(2 - ax)$.
+++ Ours
It is $1 - 2ax + (ax)^2 = (1 - ax)^2$. If $10^k$ divides $1 - ax$, then $10^{2k}$ divides the square.
:::

Each step doubles the number of correct digits. Now read the same formula in another way. Somebody knows that $\frac17$ is near $0.1$, and takes $x = 0.1$. The formula gives $0.1 \cdot 1.3 = 0.13$, then $0.13 \cdot 1.09 = 0.1417$, then $0.1417 \cdot 1.0081 = 0.14284777$.

:::piece inverse
:::

*Choose a denominator and step.* Above, the digits come from the right, and below they come from the left. In both rows the correct digits are marked.

The reason is the same equation. The new error is the square of the old one,
$$1 - ax^\prime = (1 - ax)^2 .$$
An error of a hundredth becomes an error of a ten-thousandth, and a number that is divisible by a hundred becomes one that is divisible by ten thousand. So there are two meanings of "small", and the formula does not ask which one you have in mind. For $a = 7$ the number $3$ is a bad beginning in the first sense: $1 - 21 = -20$, and the next errors are $400$ and $160\,000$. In the second sense it is a good one.

:::try lefts
A number $x$ satisfies $41x = 22$. Find the last four digits of $x$ that is, a whole number $r$ for which $41r$ ends in $0022$. Then forget the equation, and find the fraction again from these four digits, with the promise that no number larger than $70$ occurs.
+++ A hint
Begin with $41 \cdot 1$, which ends in $1$. Two steps of the formula are enough.
+++ Another hint
For the way back use Euclid's table with $10\,000$.
+++ Ours
From $1$ one gets $1 \cdot (2 - 41) = -39$, so $61$, and $41 \cdot 61 = 2501$. Then $61 \cdot (2 - 2501) = -152\,439$, so $7561$, and $41 \cdot 7561 = 310\,001$. Now $22 \cdot 7561 = 166\,342$. So the last four digits are $6342$.

Back: the table has the lines $10000, 0$ and $6342, 1$ and $3658, -1$ and $2684, 2$ and $974, -3$ and $736, 8$ and $238, -11$ and $22, 41$. The first remainder that is at most $70$ is $22$. So the fraction is $\frac{22}{41}$, and since $2 \cdot 70^2 = 9800 < 10\,000$, there is no other one.
:::

So a fraction can be kept as its first digits, $0.5366$, or as its last ones, $6342$. Both lists go on for ever, and from both one gets it back by Euclid's algorithm, as soon as there are enough digits for the promise.

This is more than a trick. We call two fractions *near in the sense of the last digits* if their difference, in lowest terms, has a numerator that is divisible by a high power of ten, or better, by a high power of a prime $p$. With a prime, a product of two numbers can be near $0$ only if one of the factors is. With ten this is wrong: $16 \cdot 625 = 10\,000$.

:::read R:dev.nt.digits.expansion.digits-to-the-left | What happens if the digits go on to the left?
There these numbers are built up from nothing, and one sees what happens with ten as the base and what with a prime.
:::

:::try same
Let $p$ be a prime. Two fractions $\frac ab$ and $\frac cd$ have numerators and denominators of size at most $N$, and no denominator is divisible by $p$. Show: if their difference has a numerator that is divisible by $p^k$ with $p^k > 2N^2$, then they are equal. Which law is this?
+++ Ours
The difference is $\frac{ad - bc}{bd}$. Since $p$ does not divide $bd$, cancelling does not remove any $p$ from the numerator. So $p^k$ divides $ad - bc$. This number has at most the size $2N^2$, so it is $0$.

It is the law about remainders, with $M = p^k$. And it is the law about distances, in the new sense of "near": different fractions with small numbers in them keep their distance, in both senses.
:::

:::found
- To divide by $a$ one can multiply by a number that is $\frac1a$ for the last digits
- The step $x \mapsto x(2 - ax)$ squares the error, in whichever sense the error is small
- The same fraction has a list of first digits and a list of last digits, and each list determines it
:::

# One list, two homes
@ Can a list of numbers approach two different numbers?

Here is a list of fractions:
$$1, \quad \frac{25}{18}, \quad \frac{851}{648}, \quad \frac{15661}{11664}, \quad \dots$$
As decimals they are $1$, $1.3889$, $1.3133$, $1.3427$, and the next ones are $1.3284$, $1.3362$, $1.3316$, $1.3344$. One sees where this goes. It goes to $\frac43$.

Now somebody who looks at last digits comes along, in the sense of the prime $7$. This person claims that the list goes to $-\frac43$, and adds $\frac43$ to prove it:
$$1 + \frac43 = \frac73, \qquad \frac{25}{18} + \frac43 = \frac{49}{18}, \qquad \frac{851}{648} + \frac43 = \frac{1715}{648} = \frac{7^3 \cdot 5}{648} .$$

:::try next
Is the claim true for the fourth fraction?
+++ Ours
It is $\frac{15661}{11664} + \frac43 = \frac{15661 + 15552}{11664} = \frac{31213}{11664}$. And $31213 = 7^4 \cdot 13$.
:::

Where does the list come from? We look for a sum $1 + b_1x + b_2x^2 + b_3x^3 + \dots$ whose square is $1 + x$. Multiply it by itself, and compare. In front of $x$ stands $2b_1$, and it should be $1$. In front of $x^2$ stands $2b_2 + b_1^2$, and it should be $0$. So it goes on, and each equation gives the next number:
$$2b_m = -(b_1b_{m-1} + b_2b_{m-2} + \dots + b_{m-1}b_1) \qquad (m \ge 2) .$$

:::try coefficients
Calculate $b_1$ to $b_4$. Show for all of them: the denominator is a power of $2$. And $|b_1| + |b_2| + \dots + |b_m| \le 1$ for every $m$.
+++ A hint
For the second part let $\beta_m$ be the sum of the first $m$ sizes. Which products occur in $\beta_{m-1}^2$?
+++ Ours
They are $\frac12$, $-\frac18$, $\frac1{16}$, $-\frac5{128}$. Each $b_m$ is calculated from the earlier ones by multiplying, adding and dividing by $2$. So only powers of $2$ occur in the denominators.

For the sizes, $2|b_j| \le |b_1||b_{j-1}| + \dots + |b_{j-1}||b_1|$ for $j \ge 2$. Add this up for $j = 2, \dots, m$. On the right stand products $|b_i||b_k|$ with $i, k \le m - 1$, each at most once. All such products together are $\beta_{m-1}^2$. So $2\beta_m \le 2|b_1| + \beta_{m-1}^2 = 1 + \beta_{m-1}^2$. If $\beta_{m-1} \le 1$, then $\beta_m \le 1$. And $\beta_1 = \frac12$.
:::

Put $S_n(x) = 1 + b_1x + \dots + b_nx^n$. Our list is $S_0, S_1, S_2, \dots$ for $x = \frac79$. This number was chosen because $1 + \frac79 = \frac{16}9$ is a square, the square of $\frac43$. And of $-\frac43$.

:::piece two
:::

*Take more terms.* Left is the distance from $\frac43$ as a decimal number, and right the number of sevens in the numerator of $S_n + \frac43$.

:::try rest
Show that $S_n(x)^2 = 1 + x + c_{n+1}x^{n+1} + \dots + c_{2n}x^{2n}$, where the denominators of the $c_m$ are powers of $2$ and $|c_{n+1}| + \dots + |c_{2n}| \le 1$.
+++ A hint
Which products $b_ib_k$ stand in front of $x^m$ if $m \le n$? And which if $m > n$?
+++ Ours
For $m \le n$ all products with $i + k = m$ are there, and the numbers $b$ were made so that the sum is $0$, or $1$ for $m \le 1$. For $m > n$ the number $c_m$ is the sum of the products $b_ib_k$ with $i + k = m$ and $i, k \le n$. Then $i, k \ge 1$. So all the sizes together are at most $(|b_1| + \dots + |b_n|)^2 \le 1$. The denominators are powers of $2$, since those of the $b_i$ are.
:::

:::law One list, two homes
Let $x = \frac79$ and $n \ge 1$. The fraction $S_n(x)$ differs from $\frac43$ by at most $\left(\frac79\right)^{n+1}$. And the numerator of $S_n(x) + \frac43$ is divisible by $7^{n+1}$.
:::

:::try homes
Prove both. Write $S$ for $S_n(x)$ and begin with $\left(S - \frac43\right)\left(S + \frac43\right) = S^2 - \frac{16}9$.
+++ A hint
For the real numbers: is $S$ positive?
+++ Another hint
For the sevens: which remainder modulo $7$ has $S$, and which has $\frac43$? Can both factors contain a $7$?
+++ Ours
By the last task $S^2 - \frac{16}9 = c_{n+1}x^{n+1} + \dots + c_{2n}x^{2n}$.

*As a decimal number.* Here $0 < x < 1$. So the right side has at most the size $x^{n+1}$. And $S \ge 1 - (|b_1| + \dots + |b_n|) \ge 0$. So $S + \frac43 \ge \frac43 > 1$, and $S - \frac43$ has at most the size $x^{n+1}$ too.

*In the sense of seven.* The right side is a fraction whose numerator is divisible by $7^{n+1}$, because $x^{n+1}$ is a factor and only powers of $2$ and $3$ stand in the denominators. So $7^{n+1}$ goes into the product of the two factors on the left. But $S$ is $1$ plus a fraction with a numerator divisible by $7$. So $S - \frac43$ is $-\frac13$ plus such a fraction, and its numerator is not divisible by $7$. The denominators contain no $7$ either. So all the sevens are in $S + \frac43$.
:::

Nothing is wrong here, and nobody has made a mistake. The sum is a solution of $y^2 = \frac{16}9$, if one takes enough terms. This equation has two solutions, and both are fractions. Each sense of "near" chooses one of them. The decimal numbers choose the one that is positive. The sevens choose the one that is $1$ modulo $7$.

:::try geometric
Take the simpler sum $1 + x + x^2 + x^3 + \dots$ For $x = \frac78$ it goes to $8$. In the sense of seven it has a home as well. Can this be another one?
+++ A hint
Multiply the first $n + 1$ terms by $1 - x$.
+++ Ours
It is $(1 + x + \dots + x^n)(1 - x) = 1 - x^{n+1}$. In both senses $x^{n+1}$ goes to $0$. So in both senses the sum goes to a solution of $y(1 - x) = 1$. This equation has only one solution, $y = \frac1{1 - x} = 8$. So there is one home. For a second one it takes an equation with at least two solutions.
:::

:::try five
Find a fraction $x$ for which the sum for $\sqrt{1 + x}$ goes to $\frac54$ as a decimal number and to $-\frac54$ in the sense of a prime. Which prime is it?
+++ A hint
Where did the $7$ come from? From $4$ and $3$ it can be reached in two ways.
+++ Ours
$x = \frac{25}{16} - 1 = \frac9{16}$. It is less than $1$, so the sum goes to $\frac54$. Its numerator is $9 = 5 + 4$, so the prime is $3$. And $\frac54$ is not $1$ modulo $3$, since $5 - 4 = 1$ is not divisible by $3$. But $-\frac54$ is, since $-5 - 4 = -9$. Each term brings two threes, as $x$ contains $3^2$.
:::

So the sentence "the list goes to $\frac43$" is not complete. One has to say in which sense the numbers come near. The fractions themselves do not prefer one sense to the other. Even more is true: one can ask for a list of fractions that goes to any fraction in the one sense and at the same time to any other fraction in the other.

:::read R:dev.nt.places.approximation.who-pays | How many ways are there to say how large a fraction is?
There is one sense for each prime, and the usual one. Finitely many wishes can be fulfilled together, and if one wants all at once, somebody has to pay.
:::

:::answer 2
**How is a number known from its approximations?** The same list has led to two numbers. What has to be added to your answer?
:::

:::found
- The sum for $\sqrt{1 + x}$ with $x = \frac79$ goes to $\frac43$ in the usual sense and to $-\frac43$ in the sense of seven
- Both follow from one equation, in which the rest is small in both senses
- An equation with one solution leaves no such choice
:::

# Guessing an equation
@ Can one find out what a number is by looking at its digits?

Most numbers of interest are not fractions. Somebody shows you $3.146264$ and says that it is something simple. It is not $\pi$. Try some keys on the calculator: what is its square?

:::try nested
The square is $9.898977\ldots$ Subtract $5$, and square again. Which equation do you guess? Which number is it?
+++ A hint
The last square is very near to a whole number.
+++ Ours
One gets $4.898977$ and then $23.99998$. So we guess $(x^2 - 5)^2 = 24$, that is $x^4 - 10x^2 + 1 = 0$. Then $x^2 = 5 + 2\sqrt6$, and this is $(\sqrt2 + \sqrt3)^2$. So the guess is $x = \sqrt2 + \sqrt3 = 3.1462643\ldots$ Here the guess can be tested with further digits. But nobody has proved that the number on the piece of paper *was* this one.
:::

With a fraction we looked for two whole numbers. Now we look for the coefficients of an equation, and there are more of them. Let us stay with quadratic equations $ax^2 + bx + c = 0$, with whole numbers up to $20$ or down to $-20$. The piece has three numbers between $0$ and $1$, of which it shows as many digits as you like.

:::piece guess
:::

*Show more digits.* All equations are listed that have a solution with these first digits. We leave out those with fractions as solutions, and multiples of others.

:::try which
One of the three numbers has no such equation. Which one is it, and how many digits does it take to see it? Which equations do the two others have?
+++ Ours
For the first number one equation is left from the fourth digit on, $3x^2 + x - 1 = 0$, and it stays. For the third it is $5x^2 - 11x + 3 = 0$. For the second number there is also exactly one equation with four digits, $8x^2 + 13x - 2 = 0$. But with the fifth digit it is gone, and nothing is left. This number is $\pi - 3$.
:::

With four digits there was *one* candidate each time, and one of the three candidates was a pure accident. That is what one should expect. There are some thousands of such equations, so about ten thousand lists of four digits do not leave much room. A candidate that is alone is no evidence. One that survives three more digits is.

:::try pigeons
Accidents can even be forced. Let $x$ be *any* real number between $0$ and $1$. Show that there are whole numbers $a, b, c$, not all $0$, of size at most $20$, with $|ax^2 + bx + c| < \frac1{150}$.
+++ A hint
Take only coefficients from $0$ to $20$ at first. How many values $ax^2 + bx + c$ are there, and between which bounds do they lie?
+++ Ours
There are $21^3 = 9261$ choices, and the values lie between $0$ and $60$. Put them in order. Of the $9260$ gaps between neighbours one is at most $\frac{60}{9260} < \frac1{150}$. Subtract the two choices from each other. The differences of the coefficients lie between $-20$ and $20$, and they are not all $0$.
:::

So a small value of $ax^2 + bx + c$ means nothing by itself. But *how* small can it be without being zero? For fractions the law of distance gave the answer. It has a relative here, and the old argument works once more: a whole number that is not $0$ is at least $1$.

:::law Solutions keep their distance
Let $H \ge 1$. Let $\alpha$ and $\beta$ be two different irrational numbers between $0$ and $1$. Each of them satisfies a quadratic equation whose coefficients are whole numbers of size at most $H$. Then
$$|\alpha - \beta| \ge \frac1{21H^4} .$$
:::

:::try resultant
Let $P = ax^2 + bx + c$ have the solutions $\alpha$ and $\alpha^\prime$, and let $Q = ux^2 + vx + w$ have the solution $\beta$. Suppose first that $P$ and $Q$ have no common solution. Show that $a^2\,Q(\alpha)\,Q(\alpha^\prime)$ is a whole number, and that it is not $0$. Conclude that $|Q(\alpha)| \ge \frac1{7H^3}$.
+++ A hint
Multiply $Q(\alpha)Q(\alpha^\prime)$ out. Everything can be written with $\alpha + \alpha^\prime = -\frac ba$ and $\alpha\alpha^\prime = \frac ca$.
+++ Another hint
How large can $|a\alpha^\prime|$ be, if $\alpha$ lies between $0$ and $1$?
+++ Ours
The product is $u^2(\alpha\alpha^\prime)^2 + uv\,\alpha\alpha^\prime(\alpha + \alpha^\prime) + uw(\alpha^2 + \alpha^{\prime2}) + v^2\alpha\alpha^\prime + vw(\alpha + \alpha^\prime) + w^2$. With the two formulas, and $\alpha^2 + \alpha^{\prime2} = \frac{b^2 - 2ac}{a^2}$, each term has at most $a^2$ in the denominator. So $a^2Q(\alpha)Q(\alpha^\prime)$ is whole. It is not $0$, since no solution of $P$ is one of $Q$. So its size is at least $1$.

Now $a\alpha^\prime = -b - a\alpha$ has at most the size $2H$. So $a^2Q(\alpha^\prime) = u(a\alpha^\prime)^2 + va(a\alpha^\prime) + wa^2$ has at most the size $4H^3 + 2H^3 + H^3 = 7H^3$. This gives $|Q(\alpha)| \ge \frac1{7H^3}$.
:::

:::try finishlaw
Finish the proof.
+++ A hint
$Q(\alpha) = Q(\alpha) - Q(\beta)$ has the factor $\alpha - \beta$.
+++ Another hint
What if $P$ and $Q$ do have a common solution? Use that $\alpha$ and $\beta$ are irrational.
+++ Ours
It is $Q(\alpha) - Q(\beta) = (\alpha - \beta)(u(\alpha + \beta) + v)$, and the second factor has at most the size $3H$. So $|\alpha - \beta| \ge \frac1{7H^3 \cdot 3H} = \frac1{21H^4}$.

Now let $P$ and $Q$ have a common solution. It is irrational, since the two solutions of $P$ are irrational together. Then $uP - aQ$ has a degree of at most $1$ and an irrational solution. So it is $0$, and $P$ and $Q$ have the same two solutions. Since $\alpha \neq \beta$, these are $\alpha$ and $\beta$. Their distance is $\frac{\sqrt{b^2 - 4ac}}{|a|}$. Under the root stands a whole number that is at least $1$. So the distance is at least $\frac1H$, and that is at least $\frac1{21H^4}$.
:::

For $H = 20$ the bound is $\frac1{3\,360\,000}$. So with the promise "an irrational solution of a quadratic equation with coefficients up to $20$" seven digits after the point *prove* which number it is. In the same way there is a bound for every degree and every size of the coefficients. So numbers that solve equations are known from finitely many digits, if somebody promises a bound for the equation.

:::try one
A calculator shows $\sqrt[3]{\sqrt5 + 2} - \sqrt[3]{\sqrt5 - 2} = 1.00000000$. Is it $1$? Prove it, or find out which digit is the first to be wrong.
+++ A hint
Call the first root $y$. What is the second one?
+++ Ours
$(\sqrt5 + 2)(\sqrt5 - 2) = 1$, so the second root is $\frac1y$. Put $x = y - \frac1y$. Then $x^3 + 3x = y^3 - \frac1{y^3} = (\sqrt5 + 2) - (\sqrt5 - 2) = 4$. This equation has the solution $1$. And $x^3 + 3x$ grows with $x$, so there is no other one. It *is* $1$.
:::

The opposite happens as well. The number $e^\pi - \pi$ is $19.99909997\ldots$ Whoever knows three digits after the point reads $19.999$ and thinks of a law. There is none. It is an accident that stops with the next digits.

## A formula that was found first and proved later

In 1995 Simon Plouffe let a computer look for whole numbers that connect $\pi$ with sums of a certain kind. It [found](https://en.wikipedia.org/wiki/Bailey%E2%80%93Borwein%E2%80%93Plouffe_formula)
$$\pi = \sum_{k=0}^\infty \frac{t_k}{16^k} \quad\text{with}$$
$$t_k = \frac4{8k + 1} - \frac2{8k + 4} - \frac1{8k + 5} - \frac1{8k + 6} .$$
The first term alone is $3.1333$, with two terms it is $3.14142$, with three $3.141587$. So many digits agreed that nobody could doubt the formula. That was no proof. There was no promise that the numbers $4, -2, -1, -1$ had to be small, or that there was a formula at all. But once one *knows* what to prove, it is not hard.

:::try plouffe
Prove the formula. Show first that $\frac1{16^k(8k + j)} = \left(\sqrt2\right)^j \int_0^{1/\sqrt2} x^{8k + j - 1}\,dx$.
+++ A hint
Add up under the integral, and put $y = \sqrt2\,x$. Then one can cancel a great deal, for $16 - y^8 = (2 - y^2)(2 + y^2)(y^2 - 2y + 2)(y^2 + 2y + 2)$.
+++ Another hint
One arrives at $\int_0^1 \frac{16(1 - y)}{(2 - y^2)(y^2 - 2y + 2)}\,dy$. Split the fraction into $\frac{4y}{y^2 - 2} - \frac{4y - 8}{y^2 - 2y + 2}$.
+++ Ours
The integral is $\frac1{8k + j}\left(\frac1{\sqrt2}\right)^{8k + j}$, and $\left(\sqrt2\right)^{8k} = 16^k$. All terms under the integral are positive for each $j$, and $x^8 \le \frac1{16}$. So one may add up $1 + x^8 + x^{16} + \dots = \frac1{1 - x^8}$ under the integral. The sum in the formula is
$$\int_0^{1/\sqrt2} \frac{4\sqrt2 - 8x^3 - 4\sqrt2\,x^4 - 8x^5}{1 - x^8}\,dx = \int_0^1 \frac{16\,(4 - 2y^3 - y^4 - y^5)}{16 - y^8}\,dy .$$
Multiplying out shows that $4 - 2y^3 - y^4 - y^5 = (1 - y)(2 + y^2)(y^2 + 2y + 2)$. Two factors cancel, and $\frac{16(1 - y)}{(2 - y^2)(y^2 - 2y + 2)}$ is left. Split as in the hint. Over the common denominator the numerator is $4y(y^2 - 2y + 2) - (4y - 8)(y^2 - 2) = 16y - 16$, as it should be.

The first part has the integral $2\ln|y^2 - 2|$, which gives $-2\ln2$ from $0$ to $1$. For the second write $4y - 8 = 2(2y - 2) - 4$. It gives $-2\ln(y^2 - 2y + 2) + 4\arctan(y - 1)$, and from $0$ to $1$ this is $2\ln2 + \pi$. The sum is $\pi$.
:::

:::found
- Digits lead to guesses, and the number of spare digits says how good a guess is
- Every number between $0$ and $1$ nearly satisfies a quadratic equation with small coefficients, so "nearly" proves nothing
- Different solutions of equations with small coefficients keep their distance, and then finitely many digits are a proof
:::

# When no digit is the last
@ Are there questions that no number of digits can answer?

Which is larger, $\sqrt{28} + \sqrt{82}$ or $\sqrt{33} + \sqrt{74}$? Such sums are lengths of ways with two straight parts, and somebody wants the shorter one. A calculator says $14.3468878$ and $14.3468879$. With a few more digits it is clear. Now take $\sqrt8 + \sqrt{18}$ and $\sqrt2 + \sqrt{32}$. All digits agree, as far as one calculates. When may one stop?

:::try equalroots
These two sums are equal. Why?
+++ Ours
They are $2\sqrt2 + 3\sqrt2$ and $\sqrt2 + 4\sqrt2$, so both are $5\sqrt2$.
:::

A machine does not see this, if it only calculates digits. It waits for a difference that never comes. But here, too, there is a gap.

:::law Four roots
Let $a, b, c, d$ be whole numbers from $1$ to $N$. If $\sqrt a + \sqrt b$ and $\sqrt c + \sqrt d$ are not equal, they differ by at least $\frac1{384\,N^3\sqrt N}$.
:::

:::try fourroots
Prove it. Square both sums and subtract. This gives $E = m + \sqrt u - \sqrt v$ with the whole numbers $m = a + b - c - d$, $u = 4ab$ and $v = 4cd$. You may assume that $m \ge 0$.
+++ A hint
Multiply $E$ by $m + \sqrt u + \sqrt v$. Only one root is left.
+++ Another hint
The product is $A + 2m\sqrt u$ with a whole number $A$. When is it a whole number? If it is not, multiply it by $A - 2m\sqrt u$.
+++ Ours
If $m < 0$, exchange the two sums. The sums are positive and different, so $E \neq 0$. And $F = E\,(m + \sqrt u + \sqrt v) = (m + \sqrt u)^2 - v = A + 2m\sqrt u$ with $A = m^2 + u - v$. It is not $0$, as the second factor is positive.

If $m = 0$ or $\sqrt u$ is a whole number, then $F$ is a whole number, and $|F| \ge 1$. Otherwise $\sqrt u$ is irrational and $m \neq 0$, so $A - 2m\sqrt u \neq 0$. Then $F\,(A - 2m\sqrt u) = A^2 - 4m^2u$ is a whole number that is not $0$. Now $m < 2N$, $u \le 4N^2$ and $v \le 4N^2$. So $|A| \le 8N^2$ and $2m\sqrt u \le 8N^2$, and $|F| \ge \frac1{16N^2}$. This holds in all cases.

Further $m + \sqrt u + \sqrt v \le 6N$, so $|E| \ge \frac1{96N^3}$. And $E$ is the difference of the two sums times their sum, which is at most $4\sqrt N$. This gives the law.
:::

For numbers up to $100$ the bound is about $2.6 \cdot 10^{-10}$. So if the two sums agree within $10^{-10}$, they are equal, and the machine may stop. Calculating can *prove* equality, because of the gap.

## Adding from the left

Now take two numbers about which nothing is known except their digits, which come one after the other for as long as you like. Is there still a gap? Add them as at school. But at school one begins at the right, and these digits have no right end. So begin at the left.

:::try thirds
The first number begins with $0.3333333$ and the second with $0.6666666$. Show that there is no way to write down even the digit before the point of the sum, as long as it goes on like this.
+++ A hint
Suppose that after some number of digits you write $0$. Let somebody who does not like you choose the digits that come next.
+++ Ours
Suppose that you decide after $k$ digits of each number. The digits that you have read add up to $1 - 10^{-k}$. If you write $0$, the next digits are $4$ and $7$, and then only zeros come. They add $11 \cdot 10^{-k-1}$, so the sum is $1 + 10^{-k-1}$. No number that begins with $0$ before the point is so large. If you write $1$, then only zeros come, and the sum is $1 - 10^{-k}$, less than $1$.
:::

So *adding cannot be done* with decimal digits from the left. It is not a question of time. The trouble is not that the sum is unknown: it is known as well as one likes, up to $10^{-k}$. The trouble is the writing. In the decimal system there is a border at $1$, and whoever stands too close to a border cannot say on which side they are.

The cure is to let the borders overlap. Use the digits from $-6$ to $6$, and write $\bar4$ for $-4$. Then $0.7$ can also be written as $1.\bar3$, and many numbers have several names.

:::try names
Show that every number $x$ with $|x| \le \frac12$ is $0.x_1x_2x_3\dots$ with digits between $-5$ and $5$.
+++ A hint
Multiply by $10$ and take the nearest whole number.
+++ Ours
$10x$ lies between $-5$ and $5$. Let $x_1$ be a whole number nearest to it, between $-5$ and $5$. Then the rest $10x - x_1$ has at most the size $\frac12$ again, and one goes on. After $n$ steps the digits so far miss $x$ by at most $\frac12 \cdot 10^{-n}$.
:::

:::law Adding from the left
With the digits from $-6$ to $6$ one can add from the left. Each digit of the sum depends only on the digits of the two numbers at the same place and at the next one.
:::

:::try carry
Prove it. At each place let $s = x_i + y_i$, a number from $-12$ to $12$. Write $s = 10t + r$ with $t = -1$, $0$ or $1$. How must one choose $t$, so that the transfer from the next place can always be taken in?
+++ A hint
The transfer from the right is $-1$, $0$ or $1$. So how large may $r$ be?
+++ Ours
We want $|r| \le 5$. Take $t = 0$ for $|s| \le 5$, $t = 1$ for $s \ge 6$ and $t = -1$ for $s \le -6$. For $s$ from $6$ to $12$ the number $r = s - 10$ lies between $-4$ and $2$, and on the other side it is the same with opposite signs.

Now the digit of the sum is $r$ plus the transfer from the next place. Its size is at most $6$, so it is allowed, and nothing is passed on further. So one needs the two places $i$ and $i + 1$, and no others.
:::

:::piece carry
:::

*Read more digits of the two numbers.* Above are the digits of the sum that are certain in the usual way of writing, and below the same with signs.

Negative digits are old. John Colson [described](https://en.wikipedia.org/wiki/Signed-digit_representation) how to calculate with them in 1726, and Cauchy wrote about them in 1840, in a paper on ways to avoid errors. In 1961 Algirdas Avizienis proposed them [for fast addition](https://cr.yp.to/bib/entries.html#1961/avizienis) in machines. All places can be added at the same time, since no carry runs through the whole number.

## A question too many

So the right way of writing helps with adding. Does it help with every question? For example: is this number $0$? Is it larger than $\frac13$?

:::try questions
Somebody has a rule. It reads the signed digits of a number between $-\frac12$ and $\frac12$, one after the other. After finitely many of them it always stops and answers *yes* or *no*. For two names of the same number it gives the same answer. Show that it gives the same answer for *all* numbers.
+++ A hint
Let the rule answer after $k$ digits of $x$. Which other numbers have a name with the same first $k$ digits?
+++ Another hint
If it says *yes* at one place and *no* at another, halve the interval again and again.
+++ Ours
Take for $x$ the digits from $-5$ to $5$ with the nearest whole numbers. After $k$ digits the rest, multiplied by $10^k$, has at most the size $\frac12$. Let $y$ be a number between $-\frac12$ and $\frac12$ with $|x - y| \le \frac16 \cdot 10^{-k}$. With the same $k$ digits its rest has at most the size $\frac12 + \frac16 = \frac23$. And such a rest can be written with digits up to $6$: ten times it is at most $\frac{20}3$, and if one takes the nearest whole number from $-6$ to $6$, again at most $\frac23$ remains. So $y$ has a name that begins with the same $k$ digits, and it gets the same answer as $x$. So around each number there is a small interval with a single answer.

Suppose that the answers at two numbers are different. Halve the interval between them. For one of the halves the answers at the ends are different again. Go on with this half. The intervals shrink to one number $z$. Around $z$ there is a small interval with a single answer, and it contains one of our intervals with two answers. That cannot be.
:::

So from approximations alone one can answer no question about a real number, except those whose answer is always the same. One can answer "larger than $0.3$ or smaller than $0.4$?", if in between both answers are allowed. Again the borders have to overlap. A sharp question needs a promise. For the two sums of roots there was one.

With digits from the *right* the world looks different. Is the number divisible by $7$? One look at its last digit in base seven answers this, for infinitely many numbers at once. And adding begins at the end where the digits begin.

:::try zero
Is there, for numbers with digits to the left, a rule that finds out after finitely many digits whether the number is $0$?
+++ Ours
No. Suppose that it reads the digits $0, 0, 0, \dots$ and after $k$ of them says *yes*. Then it says *yes* for $7^k$ too, if seven is the base. And if it never says anything, it is no rule. So here some sharp questions have an answer, but equality with $0$ is not one of them.
:::

:::found
- Where there is a gap, calculating can prove that two numbers are equal
- With the usual digits one cannot even add from the left, and with digits that overlap one can
- From approximations alone no question with two answers can be decided for all real numbers
:::

# Your turn
@ How many digits do you need?

In each problem two things are to be found: how near one is, and what is promised.

## Four problems

:::try eighty
**Exactly four fifths.** A basketball player hits less than $80$ per cent of all free throws at the beginning of the season and more than $80$ per cent at the end. Show that at some moment it was *exactly* $80$ per cent. For which other numbers is this true? Is it also true if the share goes down?
+++ A hint
With a throw that hits, $\frac ab$ becomes $\frac{a + 1}{b + 1}$. Suppose that $\frac45$ is jumped over, and multiply out.
+++ Ours
Suppose $\frac ab < \frac45 < \frac{a + 1}{b + 1}$. Then $5a < 4b$ and $4b + 4 < 5a + 5$. So $5a < 4b < 5a + 1$. Between two neighbouring whole numbers there is no other. So $\frac45$ cannot be jumped over.

For $\frac{k - 1}k$ it is the same calculation: $ka < (k - 1)b < ka + 1$. For every other share $\frac pq$ in lowest terms with $0 < p < q - 1$ it is false. One needs $qa < pb < qa + (q - p)$. Since $q - p \ge 2$, it is enough that $pb = qa + 1$, and this has solutions with $b > a \ge 0$, since $p$ and $q$ have no common divisor. (A solution can be made larger by $q$ in $b$ and $p$ in $a$, and then $b > a$ is clear.)

If the share goes down, hits and misses change their roles. The share of the misses goes up, and it cannot jump over $\frac{k - 1}k$. So going down one cannot jump over $\frac1k$. Over $\frac45$ one can: from $\frac56$, which is more than $80$ per cent, one miss leads to $\frac57$, which is less.
:::

:::try twosevenths
**Two neighbours.** A fraction has a numerator and a denominator of size at most $700$. In the sense of the last digits it ends in $142857$. Another one of this kind ends in $142858$. Which fractions are they? Why is there no doubt?
+++ A hint
Multiply by $7$.
+++ Ours
$7 \cdot 142\,857 = 999\,999$, and this is $-1$ for the last six digits. So the first fraction is $-\frac17$. The second is larger by $1$, so it is $\frac67$. Test: $7 \cdot 142\,858 = 1\,000\,006$. There is no doubt, because $2 \cdot 700^2 = 980\,000$ is less than $10^6$.
:::

:::try everyprime
**Two homes at every prime.** Let $p$ be an odd prime. Find a list of fractions that goes to a fraction $y$ in the usual sense and to $-y$ in the sense of $p$.
+++ A hint
For $7$ it was $4$ and $3$, with $4 + 3 = 7$. For $5$ one would try $3$ and $2$. But $\frac94 - 1$ is larger than $1$.
+++ Another hint
Use a high power of $p$.
+++ Ours
Let $a = \frac{p^k + 1}2$ and $b = \frac{p^k - 1}2$. These are whole numbers with $a + b = p^k$ and $a - b = 1$. Put $x = \frac{a^2}{b^2} - 1 = \frac{p^k}{b^2}$. For large $k$ it is less than $1$, since $b^2$ is about $\frac{p^{2k}}4$. And $p$ does not divide $b$, as $2b = p^k - 1$.

Now take the sums $S_n(x)$. As before $(S_n - \frac ab)(S_n + \frac ab)$ is at most $x^{n+1}$ in size, and its numerator is divisible by $p^{n+1}$. Since $S_n \ge 0$ and $\frac ab > 1$, the list goes to $\frac ab$ in the usual sense. And $S_n$ is $1$ plus a fraction with a numerator divisible by $p$. So $S_n - \frac ab$ is $1 - \frac ab = -\frac1b$ plus such a fraction, and contains no $p$. So the list goes to $-\frac ab$ in the sense of $p$.
:::

:::try lengths
**A connection between two numbers.** Two numbers $x$ and $y$ begin with $0.4771$ and $0.6021$. From these digits $8y - 8x = 1.0000$, as exactly as one can wish. Is that evidence? To judge it, show first: for *any* two numbers $x$ and $y$ there are whole numbers $a, b$ of size at most $10$, not both $0$, for which $ax + by$ differs from a whole number by at most $\frac1{121}$. Then find out: $x$ and $y$ are the logarithms of $3$ and $4$ to the base ten.
+++ A hint
Look at the numbers $ax + by$ with $a$ and $b$ from $0$ to $10$, and only at what stands after the point.
+++ Another hint
If $8y - 8x = 1$ were true, which equation between whole numbers would it give?
+++ Ours
There are $121$ pairs $(a, b)$. Lay the parts after the point on a circle of length $1$. Then for two different pairs they are at most $\frac1{121}$ apart. The difference of the two pairs has entries between $-10$ and $10$, not both $0$, and it gives what was claimed. So an error of a hundredth is no news.

An error that one cannot see with four digits is more surprising. Yet it is an accident. From $8\log4 - 8\log3 = 1$ would follow $4^8 = 10 \cdot 3^8$, but $65\,536$ is not $65\,610$. With more digits one sees it too: $8y - 8x = 0.99951\ldots$ And no other whole numbers help. From $a\log3 + b\log4 = c$ would follow $3^a4^b = 10^c$. The prime $5$ stands only on the right, so $c = 0$, and then $a = b = 0$.
:::

## Still open

- **How many digits of $e^x$?** A calculator should print $e^x$ rounded correctly. If $x \neq 0$ is a fraction, then $e^x$ [is irrational](A:nt.transc.values), so it never lies on a border between two printed numbers, and some number of digits is enough. But how many? For numbers with $113$ binary digits one expects that a little more than twice as many are always enough. What follows from general theorems is almost three hundred times $113$. In 2026 Nicolas Brisebarre and Guillaume Hanrot [have shown](https://arxiv.org/abs/2606.04858), with a calculation of a few days, that for $x$ between $\frac14$ and $\frac12$ about eleven times $113$ are enough. Nobody has a proof of the expected number.
- **Long ways.** For two sums of two roots the gap is known. For two sums of $k$ roots of numbers up to $N$ the known gaps become small so fast that the number of digits grows like a power of $2$ with the exponent $2k$. Are there always enough digits if their number grows only like a power of $k$ and of the length of $N$? This is [Problem 33](https://topp.openproblem.net/p33) in a list of open problems in geometry. If the answer is yes, a machine can find out in reasonable time which of two ways is the shorter one.

:::answer 3
Without looking at what you wrote before: **How is a number known from its approximations?** What has to be given, besides the list?
:::

:::ours
An approximation never says what a number is. It says where it is, with a certain freedom. To know the number one needs two more things.

The first is the sense of "near". The same list of fractions can go to $\frac43$ and to $-\frac43$. First digits and last digits are two kinds of nearness, and many arguments hold for both, word for word.

The second is a promise: the number is a fraction with a small denominator, or it solves an equation with small coefficients, or it is one of two sums of roots. Then there is a gap between all numbers that come into question, because a whole number other than $0$ is at least $1$. *As soon as the error is smaller than the gap, the approximation is the number.* Without a gap there is no last digit. Then one can still calculate with the number, as well as one likes, but one cannot decide a sharp question about it.

And where nobody promises anything, digits can still make a guess. Its weight is the number of digits that it did not need.
:::

:::found
- Error smaller than gap: this turns an approximation into a proof
- The gap comes from whole numbers, and it exists for first digits and for last digits
- Without a gap one can add and multiply, but not decide
:::
