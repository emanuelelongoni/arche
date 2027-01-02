title: One child each
question: When may a limit pass through an integral?
design: limit-integral
needs: limits of sequences and sums of series; the integral of a continuous function and substitution; chances and averages of finitely or countably many cases; logarithm and exponential function; sets of length zero by name; R:dev.ana.measure.monotone.sorted-coins; R:dev.ana.measure.dominated.moving-block
colour: #00574b
form: chapters

# One child each
@ Where does the one go?

On an island every grown-up has a rare family name. When people think about children, they toss a coin. Heads: a child, and they toss again. Tails: that is enough. Every child gets the name of the one who tossed for it, and later does the same. So with the chance $\frac12$ somebody has no child, with $\frac14$ one, with $\frac18$ two, and so on.

:::try average
How many children does one person have on average?
+++ A hint
How often does one toss on average until tails comes? Or split by the first toss.
+++ Ours
Let $m$ be the average. With the chance $\frac12$ there is no child. Otherwise there is one, and then the tossing begins anew. So $m = \frac12(1 + m)$, and $m = 1$. (The sum $\frac14 + \frac28 + \frac3{16} + \dots$ converges, so there is such a number $m$.)
:::

One child each. So on average the number of people on the island stays the same. Start with $400$ people who all have different names, and look at the names.

:::piece names
:::

*Let the generations pass.* Each square is one of the $400$ names, and the disc in it shows how many people bear it.

After fifty generations nearly all names are gone. But the island is not empty. A few names are everywhere.

:::try alive
How large is the chance that a name still exists in the generation $n$? The first person is the generation $0$.
+++ A hint
Let $d_n$ be the chance that the name is gone in the generation $n$. Suppose the first person has $k$ children. What must happen in each of the $k$ branches?
+++ Another hint
You get $d_n = \frac12 + \frac14d_{n-1} + \frac18d_{n-1}^2 + \dots$, and this is a geometric series.
+++ Ours
The name is gone in the generation $n$ if each of the $k$ children begins a branch that is gone after $n - 1$ generations. These branches know nothing of each other. So with $k$ children the chance is $d_{n-1}^k$, and
$$d_n = \frac12\left(1 + \frac{d_{n-1}}2 + \frac{d_{n-1}^2}4 + \dots\right) = \frac1{2 - d_{n-1}} .$$
From $d_0 = 0$ we get $\frac12, \frac23, \frac34$, and in general $d_n = \frac n{n+1}$, because $\frac1{2 - \frac{n-1}n} = \frac n{n+1}$. So the name still exists with the chance $\frac1{n+1}$.
:::

Each name dies out. The chance that it lives for ever is at most $\frac1{n+1}$ for every $n$, so it is $0$. And still the average number of people who bear it is $1$ in each generation, since everybody is replaced by one child on average.

Say this as a statement about functions. Let $x$ be a complete history of one name: who had how many children, in all generations. Let $f_n(x)$ be the number of people with this name in the generation $n$. For almost every history the numbers $f_n(x)$ become $0$ and stay $0$. So the limit is $f = 0$. The average of $f_n$ is $1$, and the average of the limit is $0$.

An average is an integral. One takes each value, multiplies it by the size of the set on which it is taken, and adds. The sizes here are chances. In the same way the integral over an interval adds values times lengths, and a sum adds values times numbers of things. In all these cases we write $\int f$, and for the size of a set $A$ we write $|A|$.

:::read R:dev.ana.measure.monotone.sorted-coins | What if one cuts the values and not the domain?
Count the coins in a purse by sorting them. This is the integral that we use here.
:::

So $\int f_n = 1$ for all $n$, and $\int f = 0$. Where has the one gone?

:::try survivors
Take only the histories in which the name still exists in the generation $n$. How many people bear it on average?
+++ Ours
All histories together give the average $1$, and those in which the name is gone contribute $0$. The others have the chance $\frac1{n+1}$. So on them the average is $n + 1$.
:::

The one is still there. But it sits on a smaller and smaller set of histories, in the form of larger and larger numbers. Whoever looks at a single history does not see it any more.

## Everybody who ever bore the name

:::try total
Add up all people who ever bear the name: $T = f_0 + f_1 + f_2 + \dots$ For almost every history this is a finite number. What is the average of $T$? And how many generations does a name exist on average?
+++ A hint
The sums $f_0 + \dots + f_n$ increase with $n$.
+++ Ours
The average of $f_0 + \dots + f_n$ is $n + 1$. Since $T$ is larger than each of these sums, its average is larger than every number. It is infinite.

The number of generations is the sum of the functions that are $1$ if the name exists in the generation $n$, and $0$ otherwise. Their averages are $\frac1{n+1}$, and $1 + \frac12 + \frac13 + \dots$ grows beyond every bound. So this average is infinite as well.
:::

Each single name exists for finitely many generations, and the average of these numbers is infinite. There is nothing wrong with it. Here we exchanged a limit and an integral for the first time, and it was safe.

:::law Growing functions
Let $0 \le f_1 \le f_2 \le f_3 \le \dots$ be measurable functions, and let $f$ be their limit, where the value $\infty$ is allowed. Then $\int f_n \to \int f$, also if this is $\infty$.
:::

This is [the theorem on increasing limits](A:ana.measure.monotone). Functions that only grow can hide nothing. In particular one may integrate a series term by term if no term is negative.

## It was not the coin

:::try every
Suppose that people decide in another way, but all in the same way and independently of each other. The chance of $k$ children is $p_k$, the average is $1$, and it is not certain that everybody has exactly one child. Show that the name dies out with certainty.
+++ A hint
Now $d_n = g(d_{n-1})$ with $g(s) = p_0 + p_1s + p_2s^2 + \dots$ The $d_n$ increase. What does their limit $d$ satisfy?
+++ Another hint
Compare $s^k$ with $1 + k(s - 1)$.
+++ Ours
The numbers $d_n$ increase and are at most $1$, so they have a limit $d$. As $g$ is continuous on $[0, 1]$, we have $g(d) = d$.

For $0 \le s < 1$ we have $s^k \ge 1 + k(s - 1)$, since the curve $s^k$ lies over its tangent at $s = 1$, and for $k \ge 2$ it lies strictly over it. Multiply by $p_k$ and add. The right sides give $1 + (s - 1) = s$, as the $p_k$ have the sum $1$ and the average is $1$. So $g(s) \ge s$. Some $p_k$ with $k \ge 2$ is positive, for otherwise the average $1$ would force $p_1 = 1$. Hence $g(s) > s$ for all $s < 1$, and $d = 1$.
:::

Francis Galton asked in 1873, in a journal for teachers, what becomes of family names, and Henry William Watson answered him. Irénée-Jules Bienaymé had already published the answer in 1845.

:::answer 0
A first answer, however rough. **When may a limit pass through an integral?**
:::

# Under one roof
@ What keeps the mass from getting away?

Draw the function $f_n$ of the names. Put the histories side by side on the interval $[0, 1]$, those with the largest numbers first. Then $f_n$ is a staircase that goes down to $0$ at the place $\frac1{n+1}$. Its area is $1$.

:::piece roof
:::

*Let the generations pass, and put in a roof.* The area under the roof is the average if every number above $M$ is replaced by $M$.

However high the roof is, in the end nearly nothing is left under it. The part under it is at most $M$ high and $\frac1{n+1}$ wide. Whoever wants to lose mass here must carry it up beyond every roof. What if one roof is over all functions?

:::law Under one roof
Let the whole space have a finite size. Let $f_1, f_2, \dots$ be measurable functions with $|f_n| \le M$ for one number $M$ and all $n$. If $f_n(x) \to f(x)$ for almost every $x$, then $\int|f_n - f| \to 0$, and so $\int f_n \to \int f$.
:::

*Measurable* means that the sets $\{f_n > t\}$ have sizes, so that one can speak about integrals at all. *Almost every* means: for all $x$ outside a set of size $0$.

:::try patience
Prove it. For each $x$ one has to wait for some time, until the values are good and stay good. Sort the $x$ by the time they need.
+++ A hint
Choose $\varepsilon > 0$. Let $A_m$ be the set of all $x$ for which $|f_n(x) - f(x)| \le \varepsilon$ for *all* $n \ge m$. What happens to these sets when $m$ grows?
+++ Ours
The sets $A_1 \subseteq A_2 \subseteq \dots$ grow, and together they contain almost every $x$. So their sizes tend to the size of the whole space, and the size of the rest $R_m$ tends to $0$.

For $n \ge m$ the difference $|f_n - f|$ is at most $\varepsilon$ on $A_m$ and at most $2M$ on $R_m$, up to a set of size $0$. So $\int|f_n - f| \le \varepsilon|X| + 2M|R_m|$, where $|X|$ is the size of the whole space. Choose first $\varepsilon$, then $m$, and this is as small as we like. Finally $\left|\int f_n - \int f\right| \le \int|f_n - f|$.
:::

Look what was used: the sizes of growing sets tend to the size of their union. Nothing else. All points need not be ready at the same time, they only have to be ready in the end. And the few late ones cannot do much harm, because of the roof.

## A roof that is not flat

If the whole space is infinitely large, a flat roof does not help. A block of height $1$ can walk away along the line, and at each point the value is $0$ in the end. Or it can become flat, $\frac1n$ high and $n$ wide.

:::read R:dev.ana.measure.dominated.moving-block | What are the three theorems?
A block of area $1$ escapes upwards, sideways, or by becoming flat. What stops all three?
:::

The roof must have a finite area itself. Then it may have any shape.

:::law Any roof of finite area
Let $f_1, f_2, \dots$ be measurable functions, and let $g \ge 0$ be a function with a finite integral, with $|f_n| \le g$ for all $n$. If $f_n(x) \to f(x)$ for almost every $x$, then $\int|f_n - f| \to 0$, and so $\int f_n \to \int f$.
:::

:::try scales
This looks like more than the theorem before. But it is the same theorem, with other scales. Find them.
+++ A hint
Where $g$ is $0$, all functions are $0$. Elsewhere divide by $g$. What must the size of a set be now?
+++ Ours
Give each set $A$ the new size $\int_Ag$, the area of the roof over $A$. The whole space now has the finite size $\int g$. This is a size in the full sense: for growing sets it tends to the size of the union, by the theorem on growing functions.

Where $g(x) > 0$, let $h_n = \frac{f_n}g$ and $h = \frac fg$. Then $|h_n| \le 1$, and $h_n \to h$ at almost every point. So the theorem with the flat roof says that the integral of $|h_n - h|$ with the new sizes tends to $0$. But this integral is $\int|h_n - h|\,g = \int|f_n - f|$.
:::

So [the theorem on dominated convergence](A:ana.measure.dominated) is only the theorem on waiting, if each place counts as much as the roof over it is high.

## Put a roof on it

:::try largest
Let $f$ be continuous on $[0, 1]$. What is the limit of $\int_0^1nx^{n-1}f(x)\,dx$? (This is the average of $f$ at the largest of $n$ numbers that are chosen at random in $[0, 1]$.)
+++ A hint
The functions $nx^{n-1}$ have the area $1$ and tend to $0$ for $x < 1$. There is no roof of finite area. Choose another variable in which there is one.
+++ Ours
With $u = x^n$ the integral becomes $\int_0^1f\left(\sqrt[n]u\right)du$. Now there is a flat roof, the largest value of $|f|$. And $\sqrt[n]u \to 1$ for every $u > 0$. So the limit is $f(1)$.

In the variable $x$ everything was pressed together at the right end. In the variable $u$ each part keeps its place.
:::

Remember this trick. The mass had not vanished. We had looked at it on the wrong scale.

## Exactly when

A roof is enough. But it is not necessary: there are functions that need higher and higher roofs, and still nothing gets lost, because there is little above the roof. This is the whole truth, if the space has a finite size.

:::law Little above the roof
Let the whole space have a finite size. Let $f_n \ge 0$ be functions with finite integrals, and let $f_n(x) \to f(x)$ for almost every $x$, where $f$ has a finite integral too. Then $\int f_n \to \int f$ holds exactly if for each $\varepsilon > 0$ there is one height $M$ such that for all $n$ the part of $f_n$ above the height $M$ has an area of at most $\varepsilon$.
:::

:::try above
Prove both directions.
+++ A hint
Cut off everything above $M$. The cut functions $\min(f_n, M)$ are under one roof.
+++ Ours
The cut functions tend to $\min(f, M)$, so for each fixed $M$ their integrals converge to $\int\min(f, M)$. Let $a_n(M) = \int f_n - \int\min(f_n, M)$ be the area above $M$, and $a(M)$ the one for $f$. By the theorem on growing functions $a(M) \to 0$ for $M \to \infty$, and for each fixed $n$ also $a_n(M) \to 0$.

Let the areas $a_n(M)$ all be at most $\varepsilon$ for a suitable $M$. Make $M$ larger until $a(M) \le \varepsilon$ too. Then $\int f_n$ and $\int f$ differ from the integrals of the cut functions by at most $\varepsilon$, and for large $n$ they differ from each other by at most $3\varepsilon$.

Let now $\int f_n \to \int f$. Then $a_n(M) \to a(M)$ for each $M$. Choose $M$ with $a(M) < \varepsilon$. For all $n$ from some place on we have $a_n(M) < \varepsilon$. The finitely many others each need a higher roof, and the highest one is good for all.
:::

With the names the area above each height $M$ tends to $1$. All is above, in the end.

:::found
Mass that gets lost goes up beyond every roof, or away to where the space is infinitely large. One roof of finite area stops both. To prove it one sorts the points by how long one has to wait for them.
:::

# The account
@ If something gets lost, how much is it?

Suppose there is no roof, and the functions converge at almost every point. What can still be said?

:::try loss
Let $f_n \ge 0$, let $f_n(x) \to f(x)$ for almost every $x$, and let $\int f$ be finite. Show that in the limit the integrals cannot be smaller than $\int f$: for each $\varepsilon > 0$ we have $\int f_n \ge \int f - \varepsilon$ from some $n$ on.
+++ A hint
Is there a function that can serve as a roof for a *part* of $f_n$?
+++ Ours
Take $f$ itself as the roof. The functions $\min(f_n, f)$ lie between $0$ and $f$ and tend to $f$. So $\int\min(f_n, f) \to \int f$. And $\int f_n \ge \int\min(f_n, f)$.
:::

So mass can disappear in the limit, but it cannot appear. This is [Fatou's lemma](A:ana.measure.fatou), and it holds if $\int f$ is infinite too.

Now keep the account. We know the masses $\int f_n$ and $\int f$. Suppose that they match: nothing is lost. Could $f_n$ and $f$ still be different in the mean, one part too much here and too little there?

:::law No loss, no difference
Let $f_n \ge 0$ be functions with finite integrals, $f_n(x) \to f(x)$ for almost every $x$, and $\int f_n \to \int f$, which is finite. Then $\int|f_n - f| \to 0$.
:::

:::try match
Prove it.
+++ A hint
Look first only at the places where $f_n$ is too small. How much can be missing there?
+++ Ours
Let $m_n = f - \min(f_n, f)$ be what is missing. We have just seen that $\int m_n \to 0$. What is too much is $f_n - \min(f_n, f)$, with the integral $\int f_n - \int f + \int m_n$, and this tends to $0$ as well. And $|f_n - f|$ is the sum of what is missing and what is too much.
:::

The theorem has the name of Henry Scheffé, who published it in 1947 for chances. Frigyes Riesz had a more general form in 1928. It works without a single estimate, and that is what makes it pleasant to use.

:::try misprints
A book has $n$ letters. Each is wrong with the chance $\frac cn$, independently of the others, where $c > 0$ is fixed. What does the chance of exactly $k$ misprints tend to? And is there *one* error that is good for all questions about the number of misprints, such as "is it odd", "is it a prime", "is it above $100$"?
+++ A hint
The chance is $\binom nk\left(\frac cn\right)^k\left(1 - \frac cn\right)^{n-k}$. For the second question, the space consists of the numbers $0, 1, 2, \dots$, each of size $1$.
+++ Ours
For fixed $k$ we have $\binom nk\frac1{n^k} \to \frac1{k!}$ and $\left(1 - \frac cn\right)^{n-k} \to e^{-c}$. So the chance tends to $q_k = e^{-c}\frac{c^k}{k!}$.

The chances for $n$ letters have the sum $1$, and the $q_k$ have the sum $e^{-c}e^c = 1$. Nothing is lost. So the theorem says that the sum of all differences, over all $k$, tends to $0$. For each set $K$ of numbers the chance that the number of misprints is in $K$ is wrong by at most this sum. So there is one error for all questions.
:::

## What ran away

Now let something be lost. Take a hill $f$ that stays where it is, and a second hill that runs away. Together they are $f_n$. How much is $f_n$, how much is left, and how much has gone?

:::piece account
:::

*Let the second hill run.* It can go sideways, or become narrow and high. Choose also which power of the height is counted.

While the two hills overlap, the account is not right. In the end it is. For areas this is clear if nothing is negative. But it also holds for squares, where $(a + b)^2$ is not $a^2 + b^2$, and for every other power.

:::law The account
Let $p > 0$. Let $f_n(x) \to f(x)$ for almost every $x$, and suppose that the integrals $\int|f_n|^p$ have a common bound. Then
$$\int|f_n|^p - \int|f_n - f|^p \;\to\; \int|f|^p .$$
:::

:::try once
Prove it for $p = 1$.
+++ A hint
By how much can $|f_n|$ and $|f_n - f|$ differ at one point?
+++ Ours
By at most $|f|$. So the functions $|f_n| - |f_n - f|$ have the roof $|f|$. Its area is finite: by Fatou's lemma it is at most the common bound of the $\int|f_n|$. At almost every point $|f_n| - |f_n - f| \to |f|$. So the integrals converge to $\int|f|$.
:::

What ran away is the difference $f_n - f$, which tends to $0$ at almost every point. The law says: what is there is, in the limit, the sum of what stays and what has run away. For other $p$ there is no such simple roof, but nearly.

:::try powers
For $\varepsilon > 0$ there is a number $C_\varepsilon$ such that for all real numbers $a$ and $b$
$$\Big||a + b|^p - |a|^p\Big| \le \varepsilon|a|^p + C_\varepsilon|b|^p .$$
Show this first. Then prove the law for all $p$.
+++ A hint
For $b \ne 0$ divide by $|b|^p$, and let $s = \frac ab$. What happens if $|s|$ is large?
+++ Another hint
Put $a = f_n - f$ and $b = f$. Which part of the error has a roof?
+++ Ours
If $b = 0$, the left side is $0$. Otherwise we need $\big||s+1|^p - |s|^p\big| \le \varepsilon|s|^p + C_\varepsilon$. For $|s| \to \infty$ the quotient of $|s + 1|^p$ and $|s|^p$ tends to $1$. So there is $S$ such that for $|s| \ge S$ the left side is at most $\varepsilon|s|^p$. For $|s| \le S$ it is at most $C_\varepsilon = (S + 1)^p$.

Let $r_n = f_n - f$ and $e_n = \big||f_n|^p - |r_n|^p - |f|^p\big|$. We want $\int e_n \to 0$. The inequality gives $e_n \le \varepsilon|r_n|^p + (C_\varepsilon + 1)|f|^p$. Let $w_n$ be the part of $e_n$ that is above $\varepsilon|r_n|^p$. It has the roof $(C_\varepsilon + 1)|f|^p$, whose integral is finite by Fatou's lemma, and $w_n \to 0$ at almost every point. So $\int w_n \to 0$.

And $e_n \le \varepsilon|r_n|^p + w_n$. The integrals of $|r_n|^p$ have a common bound $B$, since $|f_n - f|^p \le 2^p\left(|f_n|^p + |f|^p\right)$. So from some $n$ on $\int e_n \le 2\varepsilon B + \varepsilon$. This holds for every $\varepsilon > 0$.
:::

Haïm Brezis and Elliott Lieb found this in 1983.

## Half a winner

What is such an account good for? Often one looks for the best function of some kind. There are functions that come closer and closer to the best possible value. But does anything reach it? A part of them could run away on the journey, and the limit would be only half a winner.

Here is a typical case. Let $T$ be a linear map that makes of each function $f$ with a finite $\int f^2$ a function $Tf$, and suppose
$$\int(Tf)^4 \le S\left(\int f^2\right)^2$$
with a number $S > 0$, the smallest one for which this is true for all $f$. Is there a function $f \ne 0$ with equality? Take functions $f_n$ with $\int f_n^2 = 1$ that do better and better, $\int(Tf_n)^4 \to S$. Suppose that they converge, $f_n \to f$ and $Tf_n \to Tf$ at almost every point.

:::try winner
Show that only two things can happen: everything runs away, $\int f^2 = 0$, or nothing at all. And in the second case $f$ is a winner.
+++ A hint
Let $m = \int f^2$. What is the limit of $\int(f_n - f)^2$? Keep two accounts, one with $p = 2$ and one with $p = 4$.
+++ Another hint
What can one say about $m^2 + (1 - m)^2$?
+++ Ours
The account with $p = 2$ says $\int(f_n - f)^2 \to 1 - m$. In particular $0 \le m \le 1$. The account with $p = 4$, for $Tf_n$, says that $\int(Tf_n)^4 - \int(T(f_n - f))^4 \to \int(Tf)^4$. Both integrals of fourth powers on the right side of
$$S = \int(Tf)^4 + \lim\int(T(f_n - f))^4$$
can be estimated by the inequality, so $S \le Sm^2 + S(1 - m)^2$. But $m^2 + (1 - m)^2 = 1 - 2m(1 - m)$ is smaller than $1$ if $0 < m < 1$. So $m = 0$ or $m = 1$.

If $m = 1$, then $\int(f_n - f)^2 \to 0$, so the last limit is $0$ and $\int(Tf)^4 = S$. With $\int f^2 = 1$ this is equality.
:::

Two separate parts are worth less than one whole. So nobody who wants to win breaks into pieces. What remains is the danger that everything runs away, and against this one often has a simple remedy: push each $f_n$ back to the middle.

:::answer 1
What would you say now? **When may a limit pass through an integral?**
:::

# Birthdays
@ What does one see through a magnifying glass?

People enter a room one after the other. How many must come until somebody has the same birthday as one who is there already? Let a year have $n$ days, all with the same chance. The number $T$ of people who must come is random. What is its average?

:::try birthdays
Show that the average of $T$ is $\displaystyle\int_0^\infty\left(1 + \frac xn\right)^ne^{-x}\,dx$.
+++ A hint
The average of a whole number that is never negative is the sum of the chances that it is larger than $0$, larger than $1$, larger than $2$, and so on. And $\int_0^\infty x^ke^{-x}\,dx = k!$.
+++ Ours
$T > k$ means that the first $k$ people have different birthdays. The chance is $\frac nn\cdot\frac{n-1}n\cdots\frac{n-k+1}n$, and this is $\binom nk\frac{k!}{n^k}$. It is $0$ for $k > n$. So the average is the sum of the numbers $\binom nk\frac{k!}{n^k}$ for $k$ from $0$ to $n$.

In the integral multiply out the power. The term $\binom nk\frac{x^k}{n^k}e^{-x}$ has the integral $\binom nk\frac{k!}{n^k}$.
:::

For a large $n$, what is this integral? At each fixed $x$ the function tends to $e^xe^{-x} = 1$. So the integral becomes infinite. But how fast? One has to look at the function at the right scale.

:::piece window
:::

*First let $n$ grow. Then look through the glass, which divides the distance by $\sqrt n$.*

:::try glass
Put $x = t\sqrt n$. Then the average is $\sqrt n\int_0^\infty h_n(t)\,dt$ with $h_n(t) = \left(1 + \frac t{\sqrt n}\right)^ne^{-t\sqrt n}$. What does $h_n(t)$ tend to, for a fixed $t$?
+++ A hint
Take the logarithm. We have $\ln(1 + u) = u - \frac{u^2}2 + \dots$ More exactly: $u - \ln(1 + u) = \int_0^u\frac{v}{1+v}\,dv$.
+++ Ours
With $v = su$ we get $u - \ln(1 + u) = u^2\int_0^1\frac s{1 + su}\,ds$. Put $u = \frac t{\sqrt n}$ and multiply by $n$. Then
$$h_n(t) = e^{-t^2c_n}, \qquad c_n = \int_0^1\frac s{1 + \frac{st}{\sqrt n}}\,ds .$$
For $n \to \infty$ the number $c_n$ tends to $\int_0^1s\,ds = \frac12$. So $h_n(t) \to e^{-t^2/2}$.
:::

The bell curve. To carry the limit through the integral we need a roof.

:::try canopy
Find one roof of finite area for all $h_n$ on $[0, \infty)$.
+++ A hint
For fixed $t$, is $c_n$ increasing or decreasing in $n$?
+++ Ours
For $t \ge 0$ the denominator becomes smaller when $n$ grows. So $c_n$ increases and $h_n(t)$ decreases. So the first function is above all others: $h_n(t) \le h_1(t) = (1 + t)e^{-t}$. Its area is $2$.
:::

So the average of $T$, divided by $\sqrt n$, tends to $\int_0^\infty e^{-t^2/2}\,dt$. This number is $\sqrt{\frac\pi2}$.

:::try bell
Why? Call the integral $G$, and calculate $G^2$.
+++ A hint
$G^2 = \int_0^\infty\left(\int_0^\infty e^{-(s^2 + t^2)/2}\,dt\right)ds$. Put $t = su$ in the inner integral, and then exchange the order.
+++ Ours
With $t = su$ we get $G^2 = \int_0^\infty\left(\int_0^\infty s\,e^{-s^2(1 + u^2)/2}\,du\right)ds$. Nothing here is negative, so [the order does not matter](A:ana.measure.fubini). Integrate first over $s$: $\int_0^\infty s\,e^{-s^2(1+u^2)/2}\,ds = \frac1{1 + u^2}$. And $\int_0^\infty\frac{du}{1 + u^2} = \frac\pi2$.
:::

For $n = 365$ the formula $\sqrt{\frac{\pi n}2}$ gives $23.9$ people. The exact average is $24.6$. Here $\pi$ is a statement about birthdays, and no circle is in sight.

## The other half

We used only the half with $t \ge 0$. What about the other one?

:::try factorials
We have $n! = \int_0^\infty y^ne^{-y}\,dy$. Put $y = n + t\sqrt n$, and find out how $n!$ grows.
+++ A hint
The result is $n^ne^{-n}\sqrt n$ times an integral of the same $h_n$, now from $-\sqrt n$ on. Find a roof for $t < 0$.
+++ Ours
We have $y^ne^{-y} = n^ne^{-n}\left(1 + \frac t{\sqrt n}\right)^ne^{-t\sqrt n}$ and $dy = \sqrt n\,dt$. So $n! = n^ne^{-n}\sqrt n\int_{-\sqrt n}^\infty h_n(t)\,dt$.

For $-\sqrt n < t < 0$ the denominators $1 + \frac{st}{\sqrt n}$ are below $1$, so $c_n \ge \frac12$ and $h_n(t) \le e^{-t^2/2}$. That is a roof on the left, and we have one on the right. Put $h_n(t) = 0$ for $t \le -\sqrt n$. The limit is $e^{-t^2/2}$ again, and the area is twice as large as before. So
$$\frac{n!}{n^ne^{-n}\sqrt n} \to \sqrt{2\pi} .$$
:::

This is [Stirling's formula](A:ana.series.stirling). The birthdays see the right half of the bell, and the factorials see both. What we did was always the same. A function with a large $n$ in the exponent lives only near the place where it is largest, in a window of the width $\frac1{\sqrt n}$ or $\sqrt n$, and [in this window it looks like a bell](A:ana.asymptotics.laplace). Choose the glass so that the limit is neither $0$ nor $\infty$. Then look for a roof.

:::found
A limit of $0$ or $\infty$ often means that the scale was wrong. With the right scale there is a limit that can be seen, and a roof that carries it through the integral.
:::

# Black, white and grey
@ What is left if the values never settle?

An old newspaper has only one ink. A picture in it consists of black dots on white paper. From a distance one sees grey.

:::piece print
:::

*Make the dots finer. Then move the frame.* In each cell the share of black is the shade of the original at the middle of the cell.

Look at one single point of the paper. With finer and finer dots it is black, white, black, black, white. At no time does it become grey. And still something converges.

Take a strip $[0, 1]$ instead of a sheet, and let $G$ be a continuous function on it with values from $0$ to $1$, the shade. Divide the strip into $n$ equal cells. In each of them blacken a part at the left end, and let its share of the cell be the value of $G$ at the left end of the cell. Let $f_n$ be $1$ where it is black, and $0$ where it is white.

:::law From a distance
For each function $g$ on $[0, 1]$ for which $\int|g|$ is finite we have $\int f_ng \to \int Gg$.
:::

:::try frames
Prove it for continuous $g$. Then for all $g$. You may use that [for each $\varepsilon > 0$ there is a continuous $k$ with $\int|g - k| \le \varepsilon$](A:ana.measure.continuous-dense).
+++ A hint
In a small cell $g$ is almost constant.
+++ Ours
Let $g$ be continuous. Choose $n$ so large that in each cell $g$ and $G$ differ from their values at the left end by at most $\varepsilon$. Let $z$ be the left end of a cell. Replace $g$ by $g(z)$ and $G$ by $G(z)$ there. Then both integrals over this cell become $\frac1nG(z)g(z)$. The mistake in the first one is at most $\frac\varepsilon n$, and in the second one at most $\frac{\varepsilon(1 + L)}n$, where $L$ is the largest value of $|g|$. Add this up over the $n$ cells. The two integrals differ by at most $\varepsilon(2 + L)$.

If $g$ is arbitrary, take $k$. Since $0 \le f_n \le 1$ and $0 \le G \le 1$, both integrals change by at most $\varepsilon$ when $g$ is replaced by $k$.
:::

For $g$ one can take a function that is $1$ on a set $A$ and $0$ elsewhere. So the black part of each set $A$ tends to $\int_AG$. This is the grey that the eye sees. Here the limit passes through *all* integrals, though there is no limit at the points. But one must not ask the wrong questions.

:::try squares
What do $\int f_n^2$ and $\int|f_n - G|$ tend to?
+++ Ours
As $f_n$ is $0$ or $1$, we have $f_n^2 = f_n$. So $\int f_n^2 \to \int G$, and not $\int G^2$.

In a cell with the share $s$ the function $|f_n - s|$ is $1 - s$ on the part $s$ and $s$ on the part $1 - s$, so its mean is $2s(1 - s)$. Therefore $\int|f_n - G| \to \int2G(1 - G)$. This is $0$ only if $G$ is black or white almost everywhere.
:::

An average from a distance forgets how it came about. Whoever squares first and averages then gets another number.

:::try settle
Show: if $0 < G < 1$, the values $f_n(x)$ have a limit for almost no $x$. Not even if one is allowed to leave out as many of the $f_n$ as one likes, for all $x$ the same ones.
+++ A hint
Let $E$ be the set of the $x$ for which the values settle. What values can the limit have there? Look at the black part of $E$.
+++ Ours
Values $0$ and $1$ settle only if they are constant from some place on. So the limit $h$ on $E$ is $0$ or $1$. Let $A$ be the part of $E$ with $h = 1$. On $A$ there is a flat roof, so the integrals $\int_Af_n$ tend to $|A|$. From a distance they tend to $\int_AG$. So $\int_A(1 - G) = 0$, and as $G < 1$, the set $A$ has the length $0$. In the same way for the part with $h = 0$: there $\int_{E \setminus A}G = 0$.

If one leaves out some of the $f_n$, both arguments remain true.
:::

So where the dots would settle, the paper would have to be black or white. If there is a limit at the points and another one from a distance, the two can disagree only on a set of length $0$.

## Waves that become quiet

A wave $\cos nx$ with a large $n$ is also such a print, and its shade is $0$: [fast waves average out](A:ana.fourier.riemann-lebesgue). Over each bounded set $E$ that has a length, $\int_E\cos(nx + \varphi_n)\,dx \to 0$, whatever the shifts $\varphi_n$ are, by the same step from continuous functions to all.

In 1870 somebody who added up waves had to answer a question that looks harmless. Suppose the terms $\rho_n\cos(nx + \varphi_n)$ of a series tend to $0$ for each $x$. Must the heights $\rho_n$ tend to $0$? For different $x$ the cosine might help at different times.

:::law Quiet waves
Let $\rho_n \ge 0$, and let $E$ be a set of positive length. If $\rho_n\cos(nx + \varphi_n) \to 0$ for each $x$ in $E$, then $\rho_n \to 0$.
:::

:::try quiet
Prove it. We may take $E$ bounded.
+++ A hint
If $\rho_n$ does not tend to $0$, then $\rho_n \ge \delta$ for some $\delta > 0$ and infinitely many $n$. What do the cosines do for these $n$?
+++ Another hint
Square. We have $\cos^2\alpha = \frac12 + \frac12\cos2\alpha$.
+++ Ours
For these $n$ we have $|\cos(nx + \varphi_n)| \le \frac1\delta\,\rho_n|\cos(nx + \varphi_n)|$, so the cosines tend to $0$ on $E$, and their squares too. The squares are at most $1$, and $E$ has a finite length. So their integrals over $E$ tend to $0$.

But the integral of the square is $\frac{|E|}2 + \frac12\int_E\cos(2nx + 2\varphi_n)\,dx$, and this tends to $\frac{|E|}2 > 0$. This is a contradiction.
:::

Georg Cantor proved this for an interval by choosing smaller and smaller intervals, and Henri Lebesgue for sets of positive length. The roof makes it an argument of four lines: an integral over all $x$ of $E$ sees at once what no single $x$ can show.

:::answer 2
And now? **When may a limit pass through an integral?**
:::

# Seven times the same
@ How can a pattern hold seven times and then fail?

Somebody calculates integrals. Here $\int_0^\infty$ means the limit of $\int_0^R$ for $R \to \infty$.
$$\begin{aligned}\int_0^\infty\frac{\sin x}x\,dx &= \frac\pi2\\ \int_0^\infty\frac{\sin x}x\cdot\frac{\sin\frac x3}{\frac x3}\,dx &= \frac\pi2\\ \int_0^\infty\frac{\sin x}x\cdot\frac{\sin\frac x3}{\frac x3}\cdot\frac{\sin\frac x5}{\frac x5}\,dx &= \frac\pi2\end{aligned}$$
And so on with $7$, $9$, $11$ and $13$: always $\frac\pi2$. With $15$ the result is
$$\frac\pi2\cdot0.9999999999852\dots$$
David and Jonathan Borwein published this in 2001. Whoever sees these numbers on the screen of a computer will first look for a mistake in the program.

Let us see why, and begin with the first line.

:::try first
Calculate $\int_0^\infty\frac{\sin x}x\,dx$ with fast waves. You may use
$$\frac12 + \cos x + \cos2x + \dots + \cos nx = \frac{\sin\left(n + \frac12\right)x}{2\sin\frac x2} .$$
+++ A hint
Integrate from $0$ to $\pi$. Then replace $2\sin\frac x2$ by $x$. What is the mistake?
+++ Ours
The integral of the left side from $0$ to $\pi$ is $\frac\pi2$, for each $n$. The function $\frac1{2\sin\frac x2} - \frac1x$ on $(0, \pi]$ becomes continuous on $[0, \pi]$ if it gets the value $0$ at $0$. So its product with $\sin\left(n + \frac12\right)x$ has an integral that tends to $0$, since fast waves average out. Therefore
$$\int_0^\pi\frac{\sin\left(n + \frac12\right)x}x\,dx \to \frac\pi2 .$$
With $y = \left(n + \frac12\right)x$ this is $\int_0^R\frac{\sin y}y\,dy$ for $R = \left(n + \frac12\right)\pi$. Between two such places the integral changes by at most $\pi$ divided by the smaller place. So the limit exists for all $R \to \infty$, and it is $\frac\pi2$.
:::

:::try blind
Let $b$ be any real number. What is $\int_0^\infty\frac{\sin bx}x\,dx$?
+++ Ours
For $b > 0$ put $y = bx$. The result is $\frac\pi2$ again. For $b < 0$ it is $-\frac\pi2$, and for $b = 0$ it is $0$.
:::

This integral is almost blind. It does not see how large $b$ is. It only sees on which side of $0$ the number $b$ lies.

## A walk

The other factors are averages:
$$\frac{\sin ax}{ax} = \frac12\int_{-1}^1\cos(axu)\,du .$$
So $\frac{\sin ax}{ax}$ is the average of $\cos(axu)$ over a random number $u$ between $-1$ and $1$.

:::try walk
Let $u_1, \dots, u_n$ be chosen at random and independently from $[-1, 1]$, and let $B = 1 + a_1u_1 + \dots + a_nu_n$. Show that
$$\sin x\cdot\frac{\sin a_1x}{a_1x}\cdots\frac{\sin a_nx}{a_nx}$$
is the average of $\sin Bx$.
+++ A hint
For one factor: $\sin x\cos y = \frac12\left(\sin(x + y) + \sin(x - y)\right)$. What happens to an average over $u$ if $u$ is replaced by $-u$?
+++ Ours
For a fixed $c$ the average of $\sin(cx + axu)$ over $u$ is the same as the average of $\sin(cx - axu)$, as $u$ and $-u$ are equally likely. So it is the average of half their sum, $\sin cx\cos(axu)$, and this is $\sin cx\cdot\frac{\sin ax}{ax}$.

So each step $a_ku_k$ that is added to the number before $x$ gives one factor $\frac{\sin a_kx}{a_kx}$. Begin with $c = 1$ and take the average over $u_n$, then over $u_{n-1}$, and so on.
:::

So somebody stands at the place $1$ and takes $n$ random steps, the first one of a length up to $a_1$, the second one up to $a_2$. The walk ends at $B$. And the integral only wants to know whether $B$ is still on the right side of $0$.

:::law The reach of the walk
Let $a_1, \dots, a_n > 0$. Then
$$\int_0^\infty\frac{\sin x}x\cdot\frac{\sin a_1x}{a_1x}\cdots\frac{\sin a_nx}{a_nx}\,dx = \frac\pi2(1 - 2q) ,$$
where $q$ is the chance that $B < 0$. So the value is $\frac\pi2$ exactly if $a_1 + \dots + a_n \le 1$, and otherwise it is smaller.
:::

:::piece chain
:::

*Add one step after the other.* The bars show how far to the left the walk can go at most.

:::try reach
Prove the law. The functions are not under a roof of finite area on $[0, \infty)$ if there are no further factors. Where can one put a roof instead?
+++ A hint
Integrate from $0$ to $R$ first. Then exchange the average with this integral, and only then let $R$ grow.
+++ Another hint
Let $s(r) = \int_0^r\frac{\sin y}y\,dy$. This is a continuous function with limits on both sides. So it has a bound.
+++ Ours
Up to $R$ the integral is the average of $\int_0^R\frac{\sin Bx}x\,dx = s(BR)$ over all $u_1, \dots, u_n$. Here everything is continuous and bounded, so the order does not matter.

Now let $R$ grow. For each choice of the $u_k$ with $B \ne 0$ the value $s(BR)$ tends to $\frac\pi2$ or to $-\frac\pi2$, as $B$ is positive or negative. The choices with $B = 0$ have the chance $0$. The function $s$ has a bound, and this is a flat roof over the cube of all $(u_1, \dots, u_n)$, which has a finite size. So the average tends to $\frac\pi2(1 - q) - \frac\pi2q$.

The smallest possible $B$ is $1 - (a_1 + \dots + a_n)$. If this is not negative, $q = 0$. If it is negative, then $B < 0$ also in a small piece of the cube near the corner where all $u_k$ are $-1$, and $q > 0$.
:::

Now add up: $\frac13 + \frac15 + \frac17 + \frac19 + \frac1{11} + \frac1{13} = 0.955\dots$ The walk can never reach $0$. The next step has up to $\frac1{15}$, and $0.955 + 0.066$ is a little more than $1$. Now it is possible to get past $0$, if all seven steps go to the left with nearly their full length. This is why the pattern breaks, and why one hardly notices it: $q$ is less than $10^{-11}$.

:::try later
Replace $\frac{\sin x}x$ by $2\cos x\cdot\frac{\sin x}x$. How long does the pattern hold now, with the factors for $\frac13, \frac15, \frac17, \dots$? You may use a calculator. And is there an endless sequence of different steps $a_k$ for which it never breaks?
+++ A hint
$2\cos x\sin x = \sin2x$.
+++ Ours
Now the walk begins at $2$. So the value is $\frac\pi2$ as long as the sum of the steps is at most $2$. The sum $\frac13 + \frac15 + \dots + \frac1{111}$ is still below $2$, and with $\frac1{113}$ it is above. So the pattern holds for $55$ factors and breaks with the next one.

It never breaks, for example, for $\frac12, \frac14, \frac18, \dots$, whose sum never goes beyond $1$.
:::

The sum of all the numbers $\frac13 + \frac15 + \dots$ is infinite. So from any starting point this pattern must break somewhere. Whoever checks only the first hundred cases can be wrong about all later ones.

:::found
An integral over all $x$ became a question about a walk. The limit $R \to \infty$ had no roof on the half line, but it had one on the cube of the steps, after the order was changed.
:::

# Too many steps
@ Where does it end?

We have changed the order of two integrals again and again. When is this allowed?

:::law Two orders
Let $f$ be a function of two variables $x$ and $y$ that is measurable *as a function in the plane*, and let $f \ge 0$. Then integrating first over $x$ and then over $y$ gives the same as the other way round. The same holds for functions with signs if $\int\int|f|$ is finite.
:::

This is [the theorem of Tonelli and Fubini](A:ana.measure.fubini), for lengths and for all sizes for which the space is a union of countably many pieces of finite size. It can prove that something exists without showing it.

:::piece rings
:::

*Turn the inner ring.* On each of two rings a part of the rim is coloured, the share $a$ of the outer one and the share $b$ of the inner one.

:::try rings
The coloured parts can be as scattered as one likes, as long as they have a length. Show that one can turn the inner ring so that colour meets colour on at least the share $ab$ of the rim. Show that one can also turn it so that this share is at most $ab$.
+++ A hint
Calculate the average over all turns.
+++ Ours
Let the rim have the length $1$, and let $A$ and $B$ be the coloured sets. After a turn by $t$ the share is the integral over $x$ of a function that is $1$ if $x$ is in $A$ and $x - t$ is in $B$, and $0$ otherwise. Take the average over $t$, and change the order. For a fixed $x$ in $A$ the numbers $t$ with $x - t$ in $B$ have the length $b$. So the average is $ab$.

Not all values can be smaller than their average, and not all can be larger.
:::

In the same way one sees that [the differences of a set of positive length fill a whole interval round $0$](A:ana.measure.steinhaus).

## All finite sets

Now try to break the theorem with the flat roof. It spoke of sequences: a first function, a second one, and so on.

:::try finite
For each *finite* set $F$ of points in $[0, 1]$ let $f_F$ be the function that is $1$ on $F$ and $0$ elsewhere. Let the finite sets grow, and add more and more points. What happens at each point? What happens to the integrals?
+++ Ours
For each point $x$ the values $f_F(x)$ are $1$ as soon as $F$ contains $x$, and they stay $1$ if $F$ grows further. So at each point the limit is $1$. All functions are under the roof $1$. But each integral is $0$, and the integral of the limit is $1$.
:::

What is wrong? These functions do not stand in a sequence. However one chooses a sequence of finite sets, they contain only countably many points together, and a set of countably many points has the length $0$. Our proof took the sets $A_1 \subseteq A_2 \subseteq \dots$ of those points that are ready after a given time. It used that there are only countably many times. If one has to wait for more steps than can be counted with $1, 2, 3, \dots$, everything can be lost under a flat roof.

## Rows and columns

With such a long way one can also shake the theorem on two orders. Suppose that the numbers of $[0, 1]$ stand in a new order, in which one of two different numbers always comes before the other one, and in which *each number has only countably many numbers before it*. Of course this has nothing to do with the order by size. Two people choose numbers $x$ and $y$. Let $f(x, y) = 1$ if $x$ comes before $y$ in the new order, and $0$ otherwise.

:::try darts
Integrate $f$ first over $x$ and then over $y$. Then the other way round.
+++ A hint
A set of countably many points has the length $0$.
+++ Ours
Fix $y$. Only for countably many $x$ is $f(x, y) = 1$. So the integral over $x$ is $0$ for each $y$, and the result is $0$.

Fix $x$. Only for countably many $y$ does $y$ come before $x$, and one $y$ is equal to $x$. For all others $f(x, y) = 1$. So the integral over $y$ is $1$ for each $x$, and the result is $1$.
:::

Whoever looks at the first number says: the second one certainly comes later. Whoever looks at the second one says the same of the first. The function has only the values $0$ and $1$, there is a flat roof, and each row and each column is harmless. Only one hypothesis is not satisfied. The set of the points $(x, y)$ with $f = 1$ has no area. So the word *measurable*, which one reads over so easily, was not decoration.

And is there such an order? This is a strange story. The example goes back to Wacław Sierpiński. Such an order exists if every uncountable set of numbers is as large as the set of all numbers, which is called the continuum hypothesis, and only then, if one may choose freely. Kurt Gödel and Paul Cohen showed that the usual axioms of mathematics can neither refute nor prove it, if they do not contradict themselves. So nobody will show you two people who play this game, and nobody can prove from these axioms that it is impossible.

:::try half
What does the theorem say about such a game if the set of the pairs $(x, y)$ for which $x$ comes before $y$ has an area?
+++ Ours
Then both orders must give the same number, and $0$ is not $1$. So the set has no area, whichever such order one takes.
:::

Whoever begins with continuous functions and takes limits of sequences, as often as one likes, gets only measurable functions. The danger is not in the calculation. But it shows what the theorem rests on: on countably many steps, in the limit and in the sizes.

# Your turn
@ Where does the mass go?

If a limit and an integral meet, draw the functions first. Do they converge at almost every point? Then look where mass could get away: up, far out, or both. Look for a roof. If there is none, change the variable, cut, or change the order. And if all this fails, keep the account, and see how much has gone.

## Four problems

:::try dream
Calculate $\displaystyle\int_0^1x^{-x}\,dx$ as a series of whole numbers.
+++ A hint
$x^{-x} = e^{-x\ln x}$. Write this as a series. Which sign do the terms have?
+++ Another hint
In $\int_0^1x^k(-\ln x)^k\,dx$ put $x = e^{-s/(k+1)}$.
+++ Ours
For $0 < x \le 1$ we have $x^{-x} = \sum_k\frac{x^k(-\ln x)^k}{k!}$, and no term is negative. So one may integrate term by term. With $x = e^{-s/(k+1)}$
$$\int_0^1x^k(-\ln x)^k\,dx = \frac1{(k+1)^{k+1}}\int_0^\infty s^ke^{-s}\,ds = \frac{k!}{(k+1)^{k+1}} .$$
So the integral is $\frac1{1^1} + \frac1{2^2} + \frac1{3^3} + \dots = 1.29128\dots$
:::

:::try frullani
Let $f$ be continuous on $[0, \infty)$ with $f(x) \to L$ for $x \to \infty$, and let $a, b > 0$. Find
$$\int_0^\infty\frac{f(ax) - f(bx)}x\,dx ,$$
as the limit of the integrals from $\varepsilon$ to $R$ for $\varepsilon \to 0$ and $R \to \infty$.
+++ A hint
Write the integral from $\varepsilon$ to $R$ as a difference, and put $y = ax$ in the first part and $y = bx$ in the second one. What remains?
+++ Ours
The first part is $\int_{a\varepsilon}^{aR}\frac{f(y)}y\,dy$ and the second one $\int_{b\varepsilon}^{bR}\frac{f(y)}y\,dy$. In the difference the middle falls away, and there remains
$$\int_{a\varepsilon}^{b\varepsilon}\frac{f(y)}y\,dy - \int_{aR}^{bR}\frac{f(y)}y\,dy = \int_a^b\frac{f(\varepsilon s)}s\,ds - \int_a^b\frac{f(Rs)}s\,ds .$$
Here $f$ has a bound $K$, and $\frac Ks$ is a roof on the interval between $a$ and $b$. So the limit is $(f(0) - L)\ln\frac ba$.

For example $\int_0^\infty\frac{e^{-x} - e^{-2x}}x\,dx = \ln2$.
:::

:::try jumps
Let $f$ be a function on the line for which $\int|f|$ is finite. It need not tend to $0$ far out: there can be higher and higher hills that are very narrow. Show that nevertheless $f(n^2x) \to 0$ for almost every $x$.
+++ A hint
Calculate $\int|f(n^2x)|\,dx$.
+++ Another hint
Add over all $n$.
+++ Ours
We have $\int|f(n^2x)|\,dx = \frac1{n^2}\int|f|$. So the sum of these integrals over $n = 1, 2, 3, \dots$ is finite. No term is negative, so this is the integral of the function $\sum_n|f(n^2x)|$. A function with a finite integral is finite at almost every point. So for almost every $x$ the series converges, and its terms tend to $0$.
:::

:::try sharp
Let $f_n$ and $G$ be measurable functions on $[0, 1]$ with values between $-1$ and $1$. From a distance let $f_n$ look like $G$: for each $g$ with a finite $\int|g|$ we have $\int f_ng \to \int Gg$. We know that the values $f_n(x)$ need not settle. Show: if also $\int f_n^2 \to \int G^2$, then $\int(f_n - G)^2 \to 0$.
+++ A hint
Multiply out.
+++ Ours
We have $\int(f_n - G)^2 = \int f_n^2 - 2\int f_nG + \int G^2$. Take $g = G$: the middle integral tends to $\int G^2$. So everything tends to $\int G^2 - 2\int G^2 + \int G^2 = 0$.

A picture that looks right from a distance and also has the right sum of squares is right. With the dots of the newspaper it is too large: $\int f_n^2 \to \int G$.
:::

## Still open

Turn a ring of the length $1$ by a fixed angle, again and again, or move the points of a space in any other way that does not change sizes. Let $T$ be this motion, and let $f$, $g$, $h$ be bounded measurable functions. Look at the averages of the products
$$f(T^nx)\,g(T^{2n}x)\,h(T^{3n}x)$$
over $n = 1, \dots, N$. In the mean they converge: Bernard Host and Bryna Kra proved it in 2005, for any number of factors. Do they also converge for almost every $x$? For two factors Jean Bourgain said yes in 1990. For three factors we have found no proof for all motions, at the turn of the year 2027, and no counterexample. For motions that mix the space well [a manuscript of October 2026](https://github.com/openai/math) gives a proof. So here the two kinds of limit from which we began, one in the mean and one at the points, are still not at peace.

:::answer 3
Your answer. **When may a limit pass through an integral?**
:::

:::ours
It may if nothing gets away. If functions converge at almost every point, mass can only disappear, and it can only go where no roof of finite area is over all functions: upwards, or far out. One such roof is enough, and the proof is patience: almost every point is ready after finitely many steps, and the few late ones cannot do harm. On a space of finite size one knows exactly what is needed, namely that one height leaves little above it for all functions. What does get lost can be counted. If nothing is lost, the functions themselves come close in the mean. If no roof is in sight, look for the scale on which there is one, or for the order of two integrals in which there is one. If the values do not settle at the points, the integrals can still have a limit, like the grey of a newspaper, but then squares do not pass. And all this rests on countably many steps.
:::

:::found
- A name dies out with certainty, and on average one person bears it in each generation.
- One roof of finite area keeps the mass. If functions that are not negative converge at almost every point and nothing is lost, they converge in the mean.
- Where a function with a large exponent lives, one sees a bell through the right glass: birthdays and factorials.
- Fine black dots tend to grey from a distance and to nothing at the points.
- Seven integrals are equal because a walk cannot reach $0$ in six steps. With the seventh step it can.
:::
