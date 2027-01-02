title: Never below zero
question: When does a Fourier series give the function back?
design: fourier-converge
needs: sine, cosine and the function $e^{ix}$; integrals and means of continuous functions; what it means that functions come near to a function uniformly; the logarithm; R:dev.ana.fourier.unique.invisible-to-powers; R:dev.ana.fourier.pointwise.far-half-changed; R:dev.ana.fourier.gibbs.getting-worse; R:dev.ana.fourier.divergence.half-of-a-small-sum
colour: #9a3412
form: chapters

# Never below zero
@ Can falling waves push a sum under the line?

Take the waves $\sin x$, $\sin 2x$, $\sin 3x$ and so on, and make each the smaller the faster it is:
$$s_n(x) = \sin x + \frac{\sin 2x}2 + \frac{\sin 3x}3 + \dots + \frac{\sin nx}n .$$
Look at it between $0$ and $\pi$. The first wave is a single hill. All the others go up and down there, and below the line as often as above it.

:::piece sums
:::

*Add waves, one after the other.* Then do the same with cosines.

The sum of the sines trembles, but between $0$ and $\pi$ it never touches the line, for no number of waves. Leopold Fejér noticed this in 1910 and asked for a proof. Dunham Jackson found one in 1911, and Thomas Gronwall another one in 1912.

:::law Never below zero
For each $n \ge 1$ and each $x$ with $0 < x < \pi$ we have $s_n(x) > 0$.
:::

Edmund Landau found a proof that fits on a postcard.

:::try lowest
Suppose that it is wrong. Take the smallest $n$ for which it is wrong, and look at the lowest point of $s_n$ between $0$ and $\pi$. What does one know about the slope there?
+++ A hint
The slope of $s_n$ is $\cos x + \cos 2x + \dots + \cos nx$. Multiply it by $2\sin\frac x2$.
+++ Another hint
With $2\sin\frac x2\cos kx = \sin\left(k + \frac12\right)x - \sin\left(k - \frac12\right)x$ almost everything cancels. What does this say about $\sin nx$ at the lowest point?
+++ Ours
Since $s_1(x) = \sin x > 0$, we have $n \ge 2$. At the ends $0$ and $\pi$ the sum is $0$. If $s_n$ is somewhere $0$ or negative in between, there is a lowest point $x$ strictly between them with $s_n(x) \le 0$. There the slope is $0$, so
$$\sin\left(n + \frac12\right)x = \sin\frac x2 .$$
Then the cosines of the two angles are equal up to the sign: $\cos\left(n + \frac12\right)x = \pm\cos\frac x2$. Now
$$\sin nx = \sin\left(n + \frac12\right)x\cos\frac x2 - \cos\left(n + \frac12\right)x\sin\frac x2 = \sin\frac x2\left(\cos\frac x2 \mp \cos\frac x2\right) ,$$
and this is $0$ or $\sin x$, so it is not negative. Hence $s_{n-1}(x) = s_n(x) - \frac{\sin nx}n \le s_n(x) \le 0$. But $n$ was the smallest number for which it is wrong. This is a contradiction.
:::

The sum does not rise high either.

:::try bound
Show that $|s_n(x)| \le 1 + \pi$ for all $n$ and all $x$.
+++ A hint
It is enough to look at $0 < x < \pi$. Cut the sum at the whole number $m$ with $m \le \frac1x < m + 1$. Before the cut use $|\sin kx| \le kx$.
+++ Another hint
Behind the cut: the sum of the waves $\sin kx$ for $k$ from $m + 1$ to $j$ is at most $\frac1{\sin(x/2)}$ in size, for each $j$. What do falling factors $\frac1k$ do to such a sum?
+++ Ours
*Before the cut.* There are at most $m$ terms, each at most $x$, so together at most $mx \le 1$.

*Behind it.* Multiply $\sin(m+1)x + \dots + \sin jx$ by $2\sin\frac x2$. This leaves only two cosines, so the sum is at most $\frac1{\sin(x/2)}$, and this is at most $\frac\pi x$, since $\sin\frac x2 \ge \frac x\pi$ for $0 \le x \le \pi$. With factors that fall from $\frac1{m+1}$ downwards and are positive, a sum is at most the first factor times this bound (collect the differences of the factors). So this part is at most $\frac{\pi}{(m+1)x} < \pi$.
:::

In truth $1.86$ is enough. But it is the fact that counts. The heights of the waves are $1, \frac12, \frac13, \dots$, and their sum grows beyond all bounds. If all waves pulled in the same direction at some place, the sum would explode there. The cosines do just that at $0$. The sines never agree.

## The question

The gold line in the picture is $\frac{\pi - x}2$, and the sums come closer and closer to it. This is an example of a **Fourier series**. Let $f$ be a function with the period $2\pi$, with real or complex values. The **share** of the wave $e^{inx} = \cos nx + i\sin nx$ in $f$ is the mean of $f(x)e^{-inx}$ over one round,
$$c_n = \frac1{2\pi}\int_0^{2\pi}f(x)e^{-inx}\,dx ,$$
for each whole number $n$, also the negative ones. Then one adds the waves with their shares,
$$S_N(x) = \sum_{n=-N}^Nc_ne^{inx} ,$$
and hopes that $S_N$ comes back to $f$.

:::read R:dev.ana.fourier.pointwise.far-half-changed | What does the partial sum see?
At a point where the function has a slope, the sums come back to its value. Only what is near the point matters in the end.
:::

This is about one point. What about all points together, that is, uniformly? It depends on how the waves pull: in the same direction, or against each other. We shall find functions that come back because their waves are weak, others that come back although their waves are strong, and the same waves that come back in one order and explode in another.

:::answer 0
A first answer, however rough. **When does a Fourier series give the function back?**
:::

# A few points
@ How many points does an ellipse need?

How long is the edge of an ellipse? There is no formula with the usual functions. So one has to measure. Take an ellipse with the half axes $1$ and $b$, and run round it by $(\cos t, b\sin t)$ while $t$ goes from $0$ to $2\pi$. The speed is $\sqrt{\sin^2t + b^2\cos^2t}$. The length is the mean of the speed times $2\pi$. We take a few values of $t$, equally far apart, look at the speed there, and use *their* mean.

:::piece ellipse
:::

*Take more points.*

One would expect that twice as many points give one or two digits more. With $20$ points we have five digits, and with $40$ points ten. Who tells the twenty speeds about all the speeds in between?

Write the speed as a sum of waves. What is the mean of a single wave $e^{ikt}$ over $n$ equal steps?

:::try alias
Let $t_j = \frac{2\pi j}n$ for $j = 0, 1, \dots, n - 1$. Show that the mean of the numbers $e^{ikt_j}$ is $1$ if $k$ is a multiple of $n$, and otherwise $0$.
+++ Ours
If $k$ is a multiple of $n$, then all these numbers are $1$. Otherwise $q = e^{2\pi ik/n}$ is not $1$, and the sum $1 + q + \dots + q^{n-1}$ is $\frac{q^n - 1}{q - 1} = 0$.
:::

So whoever looks only at $n$ equal steps takes the waves number $n$, $2n$, $3n$ and so on for a standing line. Everybody knows this from films. If a wheel with spokes turns by exactly one spoke from picture to picture, it seems to stand still.

:::try wheel
A wheel with $8$ equal spokes turns forwards, and a camera takes $24$ pictures in a second. It makes $2.9$ turns in a second. What does one see in the film?
+++ A hint
By which part of the distance between two spokes does the wheel turn from picture to picture?
+++ Ours
The spokes pass $2.9\cdot8 = 23.2$ times in a second. From picture to picture this is $\frac{23.2}{24}$ of the distance between two spokes, so the same picture arises if each spoke goes *back* by $\frac{0.8}{24}$ of this distance. The eye takes the shorter way. In one second the wheel goes back by $0.8$ of a distance, that is by a tenth of a turn.
:::

The frequency $23.2$ hides behind the frequency $-0.8$, since they differ by $24$. It is the same with our waves: on $n$ equal steps $e^{ikt}$ and $e^{i(k+n)t}$ cannot be told apart.

:::law What the points see
Let $f$ be continuous with the period $2\pi$, and let the sum of all $|c_n|$ be finite. Then the mean of $f$ over $n$ equal steps is
$$c_0 + c_n + c_{-n} + c_{2n} + c_{-2n} + \dots$$
:::

:::try see
Prove it. Why does one need that the sum of the $|c_n|$ is finite?
+++ A hint
If this sum is finite, the series $\sum c_ne^{inx}$ converges uniformly to some continuous function $g$. What are the shares of $g$?
+++ Ours
Let $g$ be the sum. Since the series converges uniformly, one may integrate term by term, and $g$ has the same shares as $f$. [A continuous function is determined by its shares](A:ana.fourier.unique), so $g = f$. Now take the mean over the $n$ steps, term by term.
:::

On the way we have found a first answer to our question: **if the sum of the sizes of the shares is finite, the series comes back uniformly.** Then it does not matter in which direction the waves pull, or in which order one adds them. Strong differentiability gives this: [if $f$ has a continuous derivative, the sum is finite](A:ana.fourier.smooth).

The error of the measurement consists only of the shares with the numbers $\pm n, \pm2n, \dots$ For the ellipse they are tiny.

:::try tiny
Let $q = \frac{1 - b}{1 + b}$. Show that the speed is $\frac{1 + b}2\left|1 - qe^{2it}\right|$. Use this to show that its share with the number $2m$ or $-2m$, where $m \ge 1$, is at most $\frac{1 + b}2q^m$. Shares with odd numbers are $0$.
+++ A hint
We have $\left|1 - w\right| = \sqrt{1 - w}\,\sqrt{1 - \bar w}$, for $|w| < 1$. Both roots are power series.
+++ Another hint
Write $\sqrt{1 - w} = 1 - \beta_1w - \beta_2w^2 - \dots$ Here all $\beta_j$ are positive, $\beta_1 = \frac12$ is the largest, and their sum is $1$.
+++ Ours
The square of $|1 - qe^{2it}|$ is $1 - 2q\cos 2t + q^2$. Multiply it by $\frac{(1+b)^2}4$ and use $(1 + b)^2q = 1 - b^2$: this gives $\frac{1 + b^2}2 - \frac{1 - b^2}2\cos 2t$, and this is $\sin^2t + b^2\cos^2t$.

Now multiply the series for $w = qe^{2it}$ and for $\bar w$. The wave $e^{2imt}$ arises if one takes $w^{j+m}$ from the first and $\bar w^j$ from the second. Its coefficient is at most
$$\beta_mq^m + \sum_{j \ge 1}\beta_{j+m}\beta_jq^{2j+m} \le q^m\left(\frac12 + \frac12\right) .$$
:::

So with $n = 2k$ points the perimeter is wrong by at most $2\pi(1 + b)\frac{q^k}{1 - q^k}$. For $b = \frac12$ we have $q = \frac13$: each two points more make the bound three times smaller. For a very flat ellipse $q$ is near $1$, and one needs many points. A flat ellipse is nearly a line that one runs there and back, and at its ends the speed has nearly a corner.

:::try corner
The function $|\sin t|$ has real corners. Its shares are $\frac2{\pi(1 - n^2)}$ for even $n$ and $0$ for odd $n$. About how large is the error with $n = 100$ points? And with $200$?
+++ Ours
The error is the sum over the shares with the numbers $\pm n, \pm2n, \dots$, that is about $-\frac4{\pi n^2}\left(1 + \frac14 + \frac19 + \dots\right) = -\frac{2\pi}{3n^2}$. For $n = 100$ this is $-0.0002$, for $200$ it is four times smaller. This is the usual slow pace.
:::

So the sharp corner speaks through its high waves, and the smooth curve has hardly any.

:::found
If the sizes of the shares have a finite sum, the series comes back uniformly, in every order. And then a few equal steps know the mean: what they get wrong are only the shares with the numbers $n$, $2n$, $\dots$
:::

# Late averages
@ What if the waves are too strong?

For $s_n$ from the beginning, the sizes of the shares do *not* have a finite sum: $\frac12 + \frac13 + \frac14 + \dots$ grows beyond all bounds. And yet the sums come back, away from the jump. So there must be a reason that looks at more than the sizes.

There is a gentle way to add a series. Instead of $S_N$ take the average of the first sums,
$$A_N = \frac{S_0 + S_1 + \dots + S_{N-1}}N .$$
Leopold Fejér showed in 1900, as a student: [for each continuous $f$ the averages $A_N$ come back uniformly](A:ana.fourier.fejer). For $A_N(x)$ is a mean of values of $f$ with a weight that is never below zero.

But we have asked for the sums and not for their averages.

:::piece means
:::

*Compare the three.* The averages are calm but slow. They still contain the first, bad sums. What if one leaves these out, and takes only the average of the *late* sums, from $S_N$ to $S_{N+M-1}$?

:::try late
Write this late average $V$ with the help of $A_N$ and $A_{N+M}$. Show that $V$ comes back to $f$ uniformly if $N$ tends to infinity and $M$ is at least $\delta N$, with a fixed $\delta > 0$.
+++ Ours
We have $V = \frac{(N + M)A_{N+M} - NA_N}M$. So $V - f = \frac{(N+M)(A_{N+M} - f) - N(A_N - f)}M$. If both averages are closer to $f$ than $\varepsilon$, then $|V - f| \le \frac{2N + M}M\varepsilon \le \left(\frac2\delta + 1\right)\varepsilon$.
:::

:::try only
Can the averages of a series converge without the series itself converging?
+++ Ours
Yes. The sums of $1 - 1 + 1 - 1 + \dots$ are $1, 0, 1, 0, \dots$ and do not converge, and their averages tend to $\frac12$. The late averages do so as well, if they are long enough. An average does not notice a quick trembling, as long as it is symmetric.
:::

So we must use something else that we know of the series. How far is a late average from the sum $S_N$ itself? Only the waves between $N$ and $N + M$ make a difference. If these are not too strong, the sum must come back as well. Godfrey Harold Hardy published the theorem behind it in 1910.

:::law Shares like one over n
Let $f$ be continuous with the period $2\pi$, and let there be a number $C$ with $|c_n| \le \frac C{|n|}$ for all $n \ne 0$. Then $S_N$ comes back to $f$ uniformly.
:::

:::try hardy
Prove it.
+++ A hint
Choose $M$ as a small part of $N$.
+++ Ours
Let $0 < \delta \le 1$, and let $M$ be the smallest whole number with $M \ge \delta N$. The late average $V$ differs from $S_N$ at most by the shares with $N < |n| < N + M$. These are fewer than $2M$, and each is at most $\frac CN$. So $|V - S_N| \le \frac{2CM}N \le 2C\left(\delta + \frac1N\right)$.

And $V$ comes back to $f$, by the last task. So for large $N$ the largest distance between $S_N$ and $f$ is at most $3C\delta$, if $C > 0$. As $\delta$ was as small as we like, it tends to $0$.
:::

This is remarkable. If one knows only that the *averages* of a series converge, the series itself need not converge. But if in addition the terms are at most $\frac C{|n|}$, it must.

Which functions have such shares? There is an answer that one can see.

:::try hills
Let $f$ be continuous with the period $2\pi$, and suppose that all its ways up and down in one round add up to at most $V$. Show that $|c_n| \le \frac V{4|n|}$ for $n \ne 0$.
+++ A hint
Move $f$ by half a wave, $h = \frac\pi{|n|}$. What happens to $c_n$?
+++ Another hint
Then $c_n$ is half the mean of $\big(f(x) - f(x + h)\big)e^{-inx}$. Cut the round into $2|n|$ pieces of the length $h$.
+++ Ours
Since $e^{-in(x+h)} = -e^{-inx}$, the share is also $-1$ times the mean of $f(x + h)e^{-inx}$. Take the mean of both expressions: $|c_n|$ is at most half the mean of $|f(x + h) - f(x)|$.

Now add this difference over the points $x, x + h, x + 2h, \dots$, $2|n|$ of them. They go once round, so these differences add up to at most $V$, for each starting point $x$. Integrate over $x$ from $0$ to $h$: the integral of $|f(x+h) - f(x)|$ over the round is at most $hV$. So its mean is at most $\frac{hV}{2\pi} = \frac V{2|n|}$, and half of this is $\frac V{4|n|}$.
:::

Together this gives a theorem that Peter Gustav Lejeune Dirichlet began in 1829 and Camille Jordan completed in 1881.

:::law Finitely many hills
Let $f$ be continuous with the period $2\pi$, with finitely many hills and valleys in each round. Then its Fourier series comes back uniformly. It is enough that all its ways up and down add up to something finite.
:::

Everything that a hand can draw without lifting the pencil comes back. Here nothing was asked about slopes. A curve may stand vertically at some points, as $\sqrt{|\sin x|}$ does, its series comes back all the same.

:::read R:dev.ana.fourier.gibbs.getting-worse | And at a jump?
There the sums come to the middle of the jump, and beside it they rise too high, always by the same part of the jump.
:::

# As flat as possible
@ How small can a sum of sixteen waves be?

Now let us drive it to the edge. Are there continuous functions whose series comes back, although the sizes of the shares have no finite sum? One must arrange the waves so cleverly that they never agree anywhere.

Take sixteen waves, $e^{ikx}$ for $k = 0, 1, \dots, 15$, all with the same strength $1$. You may only choose the signs. Look at the size of the sum
$$P(x) = \pm1 \pm e^{ix} \pm e^{2ix} \pm \dots \pm e^{15ix} .$$

:::piece signs
:::

*Press the signs, and make the highest point as low as you can.* With plus signs only it reaches $16$.

:::try least
Why can you never get below $4$?
+++ A hint
What is the mean of $|P(x)|^2$ over one round?
+++ Ours
Multiply $P$ by $\overline P$. Each product of two different waves has the mean $0$, and each wave with itself gives $1$. So the mean of $|P|^2$ is $16$, whatever the signs are. A function whose square has the mean $16$ is somewhere at least $4$.
:::

With $N$ waves the bounds are $\sqrt N$ below and $N$ above. Random signs mostly give something not far above $\sqrt N$. Marcel Golay, who built instruments for infrared light, Harold Shapiro, a student, and Walter Rudin found a rule that stays below $\sqrt{2N}$ everywhere, if $N$ is a power of two. One builds two sums at the same time. Begin with $P_0 = Q_0 = 1$, and then always
$$P_{m+1}(x) = P_m(x) + e^{i2^mx}Q_m(x), \qquad Q_{m+1}(x) = P_m(x) - e^{i2^mx}Q_m(x) .$$

:::try shapiro
Show that $P_m$ is a sum of $2^m$ waves with signs, and that $|P_m(x)| \le \sqrt2\cdot\sqrt{2^m}$ for all $x$.
+++ A hint
What is $|u + v|^2 + |u - v|^2$?
+++ Ours
The sums $P_m$ and $Q_m$ contain the waves from $0$ to $2^m - 1$. Multiplied by $e^{i2^mx}$ these are the waves from $2^m$ to $2^{m+1} - 1$, so nothing overlaps.

For complex numbers $|u + v|^2 + |u - v|^2 = 2|u|^2 + 2|v|^2$. So at each point
$$|P_{m+1}|^2 + |Q_{m+1}|^2 = 2\left(|P_m|^2 + |Q_m|^2\right) .$$
It begins with $2$, so it is $2^{m+1}$ for $P_m$ and $Q_m$. Therefore $|P_m|^2 \le 2^{m+1}$.
:::

Where $P_m$ is large, $Q_m$ is small, and the other way round. The two share a fixed budget. The signs can also be found at once: write $k$ with the digits $0$ and $1$, and count how often two ones stand side by side. If this number is odd, take minus.

How flat can it be in the end? In 2026 [a manuscript by OpenAI](https://github.com/openai/math) announced signs for which $|P(x)|$ lies as near to $\sqrt N$ as one likes, everywhere on the circle, if $N$ is large enough.

## Strong waves, calm sum

Now lay such blocks one behind the other, each in its own range of frequencies:
$$g(x) = \sum_{m \ge 1}\frac1{2^m}\,e^{i2^mx}P_m(x) .$$

:::try calm
Show that $g$ is continuous, that its Fourier series comes back uniformly, and that the sum of the sizes of its shares is nevertheless infinite.
+++ A hint
For the second part you need to know only how large each share is.
+++ Ours
The block number $m$ is at most $2^{-m}\cdot\sqrt2\cdot2^{m/2} = \sqrt2\cdot2^{-m/2}$, and these numbers have a finite sum. So the series of blocks converges uniformly, and $g$ is continuous.

The block contains the waves from $2^m$ to $2^{m+1} - 1$, each with the share $\pm2^{-m}$. So $|c_n| \le \frac2n$, and by the law on shares like one over $n$ the series comes back uniformly.

But each block has $2^m$ shares of the size $2^{-m}$. Together they make $1$, and there are infinitely many blocks.
:::

So the series can come back for two reasons. Either its waves are so weak that they cannot do any harm. Or they are strong, and they cancel. In the second case one depends on their cooperation.

:::try rough
Show that $|g(x) - g(y)| \le L\sqrt{|x - y|}$ with a fixed number $L$. (Compare this with [Sergei Bernstein's theorem](A:ana.fourier-pointwise.absolutely): if the same is true with a power $|x - y|^\alpha$ and $\alpha > \frac12$, the sum of the sizes is finite.)
+++ A hint
How large is the slope of the block number $m$ at most? You may use that each sum of the first $j$ waves of $P_m$ is at most $5\cdot2^{m/2}$. We shall prove this when we come to the order of the waves.
+++ Another hint
Let $h = |x - y|$. For blocks with $2^m \le \frac1h$ use the slope, for the others the size.
+++ Ours
Let $b_m$ be the block. It has values of at most $\sqrt2\cdot2^{-m/2}$. In its slope each wave $e^{inx}$ gets the factor $in$, and these factors grow up to $2^{m+1}$. With growing positive factors a sum is at most twice the last factor times the bound for the sums of the first waves. (Collect the differences of the factors, as in the proof of $|s_n| \le 1 + \pi$.) So $|b_m'| \le 2\cdot2^{m+1}\cdot2^{-m}\cdot5\cdot2^{m/2} = 20\cdot2^{m/2}$.

With $h = |x - y| \le 1$ we get $|b_m(x) - b_m(y)| \le 40\cdot2^{m/2}h$ (real and imaginary part taken together) and also $\le 2\sqrt2\cdot2^{-m/2}$. Add the first bound over all $m$ with $2^m \le \frac1h$, and the second over the others. Both are geometric series, and each is at most a fixed multiple of $\sqrt h$. For $h > 1$ use the largest value of $|g|$.
:::

So Bernstein's condition is sharp: at $\alpha = \frac12$ exactly it breaks down.

:::answer 1
You know two reasons now. **When does a Fourier series give the function back?**
:::

# The loudest first
@ May one throw away the quiet waves?

Whoever wants to store a sound or a picture in little space calculates the shares, keeps the largest ones and throws away the rest. This sounds reasonable. What is quiet can hardly be missed.

So let us add the waves of a function in this order: the loudest first, then the next one, and so on.

:::piece loudest
:::

*Take the loudest waves, more and more of them, and then compare with their usual order.* The grey curve is the whole function.

This is a shock. All $64$ waves together never get above $13.3$. Take the loudest $36$ of them, more than half, and the sum rises to more than $40$. In the usual order the sums stay below $19$.

:::try trick
The function is made of the signs of Golay, Shapiro and Rudin for $64$ waves. What has been changed in it?
+++ A hint
Which waves are the loudest ones?
+++ Ours
The waves with a plus sign have been made a little louder, from $1$ to $1 + \frac18$. This hardly changes the function. But whoever takes the loudest first now takes exactly the waves with a plus sign. At $x = 0$ all of these are positive, and they add up without cancelling anything.
:::

Small differences in loudness decide the order, and the order decides which waves come together. One can choose these differences as one likes.

But is the advice to keep the loudest waves not quite right after all? It depends on what one wants to keep small.

:::try square
You may keep $K$ waves of a continuous function $f$, each with its share. For which choice is the mean of $|f - T|^2$ smallest, where $T$ is the sum of the waves that you have kept?
+++ A hint
[The mean of the square](A:ana.fourier.parseval) is the sum of the squares of the sizes of the shares.
+++ Ours
The function $f - T$ has just the shares that you have thrown away. So the mean of $|f - T|^2$ is the sum of their squares. It is smallest if you have kept the $K$ loudest ones.
:::

So in the mean nothing is better than the loudest waves. The large peak in the picture is very narrow, and the mean hardly feels it. But whoever listens to the sound hears a crack.

:::law The loudest first can explode
There is a continuous function $F$ with complex values and the period $2\pi$ such that its Fourier series comes back uniformly in the usual order, while the sums that one gets by adding the waves in the order of falling strength are not bounded at $x = 0$.
:::

:::try explode
Build $F$. Let $N = 4^k$, and let $h_k$ be $P_{2k}$, where the waves with plus have the share $1 + 2^{-k}$ instead of $1$.
+++ A hint
How many plus signs are there? Use $P_{2k}(0) = 2^k$. How large is $h_k$ at most?
+++ Another hint
Use $N = 16^k$ and put $F(x) = \sum_k8^{-k}e^{i16^kx}h_{2k}(x)$. Each block should be finished before the next begins.
+++ Ours
At $0$ the recursion gives $P_1 = 2$, $Q_1 = 0$, then $P_2 = Q_2 = 2$, and so on: $P_{2k}(0) = 2^k = \sqrt N$. So there are $\frac{N + \sqrt N}2$ plus signs. The change adds at most $2^{-k}N = \sqrt N$ to the size. So $|h_k| \le (\sqrt2 + 1)\sqrt N$, and at $0$ the plus waves alone give more than $\frac N2$.

Now let $F(x) = \sum_{k \ge 1}8^{-k}e^{i16^kx}h_{2k}(x)$. The block number $k$ has $16^k$ waves, in the range from $16^k$ to $2\cdot16^k - 1$. It is at most $(\sqrt2 + 1)\,4^k8^{-k} = (\sqrt2 + 1)\,2^{-k}$. So $F$ is continuous. Its shares in this block have the sizes $8^{-k}$ and $8^{-k}(1 + 4^{-k})$. All are larger than those in the later blocks. So in the order of falling strength the blocks come one after the other, and in each one first the waves with plus. At the moment when these have been added, the sum at $0$ has grown by more than $8^{-k}\cdot\frac{16^k}2 = 2^{k-1}$ since the end of the block before. So the sums are not bounded.

In the usual order the sums within a block must be small too. This is the next task.
:::

:::try inorder
Show that each sum of the first $j$ waves of $P_m$ is at most $(2 + \sqrt2)\sqrt{2^m}$ in size. Conclude that $F$ comes back uniformly in the usual order.
+++ A hint
Write $j$ as a sum of different powers of two.
+++ Ours
The first $2^a$ waves of $P_m$ or $Q_m$, for $a < m$, form $P_a$: this can be read off from the recursion. Of the remaining half one proceeds in the same way, since it is $\pm Q_a$, moved to higher frequencies. So the first $j < 2^m$ waves split into blocks, one for each digit $1$ of $j$, and each block is, up to sign and shift, some $P_a$ or $Q_a$, with different $a < m$. Their sizes add up to at most
$$\sqrt2\sum_{a<m}2^{a/2} < \frac{\sqrt2}{\sqrt2 - 1}\,2^{m/2} = (2 + \sqrt2)\,2^{m/2} .$$
In $h_{2k}$ the change adds at most $\sqrt N = 4^k$. So within the block number $k$ of $F$ the sums are at most $(3 + \sqrt2)\,4^k8^{-k} \le 5\cdot2^{-k}$. This tends to $0$.
:::

Thomas Körner showed much more in 1999: there is a continuous function for which the order of falling strength fails [at almost every point](https://link.springer.com/article/10.1007/BF01274186). In practice one cuts sounds into short pieces and uses waves that live only for a short time, and then this does not happen so easily.

:::try any
Let the sum of the sizes $|c_n|$ be infinite. Show that there is an order in which the series does not converge at $x = 0$.
+++ Ours
At $0$ one adds the numbers $c_n$ themselves. Each size is at most the sum of the sizes of the real and the imaginary part. So among the real parts or among the imaginary parts either the positive ones or the negative ones have an infinite sum. Say the positive real parts do. Then take terms with a positive real part until the real part of the sum is larger than $1$, then one of the other terms (if there are any left), then terms with a positive real part until the sum is larger than $2$, and so on. If one of the other terms is large, one takes correspondingly more in between. Each term occurs, and the sums are not bounded.
:::

So only the functions with a finite sum of sizes are safe in every order. All the others rely on a good order, and the usual one is mostly good.

:::found
What is quiet may be indispensable. The same waves can come back in one order and explode in another.
:::

# Never much worse than the best
@ How wrong can the sum up to N be?

Here is a question that a practical person would ask first. Somebody may use the waves up to $N$, with any coefficients. How close can they come to $f$? And is $S_N$ nearly as good as the best choice?

Let $E_N$ be the best that can be reached: the smallest distance of $f$ from a sum $T(x) = \sum_{|n| \le N}a_ne^{inx}$, where the distance is the largest value of $|f - T|$.

One knows [how $S_N$ is made from $f$](R:dev.ana.fourier.pointwise.far-half-changed): it is a mean of the values of $f$ round $x$, with the weight
$$D_N(t) = 1 + 2\cos t + \dots + 2\cos Nt = \frac{\sin\left(N + \frac12\right)t}{\sin\frac t2} .$$

:::piece factor
:::

*Increase $N$.* The weight has the mean $1$, as it should be for a mean. But it is below zero in many places. If a function follows the signs of the weight, both parts pull together. So $S_N$ can be larger than $f$, by the factor
$$L_N = \text{mean of } |D_N| .$$

:::try lebesgue
Show that $L_N \le 1 + \ln(2N + 1)$.
+++ A hint
We have $|D_N(t)| \le 2N + 1$ and $|D_N(t)| \le \frac\pi{|t|}$ for $0 < |t| \le \pi$. Use each bound where it is better.
+++ Ours
The second bound follows from $\sin\frac{|t|}2 \ge \frac{|t|}\pi$. The bounds meet at $|t| = \frac\pi{2N+1}$. So
$$L_N \le \frac1\pi\int_0^{\pi/(2N+1)}(2N + 1)\,dt + \frac1\pi\int_{\pi/(2N+1)}^\pi\frac\pi t\,dt = 1 + \ln(2N + 1) .$$
:::

These numbers grow without bound, but incredibly slowly. For $N = 10$ the true value is $2.2$, for $N = 1000$ it is $4.1$, and for a million $6.9$.

:::law Never much worse than the best
For each continuous $f$ with the period $2\pi$ and each $N$ the distance of $S_N$ from $f$ is at most $\big(2 + \ln(2N + 1)\big)E_N$.
:::

:::try compare
Prove it in two lines.
+++ A hint
What does the recipe "take the waves up to $N$" make of the best $T$?
+++ Ours
It does not change $T$. So $S_N - f = (S_N - T) + (T - f)$, and $S_N - T$ is the sum up to $N$ for the function $f - T$. This is at most $L_N$ times the largest value of $|f - T|$, which is $E_N$. Add $E_N$ for the second part.
:::

This goes back to Henri Lebesgue. In the proof one may put the true value $L_N$ in place of its bound. So whoever calculates with a million waves is at most $1 + 6.9$ times as far away as with the best choice. That is less than one digit, whatever the function is. Nobody has to look for the best waves.

And it gives a test. The series comes back whenever the best approximations get better a little faster than $\ln N$ grows.

:::law A small demand
Let $f$ have the period $2\pi$, and let there be numbers $L$ and $\alpha > 0$ with $|f(x) - f(y)| \le L|x - y|^\alpha$ for all $x$ and $y$. Then the Fourier series of $f$ comes back uniformly.
:::

:::try demand
Prove it. Take $\alpha < 1$, which is enough. Use the average $A_N$ as a candidate for $T$.
+++ A hint
The average $A_N(x)$ is the mean of $f(x - t)$ with the weight $F_N(t) = \frac1N\left(\frac{\sin(Nt/2)}{\sin(t/2)}\right)^2$, which is at most $N$ and at most $\frac{\pi^2}{Nt^2}$.
+++ Ours
The mean of $F_N$ is $1$. So $|A_N(x) - f(x)|$ is at most the mean of $F_N(t)\,L|t|^\alpha$. Use the first bound up to $|t| = \frac1N$ and the second one from there on:
$$\frac L\pi\left(\int_0^{1/N}Nt^\alpha\,dt + \int_{1/N}^\pi\frac{\pi^2}Nt^{\alpha-2}\,dt\right) \le \frac L\pi\left(1 + \frac{\pi^2}{1 - \alpha}\right)N^{-\alpha} .$$
So $E_N$ is at most a fixed multiple of $N^{-\alpha}$. Multiplied by $2 + \ln(2N + 1)$ this still tends to $0$.

(If the condition holds with $\alpha \ge 1$, it also holds with $\frac12$ and another $L$, since $f$ is bounded.)
:::

:::try fractal
Let $0 < \alpha < 1$. Show that $w(x) = \sum_{k \ge 0}2^{-\alpha k}\cos(2^kx)$ satisfies the condition with this $\alpha$.
+++ A hint
Let $h = |x - y| \le 1$. Treat the waves with $2^k \le \frac1h$ in another way than the others.
+++ Ours
We have $|\cos a - \cos b| \le |a - b|$ and also $\le 2$. So the waves with $2^k \le \frac1h$ contribute at most $\sum2^{-\alpha k}2^kh$. This is a geometric series with the quotient $2^{1-\alpha} > 1$, so it is at most a fixed multiple of its last term, and this is at most $h^{\alpha-1}h = h^\alpha$. The others contribute at most $2\sum2^{-\alpha k}$ over $2^k > \frac1h$, a geometric series again, at most a fixed multiple of its first term, which is less than $h^\alpha$. For $h > 1$ use that $w$ is bounded.
:::

Draw such a function with a small $\alpha$: it looks like a mountain range, and under the magnifying glass each slope is a mountain range again. The power $\alpha$ may be as small as one likes, and there may be infinitely many hills. They all come back.

But "a little faster than $\ln N$ grows" is not nothing. There are continuous functions that follow the signs of the weight closely enough, for infinitely many $N$ at once.

:::read R:dev.ana.fourier.divergence.half-of-a-small-sum | Can it go wrong for a continuous function?
It can, at single points. One can write such a function down, and one can see without a formula that there must be one.
:::

Nobody meets such a function by accident. And it cannot fail everywhere: [by a theorem of Lennart Carleson from 1966](A:ana.fourier-mean.carleson) the series of a continuous function comes back at almost every point.

:::answer 2
Weak waves, calm waves, a good approximation. **When does a Fourier series give the function back?**
:::

# Twins
@ Does every sum of waves come from a function?

Until now we began with a function. Now let us begin with the waves. Somebody writes down shares and adds. Here are two series that look like twins:
$$\sum_{n \ge 2}\frac{\cos nx}{\ln n} \qquad\text{and}\qquad \sum_{n \ge 2}\frac{\sin nx}{\ln n} .$$
The shares fall, but so slowly that not even the sum of their squares is finite.

:::piece twins
:::

*Let the sums go further.* (To the cosines we have added $\frac32 + 2\cos x$; you will see why.)

Both converge at each point between $0$ and $2\pi$.

:::try both
Why?
+++ A hint
The bound for $s_n$ was proved by a cut. How did we deal with what stands behind the cut?
+++ Ours
For a fixed $x$ with $0 < x < 2\pi$ the sums $\sin mx + \dots + \sin jx$ and $\cos mx + \dots + \cos jx$ are at most $\frac1{\sin(x/2)}$ in size, for all $m$ and $j$. The factors $\frac1{\ln n}$ fall to $0$. So from $m$ on each further piece of the series is at most $\frac1{\ln m}\cdot\frac1{\sin(x/2)}$, and this tends to $0$ for $m \to \infty$.
:::

So both series define a function between $0$ and $2\pi$. Near $0$ both grow beyond all bounds. Are they the Fourier series of these functions? One of them is, and the other is not the Fourier series of anything.

## The one that is not

Here the sums $s_n$ from the beginning return.

:::law What sines must obey
Let $f$ be real, with the period $2\pi$, and let $|f|$ have a finite integral over one round. Let $b_n = \frac1\pi\int_0^{2\pi}f(x)\sin nx\,dx$, and suppose $b_n \ge 0$ for all $n \ge 1$. Then
$$b_1 + \frac{b_2}2 + \frac{b_3}3 + \dots$$
is finite.
:::

:::try obey
Prove it with $|s_n| \le 1 + \pi$.
+++ Ours
We have
$$\sum_{n=1}^N\frac{b_n}n = \frac1\pi\int_0^{2\pi}f(x)\sum_{n=1}^N\frac{\sin nx}n\,dx = \frac1\pi\int_0^{2\pi}f(x)s_N(x)\,dx .$$
This is at most $\frac{1 + \pi}\pi\int_0^{2\pi}|f|$, for each $N$. And since all terms are at least $0$, the sums converge.
:::

The sine waves with the heights $\frac1n$ never agree, and this is why they make a good measuring instrument: they measure each $f$ without exploding.

:::try nofunction
Show that $\sum\frac{\sin nx}{\ln n}$ is not the Fourier series of any function for which $|f|$ has a finite integral.
+++ A hint
Is $\sum\frac1{n\ln n}$ finite?
+++ Ours
It is not. The terms from $2^j + 1$ to $2^{j+1}$ are $2^j$ in number, and each is at least $\frac1{2^{j+1}\ln 2^{j+1}}$. Together they make at least $\frac1{2(j+1)\ln 2}$, and the sum of these over all $j$ is infinite. So the law is violated.
:::

So there are series of waves that converge at every point and do not come from any function that one can integrate. The sum exists, but one cannot calculate its shares from it by an integral.

## The one that is

With cosines it is different, and the reason is again that something is never below zero.

:::law Falling and hollow
Let $a_0, a_1, a_2, \dots$ tend to $0$, and let the steps $a_n - a_{n+1}$ get smaller and smaller, without ever being negative. Then $\frac{a_0}2 + \sum_{n \ge 1}a_n\cos nx$ converges for $0 < x < 2\pi$ to a function that is never below zero. It is the Fourier series of this function, and the mean of the function is $\frac{a_0}2$.
:::

:::try hollow
Prove it. Let $D_j = 1 + 2\cos x + \dots + 2\cos jx$, and let $F_{j+1}$ be the average of $D_0, \dots, D_j$. You know that $F_{j+1}$ is never below zero.
+++ A hint
Write $2\cos nx = D_n - D_{n-1}$, and sort the sum by the $D_n$. Do the same once more with $D_n = (n + 1)F_{n+1} - nF_n$.
+++ Ours
Put $u_n = a_n - a_{n+1}$ and $v_n = u_n - u_{n+1}$. Both are at least $0$. Twice the sum up to $N$ is
$$\sum_{n=0}^{N-1}u_nD_n + a_ND_N = \sum_{n=0}^{N-2}v_n(n + 1)F_{n+1} + u_{N-1}NF_N + a_ND_N .$$
For $0 < x < 2\pi$ the numbers $D_N$ and $NF_N$ stay bounded for $N \to \infty$. So the last two terms tend to $0$, and twice the limit is $\sum_{n \ge 0}v_n(n+1)F_{n+1}(x) \ge 0$.

The mean of each $F_{n+1}$ is $1$. And $\sum v_n(n + 1) = \sum_nu_n = a_0$, since $Nu_N$ tends to $0$: for falling $u$ with a finite sum this is always so. As nothing is negative here, one may [exchange the sum and the integral](A:ana.measure.monotone). So the limit has the mean $\frac{a_0}2$, and the series of the functions $v_n(n+1)F_{n+1}$ converges to it in the mean. So one may calculate the shares term by term. The wave $\cos mx$ has in $F_{n+1}$ the coefficient $2\left(1 - \frac m{n+1}\right)$ for $m \le n$, and $\sum_{n \ge m}v_n(n + 1 - m) = \sum_{n \ge m}u_n = a_m$. This is right.
:::

The numbers $3, 2, \frac1{\ln 2}, \frac1{\ln 3}, \dots$ fall in this way. That is why we have put $\frac32 + 2\cos x$ in front.

:::read R:dev.ana.fourier.divergence.half-of-a-small-sum | Two series, one function?
If two series of waves converge at every point to the same sum, they have the same coefficients. Georg Cantor proved this, and from it came his theory of sets.
:::

So [the sum of a series of waves determines its coefficients](A:ana.fourier-pointwise.uniqueness), even if no integral can find them. For the sine series from above only this remains.

How can one prove such a thing without integrals of $f$? Bernhard Riemann had the idea to integrate the *waves* twice. Let $\sum c_ne^{inx}$ converge to $0$ at every point. Then [the $c_n$ tend to $0$](A:ana.fourier-pointwise.uniqueness.proof). Divide each of them by $-n^2$:
$$G(x) = \frac{c_0x^2}2 - \sum_{n \ne 0}\frac{c_n}{n^2}e^{inx} .$$
This converges uniformly, so $G$ is continuous. If one could differentiate twice, one would get back the series, that is $0$. One cannot. But Riemann showed that [something weaker is true](A:ana.fourier-pointwise.second-differences): at each $x$
$$\frac{G(x + h) + G(x - h) - 2G(x)}{h^2} \to 0 \qquad\text{for } h \to 0 .$$

:::try line
Let $G$ be continuous and real on an interval from $a$ to $b$, and let this be true at each point between them. Show that $G$ is a straight line there.
+++ A hint
Take away the line through the two ends, so that $G(a) = G(b) = 0$. If $G$ is positive somewhere, subtract a very flat parabola that is still below it at this point.
+++ Ours
Suppose that $G(p) > 0$ after taking away the line. Let $K(x) = G(x) - \varepsilon(x - a)(b - x)$, with $\varepsilon > 0$ so small that still $K(p) > 0$. Taking away the line changes no second difference, and for the parabola they are always $-2h^2$. So the second differences of $K$, divided by $h^2$, tend to $2\varepsilon > 0$.

Now $K(a) = K(b) = 0$ and $K(p) > 0$. So $K$ has its highest point $x$ strictly between $a$ and $b$. There $K(x + h) + K(x - h) - 2K(x) \le 0$ for all small $h$. So the limit cannot be positive. This is a contradiction. If $G$ is negative somewhere, look at $-G$.
:::

:::try finish
Finish Cantor's proof: all $c_n$ are $0$.
+++ A hint
The sum over $n \ne 0$ has the period $2\pi$. What does this say about the parabola and the line?
+++ Ours
We apply the last task to the real and the imaginary part, on each interval. So $G(x) = ux + v$ for all $x$. Hence $\frac{c_0x^2}2 - ux - v$ is equal to the sum over $n \ne 0$, which has a period and is therefore bounded. So $c_0 = 0$ and $u = 0$. What is left is $\sum_{n \ne 0}\frac{c_n}{n^2}e^{inx} = -v$ for all $x$, with a finite sum of sizes. The shares of a constant function are $0$ for $n \ne 0$. So all $c_n$ are $0$.
:::

The proof never asks for the area under the sum. It only asks where a curve is highest.

:::found
Two series with the same shares can differ as day and night. The cosines are a sum of hills that are never below zero. The sines would need a function that nobody can integrate.
:::

# Your turn
@ What keeps the waves from agreeing?

If you meet a series of waves, ask first for the sum of the sizes. If it is finite, everything is easy. If not, ask what keeps the waves from agreeing: falling shares, a good order, or a weight that is never below zero.

## Four problems

:::try falling
Let $a_1 \ge a_2 \ge a_3 \ge \dots \ge a_n \ge 0$, with $a_1 > 0$. Show that
$$a_1\sin x + \frac{a_2\sin 2x}2 + \dots + \frac{a_n\sin nx}n$$
is positive for $0 < x < \pi$.
+++ Ours
With $a_{n+1} = 0$ the sum is $\sum_{k=1}^n(a_k - a_{k+1})s_k(x)$. No factor is negative, all $s_k(x)$ are positive, and at least one factor is positive, since they add up to $a_1$.
:::

:::try positive
Let $f$ be continuous with the period $2\pi$, and let all its shares $c_n$ be real and at least $0$. Show that the sum of all $c_n$ is finite, so that the series comes back uniformly.
+++ A hint
Look at the averages $A_N$ at the point $0$.
+++ Ours
We have $A_N(0) = \sum_{|n|<N}\left(1 - \frac{|n|}N\right)c_n$. As a mean of values of $f$, with a weight that is never below zero, it is at most the largest value $M$ of $|f|$. All terms are at least $0$. So for a fixed $K$ we have $\sum_{|n| \le K}\left(1 - \frac{|n|}N\right)c_n \le M$ for all $N > K$. Let $N$ tend to infinity: $\sum_{|n| \le K}c_n \le M$ for each $K$.
:::

:::try perfect
Can one choose the signs of $N \ge 2$ waves so that $|P(x)| = \sqrt N$ at every point?
+++ A hint
Then $P\overline P$ would be constant. Which wave has the highest frequency in this product?
+++ Ours
No. The product $P(x)\overline{P(x)}$ contains the wave $e^{i(N-1)x}$, and it arises in only one way, from the last wave of $P$ and the first one of $\overline P$. Its coefficient is $\pm1$. But a constant function has no such share.
:::

:::try integrate
Let $f$ have the period $2\pi$, let $|f|$ have a finite integral over one round, and let $c_0 = 0$. Put $F(x) = \int_0^xf$. Show that the Fourier series of $F$ comes back uniformly, even if that of $f$ converges nowhere. What does this say about the integral of $f$ from $a$ to $b$?
+++ A hint
How far does $F$ go up and down in one round?
+++ Ours
The function $F$ is continuous, and it has the period $2\pi$, since $c_0 = 0$. Its ways up and down in one round add up to at most $\int|f|$. So its series comes back uniformly. By integration by parts its shares are $\frac{c_n}{in}$ for $n \ne 0$. Therefore
$$\int_a^bf = \lim_{N\to\infty}\sum_{0<|n|\le N}c_n\int_a^be^{inx}\,dx .$$
One may always integrate a Fourier series wave by wave, whether it converges or not.
:::

## Still open

**The order of the waves.** In 1964 Pyotr Ulyanov asked whether one can add the waves of each continuous function in such an order that the series comes back uniformly. For some functions whose series fails in the usual order, another order helps. On 22 December 2026 [a paper](https://arxiv.org/abs/2612.36759) by Kenier Castillo and Stefano Serra-Capizzano appeared which says that the answer is no: for most continuous functions, in a certain sense of the word, each order fails at some points. We have read the statement, and not checked the proof.

**Waves in the plane.** For functions of two variables one has the waves $e^{i(mx + ny)}$. In which order should one add them? One can take all with $m^2 + n^2 \le R^2$ and let $R$ grow. Let the square of $|f|$ have a finite integral. Does the series then come back at almost every point? [A work of 2019](https://arxiv.org/abs/1901.03028) calls this question open, and we have not found an answer since. On the line it is Carleson's theorem.

:::answer 3
Your answer. **When does a Fourier series give the function back?**
:::

:::ours
It depends on whether the waves can agree. If the sizes of the shares have a finite sum, they can do no harm, and the series comes back uniformly in each order. This is so for smooth functions. Otherwise the waves must cancel, and there are several reasons for which they do. If the function is continuous and the shares are at most $\frac C{|n|}$, for example because the function has only finitely many hills, then the sums come back, since they stay close to their late averages. If the values change by at most $L|x - y|^\alpha$, they come back too, since the sum up to $N$ is worse than the best choice of waves only by a factor like $\ln N$. Continuity alone is not enough, but then the failure is confined to few points. In all this the order matters: the same waves can explode if one takes the loudest first. And what helps again and again is a sum that is never below zero. Its waves cannot hide anything.
:::

:::found
- The sums $\sin x + \frac{\sin 2x}2 + \dots + \frac{\sin nx}n$ are positive between $0$ and $\pi$, for each $n \ge 1$.
- If the sizes of the shares have a finite sum, the series comes back uniformly in every order.
- A continuous function with finitely many hills in a round comes back uniformly.
- Signs can be chosen so that $2^m$ waves of strength $1$ never rise above $\sqrt2\cdot\sqrt{2^m}$.
- If one adds the loudest waves first, a series can explode that comes back in the usual order.
- For a continuous function the sum up to $N$ is at most $2 + \ln(2N + 1)$ times as far away as the best sum of waves up to $N$.
- There are series of waves that converge everywhere and are not the Fourier series of any function that one can integrate.
:::
