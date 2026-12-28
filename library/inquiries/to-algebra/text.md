title: One clap
question: What does one answer tell about all others?
design: to-algebra
needs: derivatives and integrals, integration by parts, sequences and finite sums, complex numbers and their exponential, chances for repeated tosses of a coin
colour: #37506b
form: chapters

# A balloon in a great church
@ How can one bang know a whole building?

In the year $2010$ Bissera Pentcheva recorded in Hagia Sophia, the great domed building in Istanbul, what the building makes of the bang of a popping balloon. It went on sounding for more than ten seconds. Later a choir sang in a concert hall in California. Microphones took up the voices, a computer calculated, and the audience heard the choir as it would sound under the dome in Istanbul.

The choir had not sung there for this. All that the computer knew about the building was the bang.

:::try guess
How can one bang know what a building does with every voice? What must be true of the building for this to work? Write down what comes to your mind.
+++ Ours
Two things came to ours. A song can be cut into very short pieces, and each of them is a little bang. And the building must treat each of these bangs alike, whatever came before it and whenever it comes. We shall see that no more is needed.
:::

A digital recording is a list of numbers $u = (u_0, u_1, u_2, \dots)$, one for each short step of time. The shortest sound is a single click, $\delta = (1, 0, 0, \dots)$. Let a small room answer the click by
$$k = (1, 0, \tfrac12, 0, 0, \dots) .$$
So one hears the click itself, and two steps later an echo that is half as strong.

:::try small
What does this room make of the recording $u = (2, 4, 0, 0, \dots)$? What have you used about the room?
+++ Ours
The first number is a click that is twice as loud. It gives $(2, 0, 1, 0, \dots)$. The second one is a click that is four times as loud and comes one step later. It gives $(0, 4, 0, 2, \dots)$. Together they are $(2, 4, 1, 2, 0, \dots)$.

We have used that a louder click has a louder answer, that a later click has the same answer later, and that answers add up.
:::

:::piece room
:::

*Build a recording and a room.* At the beginning the room is the one above, twice as loud. The bars in the lower row are stacked from the answers to the single clicks.

Let $T$ stand for what a room does with recordings. We need two properties. $T$ is *linear*: the answer to a sum is the sum of the answers, and a recording that is twice as loud has an answer that is twice as loud. And $T$ has *no clock*: if one sings one step later, one hears the same one step later. Such a $T$ we call a room, whether or not it has walls.

:::law One click is enough
Let $T$ be a room and $k$ its answer to one click. Then for every recording $u$ and every time $n$
$$(Tu)_n = k_nu_0 + k_{n-1}u_1 + \dots + k_1u_{n-1} + k_0u_n .$$
:::

What was sung at the time $j$ has the age $n - j$ at the time $n$, and the room answers it by $k_{n-j}$. For recordings with finitely many numbers this is only what we have just done. But a recording may go on without end, and linearity speaks of finite sums.

:::try rest
Prove the law for endless recordings. Fix a time $n$. Split $u$ into finitely many clicks and a rest that has not begun yet at the time $n$. What does the room do with the rest?
+++ A hint
The rest is some recording $w$ that is played $n + 1$ steps later.
+++ Ours
As there is no clock, the answer to the rest is $Tw$, played $n + 1$ steps later. Up to the time $n$ this is silent. So at the time $n$ only the answers to finitely many clicks are heard, and they add up to the formula.
:::

On the way we have found something that we had not assumed. *The future is not heard in the present.* A room without a clock cannot know what will be sung.

:::try devices
Which of these can be learned from one click? A device that takes the mean of the last two numbers. One that multiplies the $n$-th number by $n$. One that cuts everything above $1$ down to $1$. One that plays each recording twice as fast, by leaving out every second number.
+++ Ours
Only the first. The second one has a clock. A click at the time $0$ gives nothing, and one at the time $5$ comes out five times as loud. The third is not linear. A click of the size $1$ passes unchanged, and one of the size $10$ does not. The fourth is linear, but a click one step later is left out altogether.
:::

The sum in the law is one that everybody has calculated. It is the rule for multiplying two polynomials or power series:
$$(k_0 + k_1z + k_2z^2 + \dots)(u_0 + u_1z + \dots) = k_0u_0 + (k_1u_0 + k_0u_1)z + \dots$$
So write a recording as $u(z) = u_0 + u_1z + u_2z^2 + \dots$, where $z^n$ says no more than "$n$ steps later". Then *a room is a multiplication*, $Tu = k(z)\,u(z)$. This has consequences that one would not guess from the walls.

:::try tworooms
A recording is played in one room, and what is heard there is recorded and played in a second one. Does it matter which room comes first? Can two rooms, one after the other, swallow a sound completely, if neither of them is silent?
+++ A hint
Look at the first number that is not $0$, in the recording and in both answers to a click.
+++ Ours
The result is $k(z)\,l(z)\,u(z)$ in both cases, so the order does not matter. If $u$ begins with $u_a \neq 0$ at the time $a$, $k$ with $k_b$ and $l$ with $l_c$, then at the time $a + b + c$ one hears $k_bl_cu_a$, and nothing before it. This is not $0$. So nothing can be swallowed completely.
:::

:::answer 0
A first answer, however rough. **What does one answer tell about all others?** Think of the building. What does the bang tell, and what allows it to tell so much?
:::

# Taking the echo away
@ Can one hear the singer without the room?

If a room is a multiplication, then one should be able to divide. Somebody has recorded a voice in the small room with the echo, and we would like to have the voice alone.

:::try unecho
A room adds an echo that comes one step later and is $c$ times as strong, so $v_n = u_n + c\,u_{n-1}$. Find $u$ from $v$.
+++ A hint
Either go step by step, or divide by $1 + cz$.
+++ Ours
$u_0 = v_0$, then $u_1 = v_1 - cu_0$, and so on. This gives
$$u_n = v_n - c\,v_{n-1} + c^2v_{n-2} - \dots \pm c^nv_0 .$$
In other words, $\frac1{1 + cz} = 1 - cz + c^2z^2 - \dots$. So the echo is taken away by another room, which adds infinitely many echoes with alternating signs.
:::

:::try whichrooms
Which rooms can be undone?
+++ Ours
Those with $k_0 \ne 0$. Then the equation at the time $n$ reads $v_n = k_0u_n + {}$ something known, and gives $u_n$. If $k_0 = 0$, the room begins with a delay. No room can undo it, because it would have to answer before it is asked. But if one allows to play the result earlier, every room can be undone, with the exception of the silent one.
:::

This even throws a new light on the balloon. It did not have to be a balloon. If any recording $u$ is played in an unknown room and $v$ comes back, then $k(z) = \frac{v(z)}{u(z)}$. *One answer to one sound, whatever sound it was, tells all others*, as long as it was not silence. So why does one pop a balloon and not simply ask somebody to sing?

:::try singer
In a room you play $u = (1, 2, 0, 0, \dots)$, and you record $v$ with an error of $0.01$ in the first number and none after it. How wrong is the number $k_{10}$ that you calculate? What if you play $(2, 1, 0, 0, \dots)$ instead?
+++ A hint
The error of $k$ is the error of $v$, divided by $1 + 2z$.
+++ Ours
$\frac{0.01}{1 + 2z} = 0.01\,(1 - 2z + 4z^2 - \dots)$. The error doubles at each step, and $k_{10}$ is wrong by $0.01 \cdot 2^{10} = 10.24$. After ten more steps it is wrong by more than ten thousand.

With $(2, 1)$ we get $\frac{0.01}{2 + z} = 0.005\left(1 - \frac z2 + \frac{z^2}4 - \dots\right)$, and the error at $k_{10}$ is $0.000005$.
:::

Both sounds are made of the same two numbers. In principle both tell everything. But a sound that begins softly and then becomes loud is a bad question, since every small mistake at the start is blown up. A click is a good question.

:::piece undo
:::

*A melody is played in a room with one echo, and recorded with small errors.* Make the echo stronger, and look at what becomes of the melody when the echo is taken away. Then try to do it from the end.

How bad can the errors become? Let $h$ be the answer to one click of the room that undoes $k$, so $h(z)\,k(z) = 1$.

:::law The price of undoing
If each number of $v$ is wrong by at most $\varepsilon$, then the calculated $u_n$ is wrong by at most
$$\varepsilon\left(|h_0| + |h_1| + \dots + |h_n|\right),$$
and for real numbers there are errors for which it is wrong by exactly this.
:::

:::try worsterrors
Prove it. For which errors is the bound reached? What does this give for one echo of the strength $c > 0$?
+++ Ours
The error of $u_n$ is $h_ne_0 + h_{n-1}e_1 + \dots + h_0e_n$, if $e$ is the error of $v$. As $|e_j| \le \varepsilon$, this is at most the given sum. It is reached if $e_j$ is $\varepsilon$ with the sign of $h_{n-j}$.

For one echo $|h_j| = c^j$. If $c < 1$, the error is never more than $\frac\varepsilon{1 - c}$. For $c = 1$ it may grow like $n\varepsilon$, and for $c > 1$ it may grow like $c^n$.
:::

So an echo that is weaker than the voice can be taken away, and one that is louder cannot? Not so fast.

:::try backwards
Let $c > 1$, and let the voice be over at some time, so that $u_n = 0$ from some $N$ on. Find a way to calculate $u$ in which errors never exceed $\frac\varepsilon{c - 1}$.
+++ A hint
If the echo is louder than the voice, treat the echo as the voice.
+++ Ours
From $v_{n+1} = u_{n+1} + c\,u_n$ we get $u_n = \frac1c\left(v_{n+1} - u_{n+1}\right)$. Begin at the end, where $u_{n+1} = 0$, and walk backwards in time:
$$u_n = \frac{v_{n+1}}c - \frac{v_{n+2}}{c^2} + \frac{v_{n+3}}{c^3} - \dots$$
The error is at most $\varepsilon\left(\frac1c + \frac1{c^2} + \dots\right) = \frac\varepsilon{c - 1}$. A machine in the concert hall cannot do this, for it would have to know the future. But somebody with a finished recording can.
:::

Only the echo that is exactly as loud as the voice remains. There neither way works, and there is a good reason. The recording $u = (1, -1, 1, -1, \dots)$ gives $v = (1, 0, 0, 0, \dots)$. *This room swallows a tone*, all but its first click. What has not come through can be brought back by no calculation, if there is the slightest noise.

:::try factors
Let a room have finitely many echoes, $k(z) = (1 - c_1z)(1 - c_2z)\cdots(1 - c_dz)$ with complex numbers $c_i$. For which $c_i$ is there a bound for the errors that holds for all $n$?
+++ A hint
If $|h_0| + |h_1| + \dots$ is finite, then $h(z)$ converges for all $|z| \le 1$. And $h(z)\,k(z) = 1$.
+++ Ours
There is a bound exactly if all $|c_i| < 1$. In this case each factor is undone by $1 + c_iz + c_i^2z^2 + \dots$, for which the sum of the absolute values is finite. For a product of such series it is finite too, because it is at most the product of the sums.

If some $|c_i| \ge 1$, then $z = \frac1{c_i}$ satisfies $|z| \le 1$ and $k(z) = 0$. If the sum for $h$ were finite, $h(z)$ would be a number, and $h(z)\,k(z) = 1$ would say $0 = 1$.
:::

# A tap on a swing
@ What is a click if time flows?

A recording has steps. But a swing moves without steps, and so does everything in nature that we push. Let $x$ be the way of a swing with a little friction, and let $g(t)$ be the force with which it is pushed:
$$x'' + 2c\,x' + x = g(t), \qquad x(0) = x'(0) = 0 .$$
Here $0 \le c < 1$, and the unit of time is chosen such that the factor of $x$ is $1$. Everything is as before. The law is linear, and it does not contain the time, so the swing has no clock. What is a click?

:::try tap
Push with the force $\frac1\varepsilon$ during the short time $\varepsilon$, and then no more. What does the swing do when $\varepsilon$ is very small?
+++ A hint
During the push $x'' $ is about $\frac1\varepsilon$, and everything else is small in comparison.
+++ Ours
During the push the speed grows from $0$ to about $\varepsilon \cdot \frac1\varepsilon = 1$. In so short a time the swing has hardly moved. So after the tap it is still in its place and has the speed $1$. From then on nobody pushes. *The answer to a tap is a free motion*, the one that begins with $k(0) = 0$ and $k'(0) = 1$.
:::

With $\omega = \sqrt{1 - c^2}$ this motion is
$$k(t) = \frac1\omega\,e^{-ct}\sin\omega t .$$

:::try free
Check this. What does it become without friction?
+++ Ours
$k = \frac1\omega e^{-ct}\sin\omega t$ is a combination of $e^{\lambda t}$ with $\lambda = -c \pm i\omega$. These two numbers have the sum $-2c$ and the product $c^2 + \omega^2 = 1$, so they are the roots of $\lambda^2 + 2c\lambda + 1$, and $k'' + 2ck' + k = 0$. At $0$ we have $k = 0$ and $k' = \frac1\omega \cdot \omega = 1$. Without friction $k = \sin t$.
:::

Now cut any push into short pieces. The piece at the time $s$ is a tap of the strength $g(s)\,ds$. At the time $t$ it has the age $t - s$. Its answer is $k(t - s)\,g(s)\,ds$, and we add up.

:::law One tap is enough
Let $g$ be continuous for $t \ge 0$. The swing that starts at rest and is pushed by $g$ moves by
$$x(t) = \int_0^tk(t - s)\,g(s)\,ds .$$
:::

:::try check
The way in which we found this is no proof. Give one, by putting the formula into the equation. Why is there no other motion from rest?
+++ A hint
The time $t$ stands at two places in the formula. So the derivative has two terms.
+++ Ours
$x' = k(0)g(t) + \int_0^tk'(t - s)g(s)\,ds$, and the first term is $0$. Then $x'' = k'(0)g(t) + \int_0^tk''(t - s)g(s)\,ds$, where the first term is $g(t)$. So
$$x'' + 2cx' + x = g + \int_0^t(k'' + 2ck' + k)(t - s)\,g(s)\,ds = g .$$
For the difference $d$ of two motions from rest there is no push, so $d'' + 2cd' + d = 0$. Then $\left(d'^2 + d^2\right)' = 2d'(d'' + d) = -4c\,d'^2 \le 0$. The sum $d'^2 + d^2$ begins at $0$ and cannot grow, so $d = 0$.
:::

:::piece taps
:::

*A push is replaced by a few taps.* Each tap gets its own answer, and the thick curve is their sum. How many taps are needed until it can hardly be told from the true motion?

One writes $k * g$ for this integral. It is the product of power series once more, with an integral in place of the sum. Again the order does not matter, as one sees by putting $t - s$ in place of $s$.

:::try switch
A tap has to be short and strong, and not everything survives that. Instead you switch on a steady push $g = 1$ at the time $0$ and write down the motion $y(t)$. Can you find $k$ from it?
+++ A hint
Write the formula for $y$ and put $r = t - s$.
+++ Ours
$y(t) = \int_0^tk(t - s)\,ds = \int_0^tk(r)\,dr$, so $k = y'$. The answer to a switch tells everything as well. But one has to take a derivative, and a small trembling of the pen becomes a large error. The gentle question has its price too.
:::

Whoever knows the answer to a tap can do more than predict. They can also plan.

:::try stop
A swing at rest gets a tap of the strength $1$ at the time $0$. When and how strongly do you have to tap it again so that it stands still afterwards, and for ever? Begin without friction.
+++ A hint
Look for $\tau$ and $q$ with $k(t) + q\,k(t - \tau) = 0$ for all $t \ge \tau$.
+++ Ours
Without friction $\sin t + \sin(t - \pi) = 0$. So a second tap in the same direction and of the same strength, half a swing later, stops it. At this moment the swing passes its lowest point with the speed $-1$.

With friction take $\tau = \frac\pi\omega$. Then $k(t - \tau) = \frac1\omega e^{-ct}e^{c\tau}\sin(\omega t - \pi) = -e^{c\tau}k(t)$. So the second tap needs the strength $q = e^{-c\pi/\omega}$, a little less than the first.
:::

:::try crane
A load hangs on a crane and is at rest. If the crane suddenly starts to move with its full speed, the load swings, and one has to wait until it calms down. How can the crane start so that the load does not swing at all after a short while?
+++ A hint
Seen from the crane, a sudden start with the speed $V$ is a tap on the load.
+++ Ours
Start with *half* of the speed. Half a swing later go to the full speed. Seen from the crane the load gets two equal taps in the same direction, half a swing apart, and by the calculation above it stands still after the second one. (For small swings and without friction.) In the same way the crane stops in two steps.
:::

# One rate at a time
@ Which pushes come out as they went in?

A room turns a click into a long noise. Is there anything that passes through every room and keeps its shape? Then we could describe a room by what it does to these shapes.

Suppose that somebody pushes with $e^{pt}$, and has done so for ever. We take a linear thing without a clock, and we suppose that its answer $y(t)$ exists.

:::try shape
What can $y$ be? Use only that there is no clock.
+++ A hint
If one plays $e^{pt}$ later by $s$, it is $e^{p(t-s)} = e^{-ps}e^{pt}$. So playing later is the same as playing softer.
+++ Ours
The answer to $e^{p(t-s)}$ is $y(t - s)$, as there is no clock. It is also $e^{-ps}y(t)$, as the thing is linear. Put $t = s$: $y(0) = e^{-ps}y(s)$, so $y(s) = y(0)\,e^{ps}$. The answer is a multiple of the push.
:::

So for each number $p$ the whole machine shrinks to a single number $K(p)$, by which $e^{pt}$ is multiplied. This is true for complex $p$ as well. For $p = i\omega$ it says that a pure tone comes out of every room as the same tone, only louder or softer, and shifted in time. No room can turn one tone into another.

:::try number
Find $K(p)$ for the swing in two ways, once from the equation and once from the answer to a tap.
+++ Ours
From the equation: $x = K\,e^{pt}$ gives $(p^2 + 2cp + 1)\,K\,e^{pt} = e^{pt}$, so $K = \frac1{p^2 + 2cp + 1}$.

From the tap: the push has gone on for ever, so the answer at the time $t$ is $\int_0^\infty k(s)\,e^{p(t-s)}\,ds$, where $s$ is the age of each tap. So
$$K(p) = \int_0^\infty e^{-ps}\,k(s)\,ds,$$
if this integral exists. In particular the integral is one over the polynomial.
:::

The integral has a second meaning, which has nothing to do with swings. If interest is added at every moment at the rate $p$, then one euro today becomes $e^{pt}$ euros after the time $t$. So one euro that is paid after the time $t$ is worth $e^{-pt}$ today. And a stream of payments $f(t)$ has the *price*
$$F(p) = \int_0^\infty e^{-pt}f(t)\,dt .$$

It is usually called the Laplace transform of $f$, but the word price says better what it is. To describe a machine by the numbers $K(p)$ is to describe a stream by what it is worth at each rate of interest. We take streams that are continuous, or have a few jumps, and we ask only for rates at which the integral of $e^{-pt}|f(t)|$ is finite.

:::try simple
Find the prices of $1$, of $t$, and of $e^{-bt}$. What is the price of the rate of change $f'$? Suppose that $e^{-pt}f(t)$ tends to $0$.
+++ Ours
$\frac1p$, then by parts $\frac1{p^2}$, and $\frac1{p + b}$. For $f'$ integrate by parts:
$$\int_0^\infty e^{-pt}f'(t)\,dt = -f(0) + p\int_0^\infty e^{-pt}f(t)\,dt = p\,F(p) - f(0) .$$
A derivative has become a multiplication by $p$.
:::

:::law Prices multiply
Let $f$ and $g$ have prices $F(p)$ and $G(p)$ at the rate $p$. Then $f * g$ has the price $F(p)\,G(p)$.
:::

:::try multiply
Prove it. Where do you exchange two integrals?
+++ Ours
The price of $f * g$ is the integral of $e^{-pt}f(t - s)\,g(s)$ over all pairs with $0 \le s \le t$. Write $e^{-pt} = e^{-p(t-s)}e^{-ps}$ and add up first over $t$, for a fixed $s$. With $r = t - s$ this gives $\int_0^\infty e^{-pr}f(r)\,dr = F(p)$ for each $s$. What is left is $F(p)\int_0^\infty e^{-ps}g(s)\,ds$. One may exchange the order, since the integral of the absolute values is finite.
:::

So a sum over the whole past is again a product. For the swing this means $X = K \cdot G$: the price of the motion is the price of the push, divided by the polynomial. An equation with derivatives has turned into a division.

:::try solve
Solve $x' + 2x = e^{-t}$ with $x(0) = 3$ in this way.
+++ Ours
$pX - 3 + 2X = \frac1{p + 1}$, so $X = \frac3{p + 2} + \frac1{(p + 1)(p + 2)}$. The second fraction is $\frac1{p + 1} - \frac1{p + 2}$. So $X = \frac1{p + 1} + \frac2{p + 2}$, and this is the price of $x = e^{-t} + 2e^{-2t}$. Put it into the equation, and it is right.
:::

:::try rhythm
A swing without friction is pushed in its own rhythm, $x'' + x = \sin t$, from rest. Here $X = \frac1{(p^2 + 1)^2}$, and the denominator is $0$ *twice* at $p = i$ and $p = -i$. What does the swing do?
+++ A hint
The price of $t\,f(t)$ is $-F'(p)$. Try it on $\cos t$, whose price is $\frac p{p^2 + 1}$.
+++ Ours
$-\left(\frac p{p^2 + 1}\right)' = \frac{p^2 - 1}{(p^2 + 1)^2}$ is the price of $t\cos t$. The price of $\sin t$ is $\frac1{p^2 + 1} = \frac{p^2 + 1}{(p^2 + 1)^2}$. The difference is $\frac2{(p^2 + 1)^2}$. So
$$x = \frac12\left(\sin t - t\cos t\right) .$$
The swing goes higher and higher, by the same amount in each round. Whenever a push has a rhythm that is also a root of the polynomial, the root is counted twice, and a factor $t$ appears.
:::

:::piece tone
:::

*The swing is pushed with a pure tone, and one has waited long enough.* Turn the rhythm and the friction, and look for the greatest answer.

:::answer 1
Answer again. **What does one answer tell about all others?** You know now three ways to ask a machine: with a click, with any sound, and with one tone after the other. What does each of them tell, and how well?
:::

# The price of a promise
@ Do the prices know everything?

In the last calculations we found a stream *with* the right price, and we took it for the right stream. This was dangerous. If two different streams had the same prices, we would have solved nothing.

Here is the question in a clean form. Somebody promises you payments for all time to come, and does not say how large they will be. You may only go to a bank and ask what the promise is worth today. The answer depends on the rate of interest, so you ask for the price at the rate $1$, at the rate $2$, at $3$ and so on.

:::try oneprice
Show that one price is not enough, and that ten are not enough either.
+++ A hint
Take streams that are mixtures of $1, e^{-t}, e^{-2t}, \dots, e^{-10t}$.
+++ Ours
Ask for a mixture $a_0 + a_1e^{-t} + \dots + a_{10}e^{-10t}$ whose price is $0$ at ten given rates. These are ten linear equations for eleven numbers, without a constant term. So there is a solution in which not all numbers are $0$. The mixture is not $0$ either, since otherwise the one with the smallest number $n$ and $a_n \neq 0$ would be alone for large $t$. If one adds this mixture to any stream, the ten prices do not notice it.
:::

With all whole numbers it is different, and there is a proof that tells how to get the stream back from the list. It uses a coin.

Imagine that each payment gets tickets when it is made. A payment at the time $t$ gets $n$ tickets, and each of them wins with the chance $e^{-t}$, independently of the others. Early payments win nearly always, and late ones hardly ever.

:::try tickets
What is the chance that a payment at the time $t$ wins with exactly $j$ of its $n$ tickets? Multiply it by $f(t)$ and take the integral over all times. Show that the result can be calculated from the prices at the rates $1, 2, \dots, n$, if $1 \le j \le n$.
+++ Ours
The chance is $\binom nje^{-jt}(1 - e^{-t})^{n-j}$. If one multiplies out the last power, one gets a sum of terms $e^{-it}$ with $j \le i \le n$. So the integral is a sum of the prices $F(j), \dots, F(n)$ with whole numbers as factors:
$$A_{n,j} = \binom nj\sum_{l=0}^{n-j}(-1)^l\binom{n-j}l\,F(j + l) .$$
:::

If $n$ is large, the number of wins betrays the time. For a payment at the time $t$ about $n\,e^{-t}$ tickets win. So we fix a time $T$ and add up $A_{n,j}$ for all $j \ge n\,e^{-T}$. This counts nearly all payments before $T$ and hardly any after it.

:::law Prices know the promise
Let the integral of $|f|$ over all times be finite, and let $T > 0$. Then
$$\sum_{n\,e^{-T} \le j \le n}A_{n,j} \;\longrightarrow\; \int_0^Tf(t)\,dt \qquad (n \to \infty).$$
So the prices at the rates $1, 2, 3, \dots$ determine all that is paid up to any time, and thereby the stream.
:::

:::try coins
Prove it. How likely is it that a payment at the time $t$ is counted wrongly? For $n$ tosses with the chance $x$ the number of wins is, with a chance of at most $\frac1{4n\delta^2}$, further away from $nx$ than $n\delta$.
+++ A hint
The sum is $\int_0^\infty f(t)\,w_n(t)\,dt$, where $w_n(t)$ is the chance that at least $n\,e^{-T}$ tickets win.
+++ Ours
If $e^{-t}$ differs from $e^{-T}$ by more than $\delta$, the payment is counted wrongly only if the number of wins is further away from $n\,e^{-t}$ than $n\delta$. So $w_n(t)$ differs from $1$ (for $t < T$) or from $0$ (for $t > T$) by at most $\frac1{4n\delta^2}$. For the other $t$, which lie in a short interval around $T$, the difference is at most $1$.

So the sum differs from $\int_0^Tf$ by at most $\frac1{4n\delta^2}\int|f|$ plus the integral of $|f|$ over this short interval. Choose first $\delta$ so small that the second part is small, and then $n$ so large that the first one is.

If two streams have the same prices, then $\int_0^Tf$ is the same for all $T$, and the derivative gives back $f(T)$, wherever $f$ is continuous.
:::

If prices exist only at large rates, as for payments that grow like $e^{at}$, one applies this to $e^{-qt}f(t)$ with a large $q$. Its prices are the prices of $f$ at $q + 1$, $q + 2$ and so on. So all the equations that we have solved are solved.

:::piece promise
:::

*A hidden stream, and what the prices say about the total up to each time.* Take more prices, and then let the bank round them.

:::try ripple
A steady stream pays $1$ per year. Another one pays $1 + \sin\nu t$ with $\nu = 2\pi \cdot 365$, so its payments swing between $0$ and $2$ once a day. How much do their prices differ? The price of $\sin\nu t$ is $\frac\nu{p^2 + \nu^2}$.
+++ Ours
By less than $\frac1\nu$ at every rate, and this is less than $\frac1{2200}$. The two streams are as different as can be on any morning, and still a bank whose prices may be wrong by a thousandth cannot tell them apart at any rate.
:::

There is a reason for this in the formula. The numbers $\binom nj\binom{n-j}l$ are huge and have alternating signs. For $n = 20$ the largest of them is larger than a hundred million. So a hundredth of a cent in the prices can become thousands of euros in the answer. As with the singer, a list may contain everything and still be a bad way to ask.

# What dies out
@ How large can an answer become?

Take the swing again. You push it with a force that never exceeds $1$, in whatever way you like. How far can it go in the worst case? If you push steadily with $1$, it comes to rest at $x = 1$, as one sees from the equation. In its own rhythm one gets further.

:::try worst
Let $k$ be any answer to a tap. Which push $g$ with $|g| \le 1$ makes $x(t) = \int_0^tk(t - s)\,g(s)\,ds$ as large as possible at a given time $t$?
+++ Ours
$x(t) \le \int_0^t|k(t - s)|\,ds$, and one has equality if $g(s)$ is always the sign of $k(t - s)$. So the worst push is the answer to a tap, *played backwards*, of which only the signs are kept. (It jumps, but one can come as near as one likes with continuous pushes.)
:::

:::law Bounded pushes
Let $k$ be the answer to a tap. Every push with $|g| \le 1$ leads to an answer that stays below one common bound if and only if $\int_0^\infty|k(t)|\,dt$ is finite, and then this number is the smallest such bound.
:::

It is the same sum as in the price of undoing, and for the same reason. For the swing we can calculate it.

:::try coth
Show that for the swing with friction $c > 0$ and $\omega = \sqrt{1 - c^2}$ the bound is $\frac{1 + q}{1 - q}$ with $q = e^{-c\pi/\omega}$.
+++ A hint
In each half swing $|k|$ is the same as in the one before, multiplied by $q$. So only the first half swing has to be calculated.
+++ Another hint
Steady pushing with $1$ up to the time $\frac\pi\omega$: which motion is this?
+++ Ours
Let $I = \int_0^{\pi/\omega}k$. This is the place of the swing after a half swing of steady pushing with $1$. The motion under this push is $x = 1 - e^{-ct}\left(\cos\omega t + \frac c\omega\sin\omega t\right)$, since this satisfies the equation and starts from rest. At $t = \frac\pi\omega$ it is $1 + q$.

After it come $q(1 + q)$, $q^2(1 + q)$ and so on, and the sum is $\frac{1 + q}{1 - q}$.
:::

For $c = 0.1$ this is $6.39$. A pure tone of the strength $1$ in the best rhythm brings the swing only to $5.03$, and a steady push to $1$. The worst push does not swing gently. It jumps from full force in one direction to full force in the other.

:::piece worst
:::

*The same swing under three pushes that never exceed $1$.*

:::try settle
Let $\int|k|$ be finite, for any linear thing without a clock, and let the push $g(t)$ be bounded and tend to a number $G$. Show that the answer tends to $G \cdot \int_0^\infty k$. What is this number for the swing?
+++ A hint
Write $x(t) = \int_0^tk(r)\,g(t - r)\,dr$, and split the integral at a large fixed $r = R$.
+++ Ours
For $r \le R$ the number $g(t - r)$ is as near to $G$ as we like, if $t$ is large. So this part tends to $G\int_0^Rk$. With $|g| \le M$ the rest is at most $M\int_R^\infty|k|$, and this is small if $R$ is large. So $x(t)$ tends to $G\int_0^\infty k$.

The integral is the price $K(0)$ at the rate $0$. For the swing it is $1$. A push that has calmed down long ago is all that counts in the end, and what came before is forgotten.
:::

Without friction $q = 1$, and there is no bound. How can one see this from the equation, without solving it? Let us take any equation of this kind,
$$P(D)\,x = x^{(n)} + a_{n-1}x^{(n-1)} + \dots + a_1x' + a_0x = g ,$$
with the polynomial $P(p) = p^n + a_{n-1}p^{n-1} + \dots + a_0$. A tap changes the highest derivative that has a say. So $k$ is the free motion with $k = k' = \dots = 0$ and $k^{(n-1)} = 1$ at the time $0$, and as for the swing one gets $x = k * g$ and the price $K(p) = \frac1{P(p)}$.

:::try roots
Show that the answers to all bounded pushes are bounded if and only if every root of $P$ has a negative real part.
+++ A hint
If $\int|k|$ is finite, then $|K(p)| \le \int|k|$ for every $p$ whose real part is not negative.
+++ Ours
*If the roots are as required*: a free motion is a mixture of $t^je^{\lambda t}$, where $\lambda$ runs over the roots. If all of them have a negative real part, the integral of $|t^je^{\lambda t}|$ is finite, and so is $\int|k|$.

*If there is a root $\lambda$ whose real part is $0$ or more*: suppose that $\int|k|$ were finite. Then $|K(p)| \le \int e^{-\mathrm{Re}(p)t}|k(t)|\,dt \le \int|k|$ for all $p$ with $\mathrm{Re}(p) \geq 0$. But $K(p) = \frac1{P(p)}$ grows beyond all bounds, if $p$ comes to $\lambda$ from the right. So $\int|k|$ is not finite, and by the law there is no common bound for the answers.
:::

:::try one
In the last step a little is missing. If there is no common bound for all pushes, is there also a *single* bounded push whose answer is not bounded?
+++ A hint
If $\lambda = i\nu$, push in the rhythm $e^{i\nu t}$. If the real part is positive, a short push is enough.
+++ Ours
Yes. Let $\lambda$ be a root with a real part that is not negative, and push with $g = e^{i\nu t}$, where $\nu$ is the imaginary part of $\lambda$. Suppose that the answer $x$ were bounded. Its price at $p$ would be at most $\frac C{\mathrm{Re}(p)}$ for $\mathrm{Re}(p) > 0$, with some number $C$. But this price is $\frac1{P(p)\,(p - i\nu)}$.

If $\lambda = i\nu$, take $p = i\nu + r$ with a small $r > 0$. Then $P(p)$ is at most a multiple of $r$, so the price is at least a multiple of $\frac1{r^2}$, and this is more than $\frac Cr$ in the end. If $\mathrm{Re}(\lambda) > 0$, then the price grows beyond all bounds near $\lambda$, while $\frac C{\mathrm{Re}(p)}$ does not. Both are impossible. (If the numbers in the equation are real, one takes the real or the imaginary part of this push.)
:::

So a glance at the roots tells whether a machine calms down. The roots are complex numbers, and nobody has ever seen one on a playground. But a real part is a rate of dying out, and an imaginary part is a rhythm, and both can be heard after a single tap.

:::answer 2
Answer once more. **What does one answer tell about all others?** A tap tells the motion under every push. What does it tell about the worst push? What do the prices tell, and what do you see in the roots before you calculate anything?
:::

# The hidden hill
@ Can one undo a sum over heights?

So far the machine was known and the answer was wanted, or the other way round. Here is a riddle in which nobody mentions a machine.

Behind a curtain there is a hill with a smooth track that leads down to its foot. You may let a bead go at any height you like, and you measure how long it takes to come down. You try ten centimetres, then half a metre, then a whole metre. *The clock always shows the same time.* What does the track look like?

:::piece beads
:::

*Three tracks of the same length and height, and three beads that are let go from different places.* On which track do they arrive together?

Without friction a bead that starts at the height $h$ has at the height $y$ the speed $\sqrt{2g(h - y)}$, whatever the track looks like. Let $s(y)$ be the length of the track from the foot up to the height $y$. The piece between $y$ and $y + dy$ has the length $s'(y)\,dy$. So the time is
$$T(h) = \frac1{\sqrt{2g}}\int_0^h\frac{s'(y)}{\sqrt{h - y}}\,dy .$$

:::try powers
Let the length be $s(y) = L\,y^b$ with some $b > 0$. How does the time depend on $h$? Which $b$ gives equal times? You do not have to calculate the integral.
+++ A hint
Put $y = hz$.
+++ Ours
$\int_0^h\frac{Lb\,y^{b-1}}{\sqrt{h - y}}\,dy = h^{b - 1/2} \cdot \int_0^1\frac{Lb\,z^{b-1}}{\sqrt{1 - z}}\,dz$. So the time grows like $h^{b - 1/2}$. On a straight slope $b = 1$, and from four times the height it takes twice as long. For equal times we need $b = \frac12$, so the height grows with the *square* of the length.
:::

So one track is found. Is it the only one? For that we have to undo the sum. Look at it once more. The height $h$ stands in the place of the time, and the integral is $k * s'$ with the answer to a tap $k(t) = \frac1{\sqrt t}$. The clock in the riddle is a room, and we want to take away its echo.

:::try twice
What would undo it? The boldest idea is to send the result through *the same room* again. Calculate $\int_0^t\frac1{\sqrt{t - s}} \cdot \frac1{\sqrt s}\,ds$.
+++ A hint
Put $s = t\sin^2\theta$.
+++ Ours
$\sqrt{s(t - s)} = t\sin\theta\cos\theta$ and $ds = 2t\sin\theta\cos\theta\,d\theta$. So the integral is $\int_0^{\pi/2}2\,d\theta = \pi$, for every $t > 0$.
:::

A room whose answer to a tap is the constant $\pi$ adds up everything that has come so far and multiplies it by $\pi$. So our room, used twice, is an ordinary integral. *Used once, it is half an integral.* And an integral can be undone.

:::law The hill from the times
Let $s$ be continuous with $s(0) = 0$, and let it have a continuous derivative for $y > 0$ with $s' \ge 0$. Then the times determine the length:
$$s(y) = \frac{\sqrt{2g}}\pi\int_0^y\frac{T(h)}{\sqrt{y - h}}\,dh .$$
:::

:::try abel
Prove it, and find the length for equal times $T(h) = \tau$.
+++ Ours
With $k = \frac1{\sqrt t}$ we have $\sqrt{2g}\,T = k * s'$. So $\sqrt{2g}\;k * T = k * (k * s') = (k * k) * s' = \pi\int_0^ys' = \pi s(y)$. (In the second step we have changed the order of a double integral over $0 < v < h < y$. This is allowed, because everything is positive.)

For $T = \tau$ we get $s(y) = \frac{\sqrt{2g}\,\tau}\pi \cdot 2\sqrt y$. So $s^2 = 8ry$ with $r = \frac{g\tau^2}{\pi^2}$, and there is no other possibility.
:::

Niels Henrik Abel published this in $1823$, when he was about twenty years old, for a body that falls along a curve. That the curve of equal times is a cycloid, the way of a point on the rim of a rolling wheel, had been found by Christiaan Huygens in $1659$. Huygens began with the curve, and Abel began with the times.

:::try cycloid
Let the track lie in a vertical plane and go upwards all the time. Show that it is given by $x = r(\varphi + \sin\varphi)$, $y = r(1 - \cos\varphi)$. How high can it be at most?
+++ A hint
Calculate the length of this curve from $0$ to $\varphi$. You need $1 + \cos\varphi = 2\cos^2\frac\varphi2$.
+++ Ours
$x'^2 + y'^2 = r^2\left((1 + \cos\varphi)^2 + \sin^2\varphi\right) = 2r^2(1 + \cos\varphi) = 4r^2\cos^2\frac\varphi2$. So the length is $s = 4r\sin\frac\varphi2$, and $s^2 = 16r^2\sin^2\frac\varphi2 = 8r \cdot r(1 - \cos\varphi) = 8ry$. For $\varphi \le \pi$ this is right. A track in a plane that goes up to one side is determined by its length up to each height, because $x'^2 = s'^2 - 1$. (Here the dash means the derivative in $y$.)

At $\varphi = \pi$ the track is vertical and has the height $2r$. It cannot go on, since no track is shorter than its height. For a time of one second $2r = \frac{2g\tau^2}{\pi^2}$ is about two metres.
:::

:::try faster
Is there a track, in space or in a plane, for which the time is proportional to the height, so that from half the height it takes half the time?
+++ A hint
No bead is faster than one that falls freely.
+++ Ours
No. Falling freely from the height $h$ takes the time $\sqrt{\frac{2h}g}$. The formula for $T$ says the same: $s' \geq 1$ gives $T(h) \ge \frac1{\sqrt{2g}} \cdot 2\sqrt h$. If $h$ is small, a multiple $ch$ of the height is less than this. So not every list of times belongs to a hill, and the length that Abel's formula gives has to pass this test.
:::

:::try stairs
Is the hill now really known? Find another track with the same times.
+++ Ours
Roll up the plane of the track like a sheet of paper, with the vertical lines kept vertical. Heights and lengths do not change, so the times do not change either. The track may wind like the stairs in a tower. All that the bead feels, and all that the clock tells, is how steep the track is at each height.
:::

# When one clap is not enough
@ Which machines keep a secret?

We have asked for two things only, that causes add up and that there is no clock. If one of them is missing, one clap may tell very little. Let us see how much is lost in each case, and whether the two are really enough.

*A machine with a clock.* Think of a hall whose doors are slowly opened during the concert. Causes still add up. But a clap at the time $5$ is answered in another way than one at the time $0$.

:::try clock
A linear machine takes lists of $100$ numbers and gives back lists of $100$ numbers. The future is not heard in the present. How many numbers must one know to know the machine, if it has a clock, and how many if it has none?
+++ Ours
With a clock one needs the answer to a click at each time $j$, and it can be different from $0$ from the time $j$ on. These are $100 + 99 + \dots + 1 = 5050$ numbers. Without a clock $100$ are enough. So one needs a hundred claps in the first case and one in the second.
:::

*A machine in which causes do not add up.* A loudspeaker that is turned up too far cuts the peaks. Here no list of claps helps, for the answer to a sum need not have anything to do with the answers to its parts. One symptom is often easy to hear. A tone no longer comes out as a tone.

:::try square
A device gives back the square of what it hears. What does it make of $\cos t$, and of $\cos 5t + \cos 6t$? Has it a clock?
+++ Ours
It has no clock. $\cos^2t = \frac12 + \frac12\cos2t$, which is a tone of twice the rhythm. And $(\cos5t + \cos6t)^2$ contains $2\cos5t\cos6t = \cos t + \cos11t$. So two high tones produce a low one that nobody has played.
:::

*A machine without a beginning.* In our recordings there was always a first number, and we used it more than once. What if sound has been going on for ever? Let us look at lists that are endless in both directions, $\dots, u_{-1}, u_0, u_1, \dots$

:::try deaf
Take all lists that tend to a limit far back in the past. Let $M$ be the machine that answers $u$ by the constant list, in which every number is this limit. Show that $M$ is linear and has no clock. How does it answer a click?
+++ Ours
The limit of a sum is the sum of the limits, and the limit of $cu$ is $c$ times that of $u$. So $M$ is linear. If the list is played later, its limit far back is the same, and the constant list played later is the same list as well. So $M$ has no clock.

A click has the limit $0$, and the answer to it is silence. *This machine is deaf to every clap*, however long one goes on clapping, if there is only a first clap. And yet it does not always give $0$. It answers the list $1, 1, 1, \dots$ by itself.
:::

So a clap does not tell everything after all? The machine $M$ hears only what has been from eternity. For it a long row of claps never becomes a steady tone. It is ruled out if one asks in addition that what is heard now depends only little on the far past. For recordings with a first moment we did not need this, since the past was finite.

:::try listen
A machine is linear. You are allowed to clap only twice, at the times $0$ and $5$, and both answers are the same, only shifted by five steps. May you conclude that it has no clock?
+++ Ours
No. It could answer all clicks alike with the exception of the one at the time $3$. Or it could repeat itself after five steps, like a hall in which a door opens and closes in this rhythm. That there is no clock cannot be found out by any finite number of claps. One has to know it, for example because the walls do not move.
:::

*A machine that runs in a circle.* If time closes up to a circle, a click still tells everything. But one thing changes. Take lists $(u_0, u_1, u_2, u_3)$, where after $u_3$ comes $u_0$ again.

:::try circle
Let one room answer the click by $(1, 1, 1, 1)$ and another by $(1, -1, 0, 0)$. What happens if a sound goes through both? What was different in the rooms with a beginning?
+++ Ours
The second room answers every sound by a list whose sum is $0$, because it takes from each number the one before it. The first room replaces each number by the sum of all four. So after both one hears nothing at all, whatever was played.

With a beginning this is impossible, because the first sound of each answer meets the first sound of the other, and nothing can cancel it. On a circle there is no first sound.
:::

So a room on a circle need not be undone even in principle, and one learns less from an ordinary sound there. If one plays $(1, 1, 1, 1)$ in an unknown round room, one only learns the sum of its answer to a click. *One answer tells all others, but it has to be the answer to a good question.*

## Four problems

:::try pill
**A pill every eight hours.** After one pill the blood contains $k(t)$ of a drug at the time $t$, and $\int_0^\infty k(t)\,dt = A$ is finite. Suppose that the body has no clock and that doses add up. Now a pill is taken every $\tau$ hours for a long time. What is the mean amount in the blood in the long run? You know nothing else about $k$, only that $k \ge 0$.
+++ A hint
Think of the pills as having been taken for ever. Then the blood contains $k(t) + k(t + \tau) + k(t + 2\tau) + \dots$, if the last pill was taken the time $t$ ago. (For exceptional $t$ this sum may be infinite, but these $t$ have no weight in a mean.)
+++ Ours
Take the mean over $0 \le t \le \tau$. The integral of $k(t + n\tau)$ over this interval is the integral of $k$ from $n\tau$ to $(n + 1)\tau$. So all these intervals fit together, and the mean is $\frac A\tau$. One needs only the area under the curve of a single pill. If one takes half a pill twice as often, the mean is the same. The ups and downs never become larger by this, and as a rule they become smaller.
:::

:::try dice
**Two strange dice.** Throwing a die and adding its number to what one has is a room: a click at the place $n$ becomes six clicks of the strength $\frac16$ at $n + 1, \dots, n + 6$. So a die is a polynomial, $\frac16(z + z^2 + \dots + z^6)$. Find two other dice, with six sides and positive whole numbers on them, whose sum has exactly the same chances as that of two ordinary dice.
+++ A hint
$z + z^2 + \dots + z^6 = z\,(1 + z)(1 + z + z^2)(1 - z + z^2)$. Distribute the factors of the square in a new way.
+++ Another hint
At $z = 1$ each die must give $6$, and each must contain the factor $z$. The factor $1 - z + z^2$ is $1$ at $z = 1$.
+++ Ours
The factors $1 + z$ and $1 + z + z^2$ have the values $2$ and $3$ at $z = 1$. So each die needs one of each of them, and one factor $z$. Only the two factors $1 - z + z^2$ can be moved, and both have to go to the same die:
$$z(1 + z)(1 + z + z^2) = z + 2z^2 + 2z^3 + z^4,$$
$$z(1 + z)(1 + z + z^2)(1 - z + z^2)^2 = z + z^3 + z^4 + z^5 + z^6 + z^8 .$$
One die has the sides $1, 2, 2, 3, 3, 4$ and the other $1, 3, 4, 5, 6, 8$. (The factors cannot be split further with whole numbers. So there is no other pair.)
:::

:::try feedback
**A room that hears itself.** A microphone stands before its own loudspeaker: $v_n = u_n + v_{n-1} + v_{n-2}$. What is the answer to one click? Find a formula for it, and tell from the polynomial alone that it howls.
+++ A hint
$v(z)\,(1 - z - z^2) = u(z)$. Write $1 - z - z^2 = (1 - az)(1 - bz)$.
+++ Ours
The click gives $1, 1, 2, 3, 5, 8, \dots$, each number the sum of the two before it. We have $a + b = 1$ and $ab = -1$, so $a = \frac{1 + \sqrt5}2$ and $b = \frac{1 - \sqrt5}2$. Now
$$\frac1{(1 - az)(1 - bz)} = \frac1{a - b}\left(\frac a{1 - az} - \frac b{1 - bz}\right),$$
and the number at $z^n$ is $\frac{a^{n+1} - b^{n+1}}{\sqrt5}$. As $|a| > 1$, the answer to a click grows without end. One sees it from the root $\frac1a = 0.618$ of the polynomial, whose absolute value is less than $1$.
:::

:::try half
**A third of an integral.** For $a > 0$ let $J_a$ be the room with the answer $\frac{t^{a-1}}{\Gamma(a)}$ to a tap, where $\Gamma(a) = \int_0^\infty e^{-t}t^{a-1}\,dt$. Find the price of this answer. What is $J_a$ followed by $J_b$? Now find $\int_0^1x^{a-1}(1 - x)^{b-1}\,dx$ without calculating an integral.
+++ A hint
Put $pt = r$ in the integral for the price.
+++ Ours
The price is $\frac1{\Gamma(a)}\int_0^\infty e^{-pt}t^{a-1}\,dt = p^{-a}$. So $J_a$ followed by $J_b$ has the price $p^{-a-b}$, which is that of $J_{a+b}$, and as prices know everything, it is $J_{a+b}$. For $a = 1$ the room adds up everything, which is an integral. So $J_{1/3}$ used three times is one integral.

The answer of the two rooms to a tap at the time $1$ is
$$\int_0^1\frac{s^{a-1}}{\Gamma(a)} \cdot \frac{(1 - s)^{b-1}}{\Gamma(b)}\,ds = \frac1{\Gamma(a + b)} .$$
So the integral is $\frac{\Gamma(a)\,\Gamma(b)}{\Gamma(a + b)}$. For $a = b = \frac12$ we know that it is $\pi$, and it follows that $\Gamma\left(\frac12\right) = \sqrt\pi$.
:::

## Still open

**Will it ever be exactly silent?** A machine hears itself, $v_n = c_1v_{n-1} + \dots + c_dv_{n-d}$ with whole numbers $c_i$, and it is given its first $d$ numbers. Is there a moment at which it gives exactly $0$? One can calculate one number after the other. But if no $0$ comes, when may one stop? For $d \le 4$ there is a method. For larger $d$ the question, which is named after Thoralf Skolem, was open for decades. In December $2026$ several authors announced methods for all $d$. These proofs were only a few weeks old when this was written, and most of them had not been checked by others. And even with such a method another question remains: *is there one that a person could use, because it stops soon enough?*

**How much of a room is in its clap?** We have asked what a room does with sounds. One can also ask what the room looks like. In $2013$ a group around Ivan Dokmanić showed how to find the walls of a room without inner corners from the first echoes of one clap, if it is heard by a few microphones and the places are not chosen too unluckily. Real rooms have pillars, niches and doors, behind which the sound creeps around corners. For them we know of no such theorem.

:::answer 3
**What does one answer tell about all others?** Answer for the last time. Say what has to be true of a machine, which questions are good ones, what becomes of derivatives and of sums over the past, and which machine is deaf to every clap.
:::

:::ours
**Our answer.** If causes add up, if there is no clock, and if there is a first moment, one answer tells all others. Every sound is a row of claps, each push is a row of taps, and the answers are added up, each with its own age.

This sum over the past is a product. For recordings it is the product of power series, and for streams the prices are multiplied, at each rate for itself. So one can often divide. In this way one takes away an echo, solves an equation in which derivatives occur, and finds a hill from the times of the beads.

The prices know everything, and a coin shows how to get it back from them. But to know in principle is not the same as to know with a noisy microphone. What small errors do is told by the sum of the absolute values of the undoing answer, and this is finite or infinite according to where the zeros of a polynomial lie. The same kind of sum tells how far a swing can be driven by a push that never exceeds $1$.

Where time runs in a circle, some sounds teach little. Where there never was a beginning, a machine can be deaf to every clap. And where causes do not add up, one answer may tell nothing but itself.
:::

:::found
- Why one bang is enough for a building, and which devices cannot be learned from one click
- That any sound except silence will do in place of a click, but a sound that begins softly is a bad question
- How to take away an echo that is louder than the voice, from the end
- How a crane starts so that its load does not swing
- That a derivative becomes a multiplication and a sum over the past a product
- How to find a stream of payments from its prices, with tickets and a coin
- The worst push for a swing: the answer to a tap, played backwards
- Half an integral, and the hill on which all beads arrive together
- A machine that is deaf to every clap
:::
