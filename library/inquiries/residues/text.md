title: How often round?
question: What does an integral round a loop pick up?
design: residues
needs: complex numbers and the exponential function; what it costs to walk along a curve, and that a holomorphic function charges nothing for a round trip in a disc; power series; derivatives of polynomials; R:dev.ana.complex.goursat.round-trip; R:dev.ana.complex.removable.mended-by-a-square; R:dev.ana.complex.argument.dog-on-a-leash; R:dev.ana.complex.winding.never-a-half
colour: #5c2e91
form: chapters

# Two nails
@ Can a picture hang on two nails that do not hold it?

A picture hangs on a string, and the string runs over two nails. If one nail comes out, the other one still holds. That is why one takes two.

Now do it as badly as possible. Lay the string round both nails so that the picture hangs, but falls as soon as *either* nail is pulled out. It does not matter which one.

:::piece nails
:::

*Lay the string round the nails, turn by turn, and then pull out a nail.* Between two turns the string comes back to the middle. A turn and the same turn backwards, one right after the other, come undone.

:::try hangs
Find such a string.
+++ A hint
If the right nail is gone, all turns round it are gone too. What remains must come undone by itself. So each turn round the left nail must be taken back somewhere.
+++ Another hint
If you take it back at once, it comes undone at once. What could stand in between?
+++ Ours
Left forwards, right forwards, left backwards, right backwards. Without the right nail there remains left forwards, left backwards, and this comes undone. Without the left nail it is the same with right. But with both nails no turn stands next to its own opposite, and the string does not come undone.
:::

A. Spivak posed this puzzle in 1997. It goes on with three nails, and with a hundred.

:::try three
Hang the picture on three nails so that it falls whenever one of them is pulled out. How many turns do you need? And how many for four nails?
+++ A hint
Call the string that you have found $w$. It falls apart if one of two nails is missing. What happens if you treat $w$ like one single turn?
+++ Ours
Do $w$, then a turn round the third nail, then $w$ backwards, then the third nail backwards. If the third nail is missing, $w$ and $w$ backwards come undone. If one of the others is missing, $w$ is already nothing, and the two turns round the third nail meet. That is $4 + 1 + 4 + 1 = 10$ turns.

For four nails take such a string $w$ for the first two and $v$ for the other two, and do $w$, $v$, $w$ backwards, $v$ backwards. This makes $16$ turns. If one doubles the nails again and again, one needs $n^2$ turns for $n$ nails.
:::

## Counting turns

How often does a string run round a nail? Stand at the nail and follow the string with your eyes, from its beginning to its end. If it is closed, you look in the end in the same direction as at the beginning. So you have turned round a whole number of times. Turns to the left count $+1$, turns to the right $-1$. This is the **winding number** of the closed curve round this point.

:::read R:dev.ana.complex.winding.never-a-half | Why is it always a whole number?
A curve runs round a point, comes back and has done so a whole number of times. The half is never left over.
:::

Our string runs round the left nail once forwards and once backwards. Its winding number there is $0$. Round the right nail it is $0$ as well. If you count, the string goes round nothing at all. And yet the picture hangs.

So counting turns is a crude thing. Keep this in mind, because in the next chapters we shall do nothing but count turns. An integral round a loop in the complex plane does just that, and it will tell us how eleven horses can finish a race, why the shower turns cold, and how many dots lie in a polygon. Only at the end do we come back to the nails and ask what the counting has forgotten.

:::answer 0
A first answer, however rough. **What does an integral round a loop pick up?**
:::

# The one that charges
@ Which powers want money for a round trip?

Walk along a curve and pay at each step: the value of the function times the step, both as complex numbers. In the limit of small steps the sum is the integral $\int f(z)\,dz$. [A function that is holomorphic in a disc](R:dev.ana.complex.goursat.round-trip) charges nothing for a closed walk in this disc.

But what if there is a hole in the disc, a point where the function is not defined? Let us take the simplest functions of this kind, the powers $z^k$ with negative $k$, and walk once round the hole.

:::piece climb
:::

*Walk round the circle, for one power after the other.* On the right stands what has been paid so far.

With almost every power you get back all you have paid. Only with $z^{-1}$ the sum climbs straight up, and in the end $2\pi i$ is missing.

:::try powers
Explain it. Why does the walk round the circle cost nothing for $z^{-2}$, and $2\pi i$ for $z^{-1}$?
+++ A hint
If $f$ is the derivative of a function $F$, then the walk from $a$ to $b$ costs $F(b) - F(a)$.
+++ Ours
For $k \ne -1$ the function $z^k$ is the derivative of $\frac{z^{k+1}}{k+1}$, also round the hole. At the end of the round trip this function has the same value as at the beginning, so the trip costs nothing.

For $k = -1$ put $z = e^{it}$. A small step is $ie^{it}\,dt$, and the value of $z^{-1}$ is $e^{-it}$. The product is $i\,dt$. Each step costs the angle by which one has turned, times $i$. In the whole round this is $2\pi i$.
:::

So $\frac1z$ is a meter for the angle. If one walks along any closed curve round the hole, near or far, it also charges for changes of the distance, but these cancel in the end. What remains is $2\pi i$ times the winding number. The other powers are gone.

:::try general
Write a point of the walk as $z = re^{it}$, where $r$ and $t$ change along the way. What does a small step cost for $\frac1z$?
+++ Ours
The step is $dz = e^{it}\,dr + ire^{it}\,dt$. Divided by $z$ this is $\frac{dr}r + i\,dt$. The first part adds up to the change of $\ln r$, which is $0$ on a closed walk. The second part adds up to $i$ times the whole turn.
:::

## The residue

Most holes that one meets are **poles**: near the point $a$ the function is
$$f(z) = \frac{c_m}{(z - a)^m} + \dots + \frac{c_2}{(z - a)^2} + \frac{c_1}{z - a} + h(z)$$
with a function $h$ that is holomorphic near $a$ too. Of all this only $c_1$ counts. It is called the **residue** of $f$ at $a$, that which remains.

:::law What a loop pays
Let $f$ be holomorphic in a disc, but for finitely many poles. Let $\gamma$ be a closed curve in the disc that is made of finitely many smooth pieces and meets no pole. Then
$$\oint_\gamma f(z)\,dz = 2\pi i\sum_a n_a r_a ,$$
where $n_a$ is the winding number of $\gamma$ round the pole $a$, and $r_a$ is the residue there.
:::

:::try strip
Why? Use that a function which is holomorphic in the whole disc charges nothing.
+++ A hint
Subtract something from $f$ at each pole.
+++ Ours
At each pole $a$ take away the finitely many terms with negative powers of $z - a$. Each of these terms is holomorphic away from $a$. So what remains of $f$ has no poles any more, if one gives it the right values there, and it charges nothing. All that is paid is paid for the terms that we have taken away. Of these only $\frac{r_a}{z - a}$ costs something, and it costs $2\pi in_ar_a$.
:::

This is [the residue theorem](A:ana.complex.residue-paths). An integral, a sum of infinitely many tiny payments along a curve, is determined by a few numbers at a few points, and the curve itself does not matter, except for how often it runs round them.

:::read R:dev.ana.complex.removable.mended-by-a-square | What else can happen at a hole?
Some holes can be mended, at some the function tends to infinity, and near the others it comes close to every number.
:::

One must be able to find residues. Usually it is easy.

:::try simple
Let $p$ and $q$ be holomorphic near $a$, with $q(a) = 0$ and $q'(a) \ne 0$. Show that the residue of $\frac pq$ at $a$ is $\frac{p(a)}{q'(a)}$. What is it for $\frac1{1 + z^2}$ at the point $i$?
+++ Ours
Near $a$ we have $q(z) = (z - a)g(z)$ with a holomorphic $g$ and $g(a) = q'(a) \ne 0$. So $\frac{p}{q} = \frac1{z - a}\cdot\frac pg$, and $\frac pg$ is holomorphic near $a$ with the value $\frac{p(a)}{q'(a)}$ there. Its power series begins with this number, and divided by $z - a$ this gives the residue.

For $\frac1{1 + z^2}$ at $i$ it is $\frac1{2i}$.
:::

Here is a first test. On the line the integral $\int_{-R}^R\frac{dx}{1 + x^2}$ tends to a number. Close the way by a large half circle above. On it the function is at most $\frac1{R^2 - 1}$, and the length is $\pi R$, so this part tends to $0$. The loop runs round $i$ once. So the integral is $2\pi i\cdot\frac1{2i} = \pi$. Nobody has asked for the arctangent.

:::found
Going round a hole costs nothing for all powers but one. What remains is a number at each pole, multiplied by how often the curve runs round it.
:::

# All round everything
@ What is left if nothing lies outside?

Draw a curve with the equation $y = P(x)$, where $P$ is a polynomial with different real roots. At each root lay the tangent. Now climb along each tangent until you are one unit higher, and look how far you have moved sideways on the way, to the right or to the left.

:::piece slopes
:::

*Pull the roots apart and together.* Below, the ways sideways are laid one after the other. (The curve is always stretched upwards so that it fits the picture.)

They always lead back to the start. For two roots you see it at once, since a parabola has the same slope on both sides, once down and once up. But for four roots, at any places you like?

:::try sideways
Say it as a formula. What have the ways sideways to do with $P'$?
+++ Ours
At the root $a$ the tangent has the slope $P'(a)$. For one unit upwards one has to go $\frac1{P'(a)}$ sideways, to the left if this is negative. So the claim is
$$\sum_{P(a) = 0}\frac1{P'(a)} = 0 .$$
:::

The number $\frac1{P'(a)}$ we have just met. It is the residue of $\frac1P$ at $a$. So the sum is what a loop round *all* roots pays, divided by $2\pi i$. And this can be calculated without knowing a single root.

:::try far
Walk round a very large circle with the radius $R$. What does it cost for $\frac1P$, if $P$ has the degree $n \ge 2$?
+++ A hint
Two things are known: how the cost depends on $R$, and how large it can be at most.
+++ Ours
As soon as all roots lie inside, the cost no longer depends on $R$. On the other hand $|P(z)|$ is at least a fixed positive multiple of $R^n$ on a large circle. So the cost is at most a fixed multiple of $\frac{2\pi R}{R^n}$, and for $n \ge 2$ this tends to $0$. A number that does not change and tends to $0$ is $0$.
:::

This is the whole trick, and it is one of the best that mathematics has. A loop round everything can also be seen as a loop round what lies *outside*. If nothing is there, and the function dies away fast enough, then the loop pays nothing, and all residues inside must cancel.

:::law Nothing outside
Let $P$ be a polynomial of degree $n \ge 2$ with leading coefficient $c$ and $n$ different complex roots, and let $Q$ be a polynomial. If $Q$ has degree at most $n - 2$, then
$$\sum_{P(a) = 0}\frac{Q(a)}{P'(a)} = 0 .$$
If $Q$ has degree $n - 1$ with leading coefficient $b$, the sum is $\frac bc$.
:::

:::try leading
Where does $\frac bc$ come from?
+++ Ours
For large $|z|$ the function $\frac QP$ is $\frac bc\cdot\frac1z$ plus something that is at most a fixed multiple of $\frac1{|z|^2}$. The first part costs $2\pi i\,\frac bc$ on each large circle, and the second part tends to $0$.
:::

It works for complex roots as well, where there is no curve to be seen.

Now a game for three friends. Each thinks of a number, and no two are the same. Call the numbers $a$, $b$, $c$. Then you claim to know the value of
$$\frac{a^2}{(a - b)(a - c)} + \frac{b^2}{(b - a)(b - c)} + \frac{c^2}{(c - a)(c - b)} .$$

:::try game
What is it? And what comes out if you put $1$, or the first powers, or the third powers on top instead of the squares?
+++ A hint
Take $P(z) = (z - a)(z - b)(z - c)$. What is $P'(a)$?
+++ Another hint
For the third powers divide $z^3$ by $P$ with remainder.
+++ Ours
Here $P'(a) = (a - b)(a - c)$, and so on. So the sum is $\sum\frac{Q}{P'}$ with $Q = z^2$, and $n = 3$. The law says $1$, whatever the friends have chosen. With $1$ or with $a$, $b$, $c$ on top the sum is $0$.

For third powers write $z^3 = P(z) + (a + b + c)z^2 + \dots$, where the dots have degree at most $1$. At the roots $P$ vanishes. So the sum is $a + b + c$.
:::

Try it with $a = 1$, $b = 2$, $c = 4$: this gives $\frac13 - \frac42 + \frac{16}6 = 1$.

:::try reciprocal
Let $P$ have the leading coefficient $1$, the degree $n \ge 1$ and $n$ different roots, none of them $0$. What is $\sum\frac1{a\,P'(a)}$?
+++ A hint
Where does $\frac1{zP(z)}$ have poles?
+++ Ours
At the roots, and in addition at $0$. The residue there is $\frac1{P(0)}$. The degree below is $n + 1 \ge 2$, so all residues together are $0$. Hence the sum is $-\frac1{P(0)}$.
:::

So here the far circle was easy to calculate, and it told us something about the poles. One can also use it the other way round, and ask the poles for something that is hard to count.

:::answer 1
You have seen more now. **What does an integral round a loop pick up?**
:::

# Horses that arrive together
@ What does a race have to do with the logarithm of two?

Two horses run a race. There are three results: the first wins, the second wins, or they arrive at the same time. With three horses there are $13$ results, if ties are allowed: $6$ without a tie, $3$ in which two share the first place, $3$ in which two share the last place, and $1$ in which all three arrive together.

:::try count
How can one calculate the number $a_n$ of results for $n$ horses from the numbers before? Find $a_4$.
+++ A hint
Begin with the group of winners.
+++ Ours
Suppose that $k$ horses share the first place, $1 \le k \le n$. There are $\binom nk$ ways to choose them, and then the other $n - k$ have $a_{n-k}$ results among themselves. With $a_0 = 1$ this gives
$$a_n = \sum_{k=1}^n\binom nk a_{n-k} .$$
So $a_4 = 4\cdot13 + 6\cdot3 + 4\cdot1 + 1 = 75$.
:::

The numbers are $1, 3, 13, 75, 541, 4683, \dots$ for one horse, two horses and so on. Arthur Cayley met them in 1859, when he counted trees. Nothing in them looks like an angle or a logarithm. Now divide $n!$ by $2(\ln 2)^{n+1}$ and compare.

:::piece ties
:::

*Take more horses.* The dots on the left belong to the explanation below, and the lowest and the highest may be left out at first.

For ten horses the formula gives $102\,247\,563.005$, and the truth is $102\,247\,563$. One may round, and has counted a hundred million results exactly. How does the logarithm of $2$ get into a race?

## All numbers in one function

Put the numbers into a power series, with $n!$ below, as always when things are divided into groups:
$$H(z) = \sum_{n \ge 0}\frac{a_n}{n!}z^n .$$

:::try exponential
Show that the rule for $a_n$ means $H(z) = \frac1{2 - e^z}$ near $0$.
+++ A hint
Multiply $H(z)$ by $e^z - 1 = \sum_{k \ge 1}\frac{z^k}{k!}$.
+++ Ours
First, the series converges near $0$: from the rule one gets $\frac{a_n}{n!} = \sum_{k \ge 1}\frac1{k!}\cdot\frac{a_{n-k}}{(n-k)!}$, and by induction $\frac{a_n}{n!} \le 2^n$, since $\sum_{k \ge 1}\frac{2^{-k}}{k!} = \sqrt e - 1 < 1$.

Now the coefficient of $z^n$ in $(e^z - 1)H(z)$ is just this sum, so it is $\frac{a_n}{n!}$ for $n \ge 1$, and for $n = 0$ it is $0$. So $(e^z - 1)H(z) = H(z) - 1$. Solve for $H$.
:::

The function $\frac1{2 - e^z}$ is defined in the whole plane, except where $e^z = 2$. On the line this happens only at $\ln 2$. In the plane it happens at infinitely many points, one above the other:
$$z_k = \ln 2 + 2\pi ik \qquad\text{for all whole numbers } k .$$

Divide $H(z)$ by $z^{n+1}$. Then the coefficient $\frac{a_n}{n!}$ becomes the one at $\frac1z$, the one that charges. So a small loop round $0$ costs $2\pi i\,\frac{a_n}{n!}$. Now let the loop grow.

:::try grow
Each time the loop passes one of the points $z_k$, it has to pay there too. How much?
+++ Ours
At $z_k$ the function $2 - e^z$ has the derivative $-e^{z_k} = -2$. So the residue of $\frac{1}{(2 - e^z)z^{n+1}}$ is $-\frac1{2z_k^{n+1}}$.
:::

And far outside? Take a square with its centre at $0$ and the corners $(2N + 1)\pi(\pm1 \pm i)$. On its edges $|2 - e^z|$ is always at least $1$. On the horizontal edges, for instance, $e^z$ is negative, and so $2 - e^z \ge 2$. So the whole trip costs at most the length, $8(2N + 1)\pi$, divided by $\big((2N + 1)\pi\big)^{n+1}$. For $n \ge 1$ this tends to $0$. Again a loop round everything pays nothing. Therefore what is paid at $0$ and what is paid at the points $z_k$ must cancel.

:::law Results of a race
For $n \ge 1$ the number of results of a race with $n$ horses, with ties allowed, is
$$a_n = \frac{n!}2\sum_{k}\frac1{(\ln 2 + 2\pi ik)^{n+1}} ,$$
where $k$ runs through all whole numbers.
:::

No number in this formula is a whole number, and there are infinitely many of them, but together they count horses.

Now the miracle is explained. The nearest pole, $\ln 2 = 0.69\dots$, is nine times as near to $0$ as the next two, at the distance $6.32\dots$ In the power $n + 1$ this is an enormous difference. The far poles contribute almost nothing, and the nearest one gives $\frac{n!}{2(\ln 2)^{n+1}}$.

:::try exact
Show that for $1 \le n \le 15$ one gets $a_n$ exactly by rounding $\frac{n!}{2(\ln 2)^{n+1}}$ to the nearest whole number.
+++ A hint
The other poles contribute at most $n!\sum_{k \ge 1}\frac1{(2\pi k)^{n+1}}$.
+++ Ours
We have $|z_k| > 2\pi|k|$, and the poles come in pairs $\pm k$. So the error is at most $\frac{n!}{(2\pi)^{n+1}}\sum_{k \ge 1}\frac1{k^{n+1}}$, and for $n \ge 1$ the last sum is at most $\frac{\pi^2}6 < 1.65$.

The number $\frac{n!}{(2\pi)^{n+1}}$ gets smaller from $n$ to $n + 1$ as long as $n + 1 < 2\pi$, and afterwards it grows. For $n = 1$ it is $0.026$, and for $n = 15$ it is less than $0.23$. So the error is always less than $0.38$, and rounding is right.
:::

For large $n$ the error grows, but much more slowly than the number itself. So the formula tells how a race behaves. One horse more multiplies the number of results by about $\frac{n+1}{\ln 2}$. And if all results were equally likely, the chance that nobody shares a place would be $\frac{n!}{a_n}$, which is about $2(\ln 2)^{n+1}$.

What we have done works for very many sequences. Put them into a function, and look for the poles nearest to $0$. Where the nearest pole lies says how fast the sequence grows.

:::found
A coefficient is a round trip round $0$. If one lets the loop grow, one pays at the poles instead. The nearest one decides almost everything.
:::

# The shower
@ Why does the water get hotter and hotter, then colder and colder?

You stand under a shower in a strange house. The water is too hot, so you turn the tap a little. Nothing happens, you turn on. Then the cold arrives, much too much of it, and you turn back.

The fault is in the pipe. What you feel now was decided some time ago at the tap. Let us measure time so that the water needs exactly $1$ to come through the pipe. Let $x(t)$ be how much too warm the water leaves the tap. You turn the more quickly the more you feel: the speed is $-k$ times what you feel, and you feel $x(t - 1)$. So
$$x'(t) = -k\,x(t - 1) .$$
The number $k$ says how impatient your hand is. Until the time $0$ the water was one degree too warm.

:::piece shower
:::

*Make the hand faster.* Look at the left picture first. Without the delay, a fast hand would be best.

With a slow hand all goes well. With a fast one it gets worse from swing to swing. Somewhere between $1.5$ and $1.6$ the one turns into the other. Where exactly?

:::try swing
Find a $k$ for which the water swings on forever, always equally far. Try $x(t) = \cos(\omega t)$.
+++ A hint
A cosine, moved by a quarter of its period, is a sine.
+++ Ours
We have $x'(t) = -\omega\sin(\omega t)$. If the delay $1$ is a quarter of the period, that is $\omega = \frac\pi2$, then $x(t - 1) = \cos\left(\frac\pi2t - \frac\pi2\right) = \sin\left(\frac\pi2t\right)$. So the equation holds with $k = \frac\pi2 = 1.5707\dots$
:::

This tells something that one can use in the bathroom. At the border a full swing takes four delays. If it takes eight seconds from hot to hot, then the water needs about two seconds to come through the pipe.

## Which swings can live?

But how do we know that below $\frac\pi2$ all goes well? Look for solutions $x(t) = e^{zt}$ with a complex number $z = u + iv$. Such a solution swings with the speed $v$, and its size is $e^{ut}$. It dies away if $u < 0$ and grows if $u > 0$.

:::try characteristic
For which $z$ is $e^{zt}$ a solution? Show that for $0 < k < \frac\pi2$ all these $z$ have a negative real part.
+++ A hint
Suppose $u \ge 0$. How large can $|z|$ be? What does this say about $v$?
+++ Ours
We need $ze^{zt} = -ke^{z(t-1)}$, so
$$z + ke^{-z} = 0 .$$
Suppose $u \ge 0$. Then $|z| = ke^{-u} \le k < \frac\pi2$. So $|v| < \frac\pi2$ and $\cos v > 0$. But the real part of the equation says $u = -ke^{-u}\cos v < 0$. This is a contradiction.
:::

The equation $z + ke^{-z} = 0$ has infinitely many solutions, and one cannot write them down with the usual functions. Nor does one need to. It is enough to know *how many* of them lie to the right of the vertical axis, and a loop can count that.

:::read R:dev.ana.complex.argument.dog-on-a-leash | How does a loop count zeros?
Walk round a region and watch the value of a function. It runs round $0$ as often as there are zeros in the region.
:::

Let $z$ run down the vertical axis, from far above to far below, and then back round the whole right half in a large half circle. The picture on the right shows what becomes of the axis: the curve of the values $iy + ke^{-iy}$. It is a straight line that wobbles. Look at the place where it first crosses the vertical axis, on both sides of the horizontal one. There $y = \pm\frac\pi2$, and the value is $\pm i\left(\frac\pi2 - k\right)$. As long as $k < \frac\pi2$, the curve passes $0$ on the right. At $k = \frac\pi2$ it runs through $0$. After that it has thrown a small loop round $0$, and [the count](A:ana.complex.argument) has changed from $0$ to $2$. Two zeros have wandered over the axis into the right half, and with them a swing that grows.

Whole numbers do not change by little. They jump, and they can jump only when the curve runs through $0$. That is why one single value of $k$ separates calm from chaos.

## Every course, not only the pure ones

A real course of the water is no pure swing $e^{zt}$. So there is still something to prove.

:::law A calm shower
Let $0 < k < \frac\pi2$, let $x$ be continuous from the time $-1$ on, and let $x'(t) = -k\,x(t - 1)$ for $t > 0$. Then $x(t)$ tends to $0$ for $t \to \infty$, whatever happened from the time $-1$ to the time $0$.

If $k > \frac\pi2$, there are courses that grow beyond all bounds.
:::

:::try calm
Prove the first part. Put $X(z) = \int_0^\infty x(t)e^{-zt}\,dt$.
+++ A hint
The course grows at most exponentially, so the integral exists if the real part of $z$ is large. What does the equation say about $X$?
+++ Another hint
The function $X$ can be continued to the left, until the first zero of $z + ke^{-z}$ comes. Then move the path of integration in the formula that gives $x$ back from $X$.
+++ Ours
As long as $t \le T$, let $M(T)$ be the largest value of $|x|$ from $-1$ to $T$. From $|x'| \le kM$ we get $M(T) \le M(0)e^{kT}$. So $X(z)$ exists for real parts above $k$. Integrate by parts and use the equation:
$$zX(z) - x(0) = -ke^{-z}X(z) - k\int_{-1}^0x(s)e^{-z(s+1)}\,ds .$$
So $X(z) = \frac{G(z)}{z + ke^{-z}}$, where $G(z) = x(0) - k\int_{-1}^0x(s)e^{-z(s+1)}\,ds$ is holomorphic everywhere, and bounded in each vertical strip.

In the strip $|u| \le 1$ the term $ke^{-z}$ is at most $ke$. So for $|z| > ke$ there is no zero, and there are only finitely many zeros in the strip. All have a negative real part. So there is a small $\delta > 0$ such that no zero has a real part of $-\delta$ or more. To the right of this line $X$ has no poles, and $|X(z)|$ is at most a fixed multiple of $\frac1{1 + |z|}$. Its square can therefore be integrated along the lines. By Plancherel's theorem, moving the line from the right to $u = -\delta$ gives that $x(t)e^{\delta t}$ has a finite integral of its square, for $t > 0$. The same is then true of $x'(t)e^{\delta t} = -k\,x(t-1)e^{\delta t}$.

Put $y = xe^{\delta t}$. Then $y$ and $y'$ both have finite integrals of their squares, so $(y^2)' = 2yy'$ has a finite integral. Therefore $y^2$ tends to a limit, and since $\int y^2$ is finite, this limit is $0$. So $x(t)$ even tends to $0$ faster than $e^{-\delta t}$.
:::

:::try grows
And the second part?
+++ A hint
Write $z + ke^{-z} = 0$ as two real equations, and look for a solution with $v$ between $\frac\pi2$ and $\pi$.
+++ Ours
The real part is $u = -ke^{-u}\cos v$, the imaginary part is $v = ke^{-u}\sin v$. Divide them: $u = -\frac{v\cos v}{\sin v}$, which grows from $0$ beyond all bounds when $v$ goes from $\frac\pi2$ to $\pi$. Put this into the second equation: $k = \frac{v}{\sin v}e^{u}$. At $v = \frac\pi2$ the right side is $\frac\pi2$, and for $v \to \pi$ it grows beyond all bounds. So it takes every value $k > \frac\pi2$ in between, and there $u > 0$. The real part $e^{ut}\cos(vt)$ of this solution grows from swing to swing.
:::

The same calculation is made whenever somebody steers with a delay: a ship, a heating, a power station. In real units it is the product that counts, the speed of the hand times the delay. Whoever has a pipe twice as long must be twice as patient.

:::found
A solution dies away if all zeros of a certain function lie on the left. A loop counts how many lie on the right. The count is a whole number, so it changes only when the curve runs through $0$.
:::

# Dots in a polygon
@ Can one weigh an area with dots?

Take paper with dots, one at each point with whole coordinates, and draw a polygon whose corners are dots. Now lay a disc of cardboard on each dot, all of the same size. From each disc cut off what does not belong to the polygon near the dot. A dot inside keeps its whole disc, a dot on an edge keeps half of it, and at a corner a slice remains, as large as the angle there.

:::piece dots
:::

*Pull the corners.* Compare the sum of all slices with the area.

They are equal. The area of the polygon, which may be long and thin and crooked, is the number of discs. Why should the dots know this?

Here is an idea that looks absurd. We have learnt to count points by walking round them: we need a function with a pole at each dot, and the residue $1$ everywhere. If we walk round the polygon, the integral then counts the dots inside.

:::try firstzeta
The sum $\sum\frac1{z - w}$ over all dots $w = m + ni$ would be such a function, but it does not converge. Repair it: show that
$$\zeta(z) = \frac1z + \sum_{w \ne 0}\left(\frac1{z - w} + \frac1w + \frac z{w^2}\right)$$
converges.
+++ A hint
Put the bracket over a common denominator.
+++ Ours
We have $\frac1{z - w} + \frac1w + \frac z{w^2} = \frac{z^2}{w^2(z - w)}$. For $|w| \ge 2|z|$ this is at most $\frac{2|z|^2}{|w|^3}$. On the edge of the square with the corners $m(\pm1 \pm i)$ there are $8m$ dots, all at a distance of at least $m$. So the sum is at most a multiple of $\sum_m\frac{8m}{m^3}$, and this converges. In each bounded region it does so uniformly, if one leaves out the finitely many terms with poles there. So $\zeta$ is holomorphic but for the dots.
:::

This is not Riemann's function of the same name, it comes from Karl Weierstrass. What we have added to make it converge has spoilt the symmetry a little. The dots look the same from each dot, but $\zeta(z + 1)$ is not $\zeta(z)$. How large is the damage?

:::try damage
Show that $\zeta(z + 1) - \zeta(z)$ is a constant, and that it is $\pi$. Show that $\zeta(z + i) - \zeta(z) = -\pi i$.
+++ A hint
[The derivative of $-\zeta$](A:ana.elliptic.weierstrass) repeats itself from dot to dot. The pattern of dots also looks the same after a quarter turn: what is $\zeta(iz)$?
+++ Another hint
Walk once round a unit square with the dot $0$ in its middle. What does it cost, by the residue? And what do opposite sides cost together?
+++ Ours
Since $\zeta'$ does not change if one goes on by $1$ or by $i$, the two differences are constants $p$ and $q$.

If $w$ runs through all dots, so does $iw$. Put this into the series: $\zeta(iz) = \frac1i\zeta(z) = -i\,\zeta(z)$. So $q = \zeta(iz + i) - \zeta(iz) = -i\big(\zeta(z + 1) - \zeta(z)\big) = -ip$.

Now the walk round the unit square. The upper side is the lower one, moved by $i$ and walked backwards. Together they cost $-q$. The right side is the left one, moved by $1$, and it is walked upwards, the left one downwards. Together they cost $ip$. In all we get $ip - q = 2ip$. But inside lies one pole with the residue $1$, so the walk costs $2\pi i$. Hence $p = \pi$ and $q = -\pi i$.
:::

And now comes the trick. We repair the damage with a function that is *not* holomorphic. The mirror map $\bar z$ changes by $1$ if one goes on by $1$, and by $-i$ if one goes on by $i$. So
$$g(z) = \zeta(z) - \pi\bar z$$
repeats itself from dot to dot, in both directions. And what does $\bar z$ cost for a walk round a region, counterclockwise? It costs $2i$ times its *area*.

So let us walk round a polygon with $g$, and suppose for a moment that there are no dots on the edge. The first part counts dots and the second measures the area:
$$\oint g(z)\,dz = 2\pi i\,\big(\text{number of dots inside} - \text{area}\big) .$$

One single integral compares counting and measuring. For a polygon with corners at dots it should be $0$. Why?

:::try cancel
Show that $g(-z) = -g(z)$. Then let an edge lead from the dot $p$ to the dot $q$. What does $g$ do at two points of the edge that are equally far from its middle?
+++ Ours
In the series for $\zeta$ put $-z$ for $z$, and $-w$ for $w$: all signs change. The same is true of $\bar z$. So $g(-z) = -g(z)$.

If $z$ is a point of the edge, the opposite one is $p + q - z$. Since $p + q$ is a dot, $g(p + q - z) = g(-z) = -g(z)$. The values at opposite points cancel, and so do the payments. The edge costs nothing.
:::

Only the dots on the edge are in the way, for there $g$ is infinite. So we walk round them, in a tiny arc inside the polygon. The dots on the edge are then not counted, but the arcs cost something.

:::try arcs
An arc round a dot on the edge has the angle $\alpha$, which is the angle of the polygon there. What does it cost, if it is very small? Finish the proof.
+++ A hint
Near the dot $w$ the function $g$ is $\frac1{z - w}$ plus something bounded.
+++ Ours
We walk round the dot clockwise, by the angle $\alpha$. For $\frac1{z - w}$ this costs $-i\alpha$, whatever the radius. The rest of $g$ is bounded near the dot, and the arc is short, so the rest tends to $0$. If all arcs have the same small radius, what remains of each edge is still symmetric to its middle and costs nothing. So
$$-i\sum\alpha = 2\pi i\,\big(\text{number of dots inside} - \text{area}\big) ,$$
where the sum goes over all dots on the edge. Solve for the area: it is the number of dots inside plus the sum of all $\frac\alpha{2\pi}$. These are the slices.
:::

:::law Weighed dots
Let the corners of a polygon that does not cross or touch itself be points with whole coordinates. Its area is the sum over all points with whole coordinates, each multiplied by the share of a small disc round it that belongs to the polygon.
:::

Georg Pick found a simpler form in 1899.

:::try pick
Show that the area is $I + \frac B2 - 1$, where $I$ is the number of dots inside and $B$ the number of dots on the edge, the corners included.
+++ A hint
What is the sum of the angles of a polygon with $c$ corners?
+++ Ours
It is $(c - 2)\pi$. So the corners together have $\frac{(c-2)\pi}{2\pi} = \frac c2 - 1$ discs. The other $B - c$ dots on the edge have half a disc each. Together this is $\frac c2 - 1 + \frac{B - c}2 = \frac B2 - 1$.
:::

There are simpler ways to [Pick's formula](A:geo.lattice-polytopes.pick). One can cut the polygon into small triangles. Ricardo Diaz and Sinai Robins found the way by the integral in 1995, and it shows something that the triangles do not show: the sum of the dots and the area are two parts of one and the same function.

:::try window
Cut a polygon with its corners at dots out of the inside of another one, like a window. What is the area of what is left?
+++ Ours
The law of the slices holds for the frame as well, since one may subtract: at a dot on the edge of the window, the frame keeps what the window does not have. With $I$ dots inside the frame and $B$ dots on its two edges we have
$$\left(I_1 + \frac{B_1}2 - 1\right) - \left(I_2 + \frac{B_2}2 - 1\right) = I_1 - I_2 + \frac{B_1 - B_2}2 ,$$
where $1$ stands for the outer polygon and $2$ for the window. Here $I_1 = I + B_2 + I_2$, $B_1 + B_2 = B$. So the area is $I + B_2 + \frac{B_1 - B_2}2 = I + \frac B2$. Each window adds $1$ to the formula.
:::

In space this is over. Take the pyramid with the corners $(0, 0, 0)$, $(1, 0, 0)$, $(0, 1, 0)$ and $(1, 1, r)$ for a whole number $r \ge 1$. John Reeve noticed that it contains no point with whole coordinates apart from its four corners. But its volume is $\frac r6$. So no formula can find the volume from the number of points inside and on the surface.

:::answer 2
Dots, horses, a shower. **What does an integral round a loop pick up?**
:::

# What the loop forgets
@ Why does the picture hang after all?

Back to the nails. Put one at the point $0$ and the other at the point $1$ of the complex plane, and let the string be a closed curve. It begins and ends between them. It runs round $0$ forwards, round $1$ forwards, round $0$ backwards and round $1$ backwards.

Whatever function $f$ you take, holomorphic everywhere except at the two nails, the string pays nothing. For a turn backwards costs just the opposite of the turn forwards. To all these integrals our string looks like a string that lies on the floor.

We have not even proved yet that it does not come undone. Perhaps somebody very clever could pull it off? We have only seen that no turn stands next to its opposite.

The reason for the failure is the plus sign. What the loop pays for a turn is a number, and numbers are added. In a sum it does not matter what comes first. But the trick with the nails is only about what comes first.

## A function that remembers

So let us take a function that has a memory. The logarithm is one. Walk once round $0$, and take $\ln z$ with you so that it changes continuously. When you are back, it has become larger by $2\pi i$. The logarithm remembers how often you have been round $0$.

Now walk along the string, with the logarithm in your pocket, beginning with its usual value, and pay
$$\int\frac{\ln z}{z - 1}\,dz .$$

:::try remember
What does the whole string cost? Let $c$ be what the first turn costs, the one round $0$.
+++ A hint
In the second turn, round $1$, the pole charges $2\pi i$ times the value that the logarithm has at $1$. What is this value, after the first turn?
+++ Another hint
In the third turn you walk the first one backwards, and the logarithm goes back with you.
+++ Ours
*First turn, round $0$.* It costs $c$, and at the end the logarithm is larger by $2\pi i$.

*Second turn, round $1$.* The usual logarithm is $0$ at $1$. Ours is $2\pi i$ there. So the turn costs $2\pi i\cdot2\pi i = -4\pi^2$.

*Third turn, round $0$ backwards.* The logarithm begins with the usual value plus $2\pi i$ and loses these $2\pi i$ on the way. It has at each point the value that it had in the first turn. So it costs $-c$.

*Fourth turn, round $1$ backwards.* The logarithm is $0$ at $1$ again. This costs nothing.

All in all the string pays $-4\pi^2$.
:::

This is not $0$. And it proves that the string holds.

:::try holds
Why? What happens to this integral if the string is moved without crossing a nail, while its beginning and end stay where they are?
+++ Ours
At each place of the string, $\ln z$ is an ordinary holomorphic function nearby, and so is $\frac{\ln z}{z - 1}$. If one moves a small piece of the string within a small disc without nails, the payment for this piece does not change, because round trips in the disc are free, and the logarithm arrives at the end of the piece with the same value as before. Each movement is made of such small ones. So the whole payment never changes.

A string that lies together at one point pays nothing. Ours pays $-4\pi^2$. So it cannot be pulled together.
:::

:::law A string that holds
The string that runs round the left nail, round the right one, round the left one backwards and round the right one backwards cannot be pulled off without lifting it over a nail, although its winding number round each nail is $0$.
:::

Divide by $(2\pi i)^2$, and there is a third count. For each turn round the right nail one notes how often one has been round the left one so far, and adds these numbers, with a minus sign if the turn on the right goes backwards.

:::piece memory
:::

*Find a string for which the first two numbers are $0$ and the third is $4$.* Then one where all three are $0$, and the string still hangs.

:::try invisible
Explain the rule of this count, and find a string that even this count does not see.
+++ A hint
For the second part take the string from the beginning, called $w$, and treat it like one turn, as with the three nails. What does the memory count say about $w$ followed by a turn on the left, $w$ backwards and the turn on the left backwards?
+++ Ours
If before a turn round $1$ one has been round $0$ altogether $m$ times, then the logarithm is $2\pi im$ at $1$, and the turn costs $2\pi i\cdot2\pi im$. Backwards it costs the opposite. The turns round $0$ cost something too. But while one adds a multiple of $2\pi i$ to the logarithm, one adds a multiple of $\oint\frac{dz}{z-1}$ round $0$, which is $0$. So each such turn costs $c$ or $-c$, and if the winding number round $0$ is $0$, these cancel.

Take $w$, then $l$, $w$ backwards, $l$ backwards, where $l$ is a turn on the left. Here $w$ changes neither of the first two counts. So the right turns in $w$ and those in $w$ backwards are noted with numbers that are greater by $1$ in the second case. But in $w$ there is one turn forwards and one backwards on the right, so this addition cancels. So the count is $1 - 1 = 0$. And with $w = l\,r\,L\,R$, where capital letters are turns backwards, $w\,l\,W\,L$ is
$$l\;r\;L\;R\;l\;r\;l\;R\;L\;L .$$
No turn stands next to its opposite. There is also one with eight turns, $l\;l\;r\;L\;R\;R\;L\;r$.
:::

Do such strings really hold, now that all three counts have failed? One needs a longer memory. Here is a way to have them all at once. Take two letters $X$ and $Y$, and calculate with them as with numbers, except that $XY$ and $YX$ are different. Write $1 + X$ for a turn round the left nail and $1 + Y$ for a turn round the right one. Backwards this is $1 - X + X^2 - \dots$ and $1 - Y + Y^2 - \dots$, since the product of both must be $1$. Multiply along the string.

:::try letters
Find the three counts in the product. Then show that each string that is pulled tight, with at least one turn, gives something other than $1$.
+++ A hint
Put equal neighbours together. What does $(1 + X)^a$ begin with, if $a$ is a whole number, positive or negative?
+++ Ours
The coefficient of $X$ is the count on the left, the coefficient of $Y$ the one on the right. A term $XY$ arises if one takes $\pm X$ from a turn and $\pm Y$ from a later one. So the coefficient of $XY$ is the count with memory.

Now let the tight string go $a_1$ times round one nail, then $b_1$ times round the other, then $a_2$ times round the first, and so on, where none of these numbers is $0$. Each block gives $(1 + X)^a = 1 + aX + \dots$, and the dots contain only higher powers of $X$. Look at the coefficient of $XYXY\cdots$, with one letter for each block. Each block must give exactly one letter, since two equal letters never stand side by side. So the coefficient is $a_1b_1a_2b_2\cdots$, and this is not $0$.

A turn and its opposite, side by side, give the factor $1$. So a string that comes undone gives $1$. Ours does not.
:::

This is an idea of Wilhelm Magnus. Each of these coefficients is an integral over integrals over integrals, divided by a power of $2\pi i$. Kuo-Tsai Chen [studied such integrals](https://www.ams.org/journals/tran/1975-206-00/S0002-9947-1975-0377960-0) for all kinds of spaces. The simple loop integral is only the first of a long row. It sees how often, and it does not see in which order.

That is its weakness and its strength. Because it forgets the order, it can be calculated by adding. Because it is a whole number times something, it does not notice small disturbances.

:::found
To an integral of a function without memory all strings with the same winding numbers look alike. With a memory that is long enough one sees every string that holds.
:::

# Your turn
@ Which loop would you draw?

If you look for a number, ask whether it is a residue, and of which function. Then draw a loop round it and let it grow, until you can say what the loop pays as a whole. What lies between the two pays the difference.

## Four problems

:::try twoofthree
Hang a picture on three nails so that it still hangs if any one nail is pulled out, but falls as soon as any two are gone. Six turns are enough.
+++ A hint
Go round the three nails one after the other, and then backwards, but in a clever order.
+++ Ours
Go round $a$, $b$, $c$ forwards, and then round $a$, $b$, $c$ backwards, in the *same* order.

If one nail is missing, say $c$, there remains $a$, $b$ forwards, $a$, $b$ backwards. This is the string from the beginning, and it holds. The same is true if $a$ or $b$ is missing. If two nails are missing, a turn and its opposite remain, and the picture falls.
:::

:::try updown
Write the numbers $1, 2, \dots, 2m$ in a row so that they go up, down, up, down, and so on, as in $1\,3\,2\,4$. Let $E_m$ be the number of such rows, with $E_0 = 1$. Désiré André proved in 1879 that
$$\sum_{m \ge 0}\frac{E_m}{(2m)!}z^{2m} = \frac1{\cos z}$$
near $0$. Find a formula for $E_m$ with $m \ge 1$ from the poles. Then put in $m = 1$ and read off the value of $1 - \frac1{27} + \frac1{125} - \frac1{343} + \dots$
+++ A hint
The poles are $\pm\frac\pi2, \pm\frac{3\pi}2, \dots$ On the squares with the corners $N\pi(\pm1 \pm i)$ we have $|\cos z| \ge 1$.
+++ Ours
Divide by $z^{2m+1}$. At $\frac\pi2 + j\pi$ with $j \ge 0$ the derivative of $\cos z$ is $-\sin z = -(-1)^j$. So the residue is $-(-1)^j\left(\frac2{(2j+1)\pi}\right)^{n}$ with $n = 2m + 1$. At the opposite pole it is the same number. As the large squares pay nothing in the limit,
$$E_m = 2\,(2m)!\left(\frac2\pi\right)^n\left(1 - \frac1{3^n} + \frac1{5^n} - \dots\right) .$$
For $m = 2$ the factor in front is $5.019\dots$, and the truth is $5$.

For $m = 1$ there is only the row $1\,2$, so $E_1 = 1$. This gives $1 - \frac1{27} + \frac1{125} - \dots = \frac12\cdot\frac12\cdot\frac{\pi^3}8 = \frac{\pi^3}{32}$.
:::

:::try noswing
How fast may the hand at the shower be, so that there are courses $e^{zt}$ with a *real* $z$, without any swing? And which is the largest such $k$?
+++ Ours
We need a real $u$ with $u = -ke^{-u}$, so $k = -ue^u$. With $s = -u$ this is $k = se^{-s}$. For $s > 0$ this is largest at $s = 1$, where it is $\frac1e$. So for $0 < k \le \frac1e = 0.367\dots$ there is such a $u$, and for larger $k$ there is none.

At $k = \frac1e$ the course $e^{-t}$ is a solution: you turn the tap so that the fault becomes smaller by the factor $e$ in each time that the water needs to come through. That is a good rule for strange houses.
:::

:::try triangle
Show that there is no triangle with three equal sides whose corners are dots of our paper.
+++ A hint
Calculate its area in two ways.
+++ Ours
Let the side have the length $s$. Then $s^2$ is a whole number, by Pythagoras, and it is not $0$. The area is $\frac{\sqrt3}4s^2$, and this is not a fraction, because $\sqrt3$ is not. But by Pick's formula the area is half a whole number.
:::

## Still open

**Strings.** For a picture that falls if any *one* of $n$ nails is pulled out, Paul Gartside and Sina Greenwood showed in 2007 that the number of turns must grow about like $n^2$. But let it fall only when any *two* are gone. For three nails we have six turns. For four nails a computer went through all strings in 2026 and found that [sixteen turns are needed and enough](https://arxiv.org/abs/2605.27617). Strings are known for every $n$, but nobody seems to know how short they can be.

**Dots in a circle.** For polygons the dots know the area exactly. For a disc with the radius $r$ round a dot they know it only roughly. Carl Friedrich Gauss saw that the number of dots differs from $\pi r^2$ by at most a multiple of $r$. Since 1915 one knows that the error is not always smaller than a multiple of $\sqrt r$. Many believe that it is hardly larger than that: at most a multiple of $r^t$, for each $t > \frac12$. In October 2026 [a paper](https://arxiv.org/abs/2610.21730) appeared with a proof for each $t > \frac{209}{335} = 0.623\dots$ The gap down to $\frac12$ is open.

:::answer 3
Your answer. **What does an integral round a loop pick up?**
:::

:::ours
It picks up what sits in the holes, each multiplied by how often the loop runs round it, and nothing else. Of all powers only $\frac1{z - a}$ charges for a round trip, because it measures the angle, and a closed curve turns round a point a whole number of times. So each pole has one number, its residue. Everything else about the function and the curve drops out. That is why one can push the loop about: outwards, where nothing is left and all residues must cancel, or over the next pole, which then pays for a coefficient. So loops count, and they count things that do not look like loops at all: results of a race, growing swings in a pipe, dots on paper. But a loop integral adds, and a sum forgets the order. A string round two nails can hold a picture though it runs round neither of them, if one counts. To see that, one needs a function that remembers where it has been.
:::

:::found
- Round a hole only $\frac1z$ charges. A loop pays $2\pi i$ times winding number times residue, added over the poles.
- If a function with finitely many poles dies away fast enough, all its residues cancel. So the ways sideways at the roots of a polynomial of degree at least $2$ add up to $0$.
- The results of a race with ties are nearly $\frac{n!}{2(\ln 2)^{n+1}}$, because $\ln 2$ is the pole nearest to $0$.
- A hand that corrects with a delay stays calm as long as its speed times the delay is less than $\frac\pi2$.
- The area of a polygon with its corners at dots is the sum of the slices of all dots.
- Winding numbers forget the order. A picture can hang on two nails with both winding numbers $0$.
- With two letters that do not change places one sees each string that holds.
:::
