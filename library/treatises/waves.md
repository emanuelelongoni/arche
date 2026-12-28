---
title: Waves
question: Of which pure waves is a thing made?
subject: Analysis
treatise: frequency
needs: >-
  You need derivatives and [integrals](R:dev.ana.integral.fundamental-one.broken-milometer), [length and scalar product](R:dev.lin.nearest.length.at-most-three), complex numbers, and the difference between [close at each point and close everywhere at once](R:dev.ana.exchange.limits.syrup-and-water).
---

Take hold of the string, pull it out of line, and let go. You hear one sound.

[[pluck|Pluck it for me]]

As long as it is pulled out only a little, the string obeys one law. Where it is bent, it is pushed back, the harder the more it is bent: at each place it is accelerated sideways by a fixed multiple of the second derivative of its shape. If the second derivative is everywhere the same negative multiple of the shape itself, and the string is let go from rest, the shape keeps its form and swings up and down. Between two fixed ends these are the waves $\sin n\pi x$, with $n$ arches. {string} The law is linear, so a sum of such waves moves as each would move alone. (A plucked string has a corner, and there it has no second derivative. We take its motion to be the sum of infinitely many moving waves.)

That much was clear by the middle of the eighteenth century. The hard question is whether *every* shape is such a sum. Merely to say what the question means took a good part of two hundred years.

## Weighing one wave
@ Of which pure waves is a function made?

Suppose that the shape $f$ is a sum of waves, $f(x)=\sum c_n\sin n\pi x$. How much of the fifth is in it? [[#weigh]]Multiply by $\sin 5\pi x$ and take the area. Two different waves, multiplied, have area $0$ from end to end, and a wave multiplied by itself has area $\tfrac12$. If the shares $|c_n|$ have a finite sum, one may add up the areas wave by wave, for then the sums come close [everywhere at once](R:dev.ana.exchange.limits.syrup-and-water). All the others vanish, and

$$c_n=2\int_0^1 f(x)\,\sin n\pi x\,dx .$$

Geometry knows this. Functions are vectors, the area under a product is the scalar product, the waves stand at right angles, and $c_n$ is the shadow of $f$ on one axis. Pythagoras then holds with infinitely many sides: $\sum c_n^2=2\int f^2$. {parseval} For a finite sum this is multiplying out. For infinitely many waves it is [Parseval's theorem](/atom/ana.fourier.parseval). We use it again for closed curves.

For a string pulled to the height $h$ at the place $a$ the integral gives

$$c_n=\frac{2h}{\pi^2a(1-a)}\cdot\frac{\sin n\pi a}{n^2}.$$ {pluck}

Pull at a fifth of the length, and $c_5=0$. The fifth wave rests at that very point, and a pull there cannot wake it. **Press a wave in the picture to hear it alone.** The silent one says nothing. Compared with the first, each is drawn as many times too large as its number says, or you would not see them. (The sound of the whole string is only like a string: it has the first $26$ waves, each as loud as its number times its share, and the high ones die away sooner.)

[[mid|Pluck it in the middle]]

The $n^2$ below says something too. Let a shape have one break, and let it be smooth on each side, up to the break. If it jumps there, its shares fall at least as fast as $1/n$. If it is $0$ at both ends and has only a corner there, they fall at least as fast as $1/n^2$. In general count the shape itself as its derivative number $0$. Let the $k$th derivative be the first that jumps, let it have a continuous derivative on each side, up to the break, and let each derivative of even number below $k$ be $0$ at both ends (for $k=0$ this asks nothing). Then the shares fall at least as fast as $1/n^{k+1}$. {quiet} The smoother the shape, the less there is of its high waves. One integration by parts for each derivative proves it. (That the pieces on both sides are smooth is needed. A shape can be so rough elsewhere that its shares fall more slowly.)

## Putting it back
@ When does a Fourier series give the function back?

Now add the waves up again, one after another. If $f$ is continuous and the shares $|c_n|$ have a finite sum, as for the plucked string, the sums come close to $f$ everywhere at once. {uniform} For what is missing after $N$ waves is at most the rest of that finite sum. So they come close to some continuous shape $S$, everywhere at once. Then one may again add up the areas wave by wave, and so $S$ has the same shares as $f$. All shares of $f-S$ are $0$, and by Pythagoras $\int(f-S)^2=0$. Both are continuous, so $S=f$, at the ends too.

Where the shape jumps, they do not. Look at the lower line. It runs from $x=0$ to $x=2$, twice as far as the string, and shows at half its height a shape that is first $1$ and then $-1$. Beside the jump the sum shoots over, and more waves do not cure it. Take the shape that is $1$ along the whole string. Continued to the left it jumps from $-1$ to $1$ at the end. Its shares are $\frac4{\pi n}$ for odd $n$, and $0$ for even $n$. Look at the sum of $N$ waves very near the end, at $x=\frac u{N\pi}$. It is a sum of strips of width $\frac{2u}N$ under the curve $\frac2\pi\cdot\frac{\sin t}t$, from $0$ to $u$ or one half strip farther, and so for large $N$ it comes close to the area

$$\frac2\pi\int_0^{u}\frac{\sin t}{t}\,dt ,$$

which is largest at $u=\pi$. For beyond $\pi$ the arches of $\frac{\sin t}t$ lie in turn below and above zero, and each is smaller than the one before. The value there is about $1.179$, where it ought to be $1$. So for every large number of waves, however large, the sum rises too high somewhere near the end, by about nine hundredths of the jump. {gibbs} At a jump inside, if the shape is smooth on both sides of it, up to the jump, the sums go too far by the same share of the jump. {inside} Only the place where they do so moves closer to the edge.

There is a cure. Do not take the last sum, but the average of the first $N$ sums, and count the empty sum, which is $0$, as the first. [[#cure]]This replaces each value of $f$ by an average of its neighbours. For that let $f$ be continued beyond the ends: as an odd function that repeats itself after $2$, and with the value $0$ at all whole numbers. The neighbour at the distance $t$, with $t$ from $-1$ to $1$, has the weight

$$\frac1{2N}\Bigl(\frac{\sin(N\pi t/2)}{\sin(\pi t/2)}\Bigr)^2 .$$

(At $t=0$ this means $\frac N2$.) It is a square, so it is *never negative*, and for large $N$ almost all the weight gathers near the point. That the waves add up to this formula is [a calculation with sines](/atom/ana.fourier.fejer). Such an average cannot shoot over: if $f$ stays between $-C$ and $C$, so does the average. And for every continuous $f$ that is $0$ at both ends it comes close to $f$ everywhere at once. {fejer} So every continuous shape with fixed ends is made of waves after all, if one adds them with patience. That is Fejér's theorem. He proved it in 1900, at the age of twenty.

## The roundest shape
@ What can a sum of waves know about a shape?

A closed cord lies on the floor. How must it lie to enclose the most? Everybody knows the answer. Few have seen a reason, and waves give one in five lines.

Let the cord be $2\pi$ long, a smooth curve without crossings, and walk along it at speed $1$, with the inside on the left. After the time $t$ we stand at $z(t)$, a complex number, and after $2\pi$ we are back. So $z$ is a sum of waves that fit into $2\pi$. This is the theorem on the string once more, with cosines and sines together, and [smooth closed curves are such sums](/atom/ana.fourier.smooth):

$$z(t)=\sum_{n}c_n\,e^{int},$$

now with $n$ running over all whole numbers, negative ones too. Each summand is a point that runs round a circle $|n|$ times, to the left or to the right, or rests if $n=0$. *Every smooth closed curve is drawn by circles carried on circles.* Draw one in the picture, and see.

[[again|Another curve]]

*Proof.* To differentiate is to multiply the shares by $in$: one integration by parts shows that $z'$ has the shares $in\,c_n$, since $z$ is the same at the beginning and at the end. The speed is $1$, so Pythagoras for $z'$ says

$$\sum n^2|c_n|^2=\frac1{2\pi}\int_0^{2\pi}|z'|^2dt=1 .$$

In a short time $dt$ the line from $0$ to $z$ sweeps over a thin triangle with the sides $z$ and $z'dt$. Its area is half of the determinant of the two, and that is $\frac12\,\mathrm{Im}(\bar z z')\,dt$. It counts as negative if the line turns to the right. Added up along the way, and with Pythagoras for two curves in place of one,

$$A=\frac12\int_0^{2\pi}\mathrm{Im}(\bar z z')\,dt=\pi\sum n\,|c_n|^2 .$$

Therefore

$$\pi-A=\pi\sum(n^2-n)\,|c_n|^2\ \ge\ 0,$$

because $n^2\ge n$ for every whole number. $\square$ {isoperimetric}

So a cord of length $\ell$ encloses at most $\frac{\ell^2}{4\pi}$. And $n^2=n$ only for $0$ and $1$. If nothing is lost, only $c_0$ and $c_1$ are left: one point, and one circle about it. **The circle encloses most, and nothing else does.** The whole reason is that no whole number lies between $0$ and $1$. Hurwitz found this proof in 1901.

For a curve that crosses itself or goes round twice the inequality holds too, but then $A$ is a sum in which some parts count twice, or as negative. {T:For a curve without crossings that keeps its inside on the left, the integral $A$ above is the area inside. That is Green's theorem.}

## Short, or pure
@ Why can a function and its frequencies not both be concentrated?

Take away the ends of the string. On the whole line every frequency $\xi$ is allowed, sums become integrals, and

$$\hat f(\xi)=\int f(x)\,e^{-2\pi i x\xi}\,dx$$

says how much of the frequency $\xi$ there is in $f$.

A short sound needs many frequencies. A sound of nearly one frequency has to last. Is there a way round this? Let $f$ be smooth, let $f$ and all its derivatives fall off faster than any power of $\frac1{|x|}$, let $\int|f|^2=1$, and let both $f$ and $\hat f$ be centred at $0$. Measure the two widths by

$$\begin{aligned}V&=\int x^2|f(x)|^2dx,\\W&=\int \xi^2|\hat f(\xi)|^2d\xi .\end{aligned}$$

*Proof that there is none.* Integrate by parts, and then use that a scalar product is at most the product of the lengths:

$$\begin{aligned}1=\int |f|^2&=-\int x\,\bigl(|f|^2\bigr)'dx\\&\le\ 2\int |x f|\,|f'|\\&\le\ 2\,\sqrt V\,\sqrt{\textstyle\int|f'|^2} .\end{aligned}$$

To differentiate is to multiply the share of $\xi$ by $2\pi i\xi$, so the last integral is $4\pi^2W$, by Pythagoras. That Pythagoras holds on the whole line too is [Plancherel's theorem](/atom/ana.transform.plancherel). {plancherel} Therefore

$$\sqrt V\,\sqrt W\ \ge\ \frac1{4\pi}. \qquad\square$$ {uncertainty}

When are the two sides equal? In the second line nothing may cancel: where $f'$ and $xf$ are not $0$, one is a negative multiple of the other. In the third line their sizes must be in one fixed ratio. So $f'=-2c\,xf$ with one number $c>0$, and this gives the multiples of a bell $e^{-cx^2}$ and nothing else. The waves drawn here are bells multiplied by a wave $e^{2\pi ibx}$. Divide by this wave, and the frequency $\xi$ becomes $\xi-b$: what stood at $b$ now stands at $0$. So if the width in frequency is measured about $b$, these reach the bound too, and nothing does better. The picture shows the real part above, and below it the frequencies of the complex wave. (The real part has a mirror image at $-b$ as well.) The two sounds are of the same kind, but with more swings than the drawings, for otherwise one would hear no tone.

[[short|A short knock]] [[long|A long tone]]

Now a word of physics. In quantum mechanics $f$ describes a particle, and $\hat f$ its momentum, which is $\xi$ times Planck's constant. The same three lines are then Heisenberg's principle. It is not about clumsy instruments. It is about waves.

## One tool, four times
The same thought carried each step. Multiply by a wave, integrate, and whatever does not swing in time with it cancels.

It is not tied to strings. It asks only for functions on something that can be shifted, and for waves, which a shift merely multiplies by a number, as it does the $e^{2\pi i x\xi}$. {shift} On the last digits $1,3,7,9$, which can be multiplied, such waves share out the primes. On a finite group that does not commute they become matrices, and their traces are its characters. And on the string it all began with one question: how much of this wave is in it?

## Where it goes
::inquiries
