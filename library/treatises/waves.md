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

The string obeys one law. Where it is curved, it is pushed back, the harder the more it is curved. A shape whose curvature is everywhere the same negative multiple of the shape itself keeps its form and swings up and down. Between two fixed ends these are the waves $\sin n\pi x$, with $n$ arches. {string} The law is linear, so a sum of such waves moves as each would move alone.

That much was clear by the middle of the eighteenth century. The hard question is whether *every* shape is such a sum. Merely to say what the question means took a good part of two hundred years.

## Weighing one wave
@ Of which pure waves is a function made?

Suppose that the shape $f$ is a sum of waves, $f(x)=\sum c_n\sin n\pi x$. How much of the fifth is in it? [[#weigh]]Multiply by $\sin 5\pi x$ and take the area. Two different waves, multiplied, have area $0$ from end to end, and a wave multiplied by itself has area $\tfrac12$. If the shares $|c_n|$ have a finite sum, one may add up the areas wave by wave, for then the sums come close [everywhere at once](R:dev.ana.exchange.limits.syrup-and-water). All the others vanish, and

$$c_n=2\int_0^1 f(x)\,\sin n\pi x\,dx .$$

Geometry knows this. Functions are vectors, the area under a product is the scalar product, the waves stand at right angles, and $c_n$ is the shadow of $f$ on one axis. Pythagoras then holds with infinitely many sides: $\sum c_n^2=2\int f^2$. {parseval} {T0:For a finite sum this is multiplying out. For infinitely many waves it is Parseval's theorem. We use it again for closed curves.}

For a string pulled to the height $h$ at the place $a$ the integral gives

$$c_n=\frac{2h}{\pi^2a(1-a)}\cdot\frac{\sin n\pi a}{n^2}.$$ {pluck}

Pull at a fifth of the length, and $c_5=0$. The fifth wave rests at that very point, and a pull there cannot wake it. **Press a wave in the picture to hear it alone.** Each is drawn as many times too large as its number says, or you would not see them.

[[mid|Pluck it in the middle]]

The $n^2$ below says something too. A corner makes the shares fall at least as fast as $1/n^2$, a jump at least as fast as $1/n$, and each derivative that a shape has beyond this gives one more power if the shape, its second derivative, its fourth and so on are $0$ at both ends. {quiet} The smoother the shape, the less there is of its high waves. One integration by parts for each derivative proves it.

## Putting it back
@ When does a Fourier series give the function back?

Now add the waves up again, one after another. If $f$ is continuous and the shares $|c_n|$ have a finite sum, as for the plucked string, the sums come close to $f$ everywhere at once. {uniform} For what is missing after $N$ waves is at most the rest of that finite sum. So they come close to some continuous shape, and it is $f$, because the averages below lead to $f$.

Where the shape jumps, they do not. Look at the lower line. Beside the jump the sum shoots over, and more waves do not cure it. Take the shape that is $1$ along the whole string. Continued to the left it jumps from $-1$ to $1$ at the end. Its shares are $\frac4{\pi n}$ for odd $n$, and $0$ for even $n$. Look at the sum of $N$ waves very near the end, at $x=\frac u{N\pi}$. It is a sum of strips of width $\frac{2u}N$ under the curve $\frac2\pi\cdot\frac{\sin t}t$, and so for large $N$ it comes close to the area

$$\frac2\pi\int_0^{u}\frac{\sin t}{t}\,dt ,$$

whose highest point is at $u=\pi$. Its value there is $1.179$, where it ought to be $1$. So the sum rises too high by about nine hundredths of the jump, for ever. {gibbs} {T0:The same happens at a jump inside, if the shape is smooth on both sides of it.} Only the place where it does so moves closer to the edge.

There is a cure. Do not take the last sum, but the average of the first $N$ sums, and count the empty sum, which is $0$, as the first. [[#cure]]This replaces each value of $f$ by an average of its neighbours, if $f$ is continued beyond the ends as an odd function. The neighbour at the distance $t$ has the weight

$$\frac1{2N}\Bigl(\frac{\sin(N\pi t/2)}{\sin(\pi t/2)}\Bigr)^2 .$$

It is a square, so it is *never negative*, and for large $N$ all the weight gathers at the point. {T0:That the waves add up to this formula is a calculation with sines.} Such an average cannot shoot over, and for every continuous $f$ that is $0$ at both ends it comes close to $f$ everywhere at once. {fejer} So every continuous shape with fixed ends is made of waves after all, if one adds them with patience. That is Fejér's theorem. He proved it in 1900, at the age of twenty.

## The roundest shape
@ What can a sum of waves know about a shape?

A closed cord lies on the floor. How must it lie to enclose the most? Everybody knows the answer. Few have seen a reason, and waves give one in five lines.

Let the cord be $2\pi$ long, and walk along it at speed $1$. After the time $t$ we stand at $z(t)$, a complex number, and after $2\pi$ we are back. So $z$ is a sum of waves that fit into $2\pi$. This is the theorem on the string once more, with cosines and sines together: {T0:For smooth closed curves it is proved in the same way.}

$$z(t)=\sum_{n}c_n\,e^{int},$$

now with $n$ running over all whole numbers, negative ones too. Each summand is a point that runs round a circle $|n|$ times, to the left or to the right, or rests if $n=0$. *Every closed curve is drawn by circles carried on circles.* Draw one in the picture, and see.

[[again|Another curve]]

*Proof.* The speed is $1$. To differentiate is to multiply by $in$, so Pythagoras says

$$\sum n^2|c_n|^2=\frac1{2\pi}\int_0^{2\pi}|z'|^2dt=1 .$$

In a short time $dt$ the line from $0$ to $z$ sweeps over a thin triangle with the sides $z$ and $z'dt$. Its area is half of the determinant of the two, and that is $\frac12\,\mathrm{Im}(\bar z z')\,dt$. Added up along the way, and with Pythagoras for two curves in place of one,

$$A=\frac12\int_0^{2\pi}\mathrm{Im}(\bar z z')\,dt=\pi\sum n\,|c_n|^2 .$$

Therefore

$$\pi-A=\pi\sum(n^2-n)\,|c_n|^2\ \ge\ 0,$$

because $n^2\ge n$ for every whole number. $\square$ {isoperimetric}

So a cord of length $\ell$ encloses at most $\frac{\ell^2}{4\pi}$. And $n^2=n$ only for $0$ and $1$. If nothing is lost, only $c_0$ and $c_1$ are left: one point, and one circle about it. **The circle encloses most, and nothing else does.** The whole reason is that no whole number lies between $0$ and $1$. Hurwitz found this proof in 1901.

We have asked that the curve be smooth and be walked round to the left. {T:That the integral of $z$ against $z'$ is the area inside a curve without crossings is Green's theorem.}

## Short, or pure
@ Why can a function and its frequencies not both be concentrated?

Take away the ends of the string. On the whole line every frequency $\xi$ is allowed, sums become integrals, and

$$\hat f(\xi)=\int f(x)\,e^{-2\pi i x\xi}\,dx$$

says how much of the frequency $\xi$ there is in $f$.

A short sound needs many frequencies. A sound of nearly one frequency has to last. Is there a way round this? Let $f$ be smooth and fall off fast, let $\int|f|^2=1$, and let both $f$ and $\hat f$ be centred at $0$. Measure the two widths by

$$\begin{aligned}V&=\int x^2|f(x)|^2dx,\\W&=\int \xi^2|\hat f(\xi)|^2d\xi .\end{aligned}$$

*Proof that there is none.* Integrate by parts, and then use that a scalar product is at most the product of the lengths:

$$\begin{aligned}1=\int |f|^2&=-\int x\,\bigl(|f|^2\bigr)'dx\\&\le\ 2\int |x f|\,|f'|\\&\le\ 2\,\sqrt V\,\sqrt{\textstyle\int|f'|^2} .\end{aligned}$$

To differentiate is to multiply the share of $\xi$ by $2\pi i\xi$, so the last integral is $4\pi^2W$, by Pythagoras. {T:That Pythagoras holds on the whole line too is Plancherel's theorem.} Therefore

$$\sqrt V\,\sqrt W\ \ge\ \frac1{4\pi}. \qquad\square$$ {uncertainty}

Equality needs $f'$ proportional to $xf$, and this gives the multiples of a bell $e^{-cx^2}$ and nothing else. The sounds drawn here come from bells multiplied by a wave $e^{2\pi ibx}$. If the width in frequency is measured about $b$, these reach the bound, and nothing does better. What you hear is the real part, which also has a mirror image at $-b$.

[[short|A short knock]] [[long|A long tone]]

{T:Now a word of physics.} In quantum mechanics $f$ describes a particle, and $\hat f$ its momentum. The same three lines are then Heisenberg's principle. It is not about clumsy instruments. It is about waves.

## One tool, four times
The same thought carried each step. Multiply by a wave, integrate, and whatever does not swing in time with it cancels.

It is not tied to strings. It asks only for functions on something that can be shifted, and for waves, which a shift merely multiplies by a number, as it does the $e^{2\pi i x\xi}$. {shift} On the last digits $1,3,7,9$, which can be multiplied, such waves share out the primes. On a finite group that does not commute they become matrices, and their traces are its characters. {T0:This is told, not shown.} And on the string it all began with one question: how much of this wave is in it?

## Where it goes
::inquiries
