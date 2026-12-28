---
title: Analysis
question: What is there at the end of something that has no end?
subject: Mathematics
tree: analysis
needs: >-
  You need no analysis. A *curve* stands here over the numbers from $0$ to $1$ and has one height $f(x)$ over each of them. It is *continuous* if the heights over $x$ and $y$ differ by as little as one likes, as soon as $x$ and $y$ are close enough. A sum without end *has the value* $a$ if its first $n$ terms together come as close to $a$ as one likes, and stay as close, when $n$ grows.
---

A straight line, one unit long. Put a roof on it, with its top at the height $1$ over the middle. Now there are two straight pieces. Raise the middle of each by a quarter. Then there are four. Raise the middle of each by a quarter of that quarter, and so on.

[[more|Once more]] [[bare|From the beginning]]

There is no last step. And still one believes that one sees what comes of it.

*Below the picture you can set the number $r$, from $0$ to $1$: how high the new roofs are, compared with those of the step before.* The first step raises the middle by $1$, the second raises two middles by $r$, the third raises four by $r^2$. Over each $x$ the heights are to be added up:
$$f(x)=s(x)+r\,s(2x)+r^2s(4x)+r^3s(8x)+\dots$$
The sum goes on without end. It *has the value* $a$ if its first $n$ terms together come as close to $a$ as one likes, and stay as close, when $n$ grows. Whether it has a value, and so whether there is a curve at all, will depend on $r$. Here $s(x)$ is twice the distance from $x$ to the nearest whole number. Between $0$ and $1$ that is the first roof, and $s(2x)$ is two roofs side by side.

[[quarter|A quarter]] [[half|A half]] [[root|0.707]] [[one|One]]

These four numbers have a history of more than two thousand years. Each of them stood for another question.

## About 250 BC: a quarter
@ Can one measure what one never finishes?

Archimedes wants to know the area between a parabola and a line across it. He puts a triangle into it, then two into the gaps that remain, then four. With $r=\tfrac14$ we do the same.

[[#arch]]*For the corners of our roofs all lie on the parabola $4x(1-x)$.* {parabola} Take its points over $a$ and over $a+h$. Over the middle between $a$ and $a+h$ it is higher by exactly $h^2$ than the chord. The pieces have the widths $1,\tfrac12,\tfrac14,\dots$, and the middles are raised by $1,\tfrac14,\tfrac1{16},\dots$. Between the corners the parabola is nowhere more than $h^2$ above the chord, so what is missing after a few steps is thin.

How large is the area? At each step there are twice as many triangles, half as wide and a quarter as high. So together they have a quarter of the area that was added before. If the first triangle has the area $A$, the sum is $A\left(1+\tfrac14+\tfrac1{16}+\dots\right)$.

[[#third]]But Archimedes never adds without end. He stops somewhere and says exactly [what is missing](https://archive.org/details/worksofarchimede00arch): *a third of the last term.*
$$1+\frac14+\dots+\frac1{4^n}+\frac13\cdot\frac1{4^n}=\frac43 .$$ {third}
For a quarter and a third of a quarter make a third. So the last term, together with its third, is a third of the term before it, and in this way one goes back to the beginning.

Now suppose that the area were larger than $\tfrac43A$. The gap becomes as small as one likes, so at some step the triangles together would have more than $\tfrac43A$. They never do. And suppose that it were smaller. Then at some step the triangles would have more area than the parabola in which they lie. **So it is neither larger nor smaller. It is four thirds of the triangle.** {area}

There is no last triangle in this proof, and it needs none.

## 1684: the slopes
@ What does a curve do at one point?

[[#slopes]]Under the roofs the picture shows how steep each piece is. The first roof goes up with the slope $2$ and down with $-2$. A new roof adds something to the slope of the left half of a piece and takes the same away from the slope of the right half. This amount is $2\cdot2r$ in the second step, $2\,(2r)^2$ in the third, and so on: the heights are multiplied by $r$, but the widths are halved.

With $r=\tfrac14$ the steps of this staircase become smaller and smaller, and it comes close to a straight line, $4-8x$. {slopes} This is the slope of the parabola.

[[#back]]And one can go back. *Pull the point.* The area under the staircase from the left end to $x$, counted as negative where the stairs are below zero, is the height of the roofs over $x$. {back} For over each piece it is width times slope, and that is how far the piece rises. So what the one operation does the other takes back, and in the limit [this remains true](R:dev.ana.integral.fundamental-one.broken-milometer).

Isaac Newton had calculated with slopes since the 1660s, and in 1684 Gottfried Wilhelm Leibniz was the first to publish the rules. But what is the slope *at a point*? To have a slope one needs two points. George Berkeley asked in 1734 what these vanishing increments are, "neither finite Quantities, nor Quantities infinitely small, nor yet nothing. [May we not call them the Ghosts of departed Quantities?](https://archive.org/details/theanalystoradis00berkuoft)"

The staircase shows what he means. Each step gives the slope of a chord, and so it speaks of two points. Now and then a chord may already have the slope $4-8x$. But over a piece of the width $h$ the two numbers differ by at most $4h$ in any case. So the steps over $x$ come close to one number, and it can be named: it is $4-8x$. The slope of a curve at $x$ is the number to which the slopes of the chords tend, over all intervals that contain $x$ and shrink to it. Nothing has to vanish for that.

What can be known from looking [nearer and nearer](/treatise/lens) is a treatise of its own.

## 1822: waves
@ Can the same curve be made of something else?

[[#sines]]Joseph Fourier writes a book about heat, and in it he claims that every function can be made of waves, even if it belongs to ["curves traced arbitrarily"](https://archive.org/details/bnf-bpt6k1045508v). That was too much, as one found out later. But for our curve with $r=\tfrac14$ it is true:
$$\begin{aligned}4x(1-x)&=\frac{32}{\pi^3}\,\Big(\sin\pi x\\&\quad+\frac{\sin3\pi x}{3^3}+\frac{\sin5\pi x}{5^3}+\dots\Big).\end{aligned}$$ {sines}

[[sine|One wave more]] [[calm|From the beginning]]

The first wave alone is almost the parabola. In the middle it is too high, by about three hundredths. The second takes a little too much away, and so on in turn. The roofs came from below.

Each roof stands at one place and leaves the rest alone. Each wave goes through the whole length. How one finds the share of each wave, and why together they give the curve back, is the subject of [another treatise](/treatise/waves).

Many functions of which nobody had a formula could now be written down, as sums without end. How far can one trust such a sum?

## 1826: an exception
@ Does the end have what all the steps have?

A curve is *continuous* if its heights over $x$ and $y$ differ by as little as one likes, as soon as $x$ and $y$ are close enough. In 1821 Augustin-Louis Cauchy had stated as a theorem: if continuous functions are added up, and the sum has a value everywhere, it is continuous. [[#abel]]Five years later Niels Henrik Abel writes in a footnote that this theorem, as it seems to him, ["admits exceptions"](https://archive.org/details/oeuvrescomplete01abelgoog), and he names one:
$$\sin x-\tfrac12\sin2x+\tfrac13\sin3x-\dots$$
Every term is a smooth wave. [The sum is a straight line](/atom/ana.fourier-pointwise.gibbs), $\frac x2$ from $-\pi$ to $\pi$, without the ends, and there it is $0$. Then it begins again. At $\pi$ it jumps.

Look at what happens near the jump. At each single place the sums come close to the end, but the nearer the place is to $\pi$, the longer it takes. For no number of terms are they close everywhere at once.

[[#strip]]Our roofs do better. Let $r$ be less than $1$. No term is negative, and the terms after the first $n$, however many of them one takes, add up to at most
$$r^n+r^{n+1}+r^{n+2}+\dots=\frac{r^n}{1-r},$$
*over every $x$ at once*. {strip} So the sum has a value over every $x$, and the whole curve lies in a strip of this height, which stands on the roofs of the first $n$ steps. The strip becomes as thin as one likes.

**So for each $r$ from $0$ on, below $1$, the curve at the end is continuous.** {continuous} For take two places $x$ and $y$. In both the curve is in the strip. So the two heights differ by at most the height of the strip, and by what the roofs themselves differ, and those are made of finitely many straight pieces. First choose the strip thin, and then $y$ close to $x$. George Stokes and Philipp Seidel came upon this condition in 1847, and Karl Weierstrass [taught it in Berlin](https://link.springer.com/article/10.1007/s00407-020-00266-9).

And at $r=1$? The numbers $\tfrac13,\tfrac23,\tfrac43,\dots$ are all a third away from a whole number. So over $x=\tfrac13$ each step adds $\tfrac23$, and there is no end. {one}

[[one|Set r = 1]] [[quarter|Back to a quarter]]

## 1872: a half
@ Does a curve without gaps have slopes?

It seems so. A drawn curve may have a few corners, and elsewhere it has a direction. In July 1872 Weierstrass presents to the Academy in Berlin a sum of waves that is continuous and has [a slope at no point](https://en.wikipedia.org/wiki/Weierstrass_function). In 1903 Teiji Takagi shows the same [with our roofs](https://arxiv.org/abs/1112.4205). One has only to choose $r=\tfrac12$.

[[half|A half]] [[near|Go nearer]] [[far|Back]]

[[#chain]]*Proof.* Choose a point $x$. After each step it lies in or at the end of a straight piece. Take this piece, and in the next step the half of it in which $x$ lies. Later roofs change nothing at the two ends of a piece. So the piece is a chord of the finished curve. If the curve had a slope at $x$, the slopes of these chords would tend to it. But from each to the next the slope changes by $2\,(2r)^n$, up or down, where $n=1,2,3,\dots$ With $r=\tfrac12$ this is $2$ every time. Numbers that change by $2$ at each step tend to nothing. $\square$

**So for every $r$ from $\tfrac12$ on, below $1$, the curve is continuous and has a slope nowhere.** {nowhere} For $2r$ is at least $1$, and the changes do not become small.

[[#corners]]And below a half? Then the slopes settle, and more than that: all that comes after $n$ steps can change the slope of a chord, wherever it lies, by at most
$$2\,(2r)^n+2\,(2r)^{n+1}+\dots=\frac{2\,(2r)^n}{1-2r}.$$
After $n$ steps the curve is straight near each point that is not a corner, and what is still to come has little to say. So at a point that never becomes a corner the finished curve has a slope, and at a corner it has one from the left and one from the right.

But look at the middle. There the first roof has its top, and its slope falls by $4$. All later roofs have a valley there, and their slopes rise, by $4\cdot2r$, by $4\,(2r)^2$, and so on. Together the slope changes at this corner by
$$-4+4\left(2r+(2r)^2+\dots\right)=-4+\frac{8r}{1-2r} .$$
That is $0$ only if $8r=4-8r$. *With a quarter the corners heal, and with no other number.* {heal} If $r$ is not $\tfrac14$, and lies between $0$ and $\tfrac12$, a corner stays at the top of every roof that was ever put up. For under the top of a roof of step $n$ the earlier roofs are straight and give both sides the same slope. The roof itself and the later ones do there what they do at the middle, only that their slopes are $(2r)^n$ times as large, where $n=0$ is the first step. So the slope changes by $(2r)^n$ times as much as at the middle. At all other points inside there is a slope. {corners}

[[quarter|A quarter]] [[third|A third]] [[tenth|A tenth]]

"I turn away with terror and horror from this lamentable plague of continuous functions that have no derivatives," [writes Charles Hermite](https://archive.org/details/correspondancedh02herm) to Thomas Stieltjes in 1893. The plague and the parabola of Archimedes are made in the same way, with a half in place of a quarter.

{T0: Above $\frac12$ the curve is more than a line, though its area is still $0$. Cover it with squares of the side $\varepsilon$. For small $\varepsilon$ and $\frac12<r<1$ one needs about $\varepsilon^{-D}$ of them, in the sense that the exponent tends to $D=2+\log_2r$. This is [more than one and less than two](https://arxiv.org/abs/2502.01140).}

## 1922: one point
@ What if a whole curve is a single point?

*Draw a curve into the picture, from the left end to the right.*

[[step|Do the step]] [[hill|A curve for me]]

[[#step]]Stefan Banach looks at the step and not at the curve. Take any continuous curve $h$ that has the height $0$ at both ends. Make two copies of it, half as wide and $r$ times as high, and set them side by side on the first roof. This gives a new curve,
$$s(x)+r\,h(2x),$$
with $h$ repeated over the second unit. For $r<1$ our $f$ is a curve that the step leaves as it is: $f(x)=s(x)+r\,f(2x)$. {equation}

Let the distance of two curves be the greatest difference of their heights. Then the step brings any two curves nearer, by the factor $r$ exactly. {step} After $n$ steps they are $r^n$ times as far apart as they were. So for $r<1$ there is no other curve that stays, and it does not matter with what one begins. You can begin with a line, or with your own handwriting. (The picture compares the two curves at $1025$ places only. There nothing is left after ten steps, while between them a gap can remain, for a large $r$ a wide one.)

Nothing in this speaks of curves. [Banach proves it](https://eudml.org/doc/213289) in 1922 for spaces whose points can be added and stretched like vectors and have lengths, and in which there are no gaps. But the proof adds nothing and stretches nothing. It holds wherever one can say how far two points are apart and there are no gaps. If the space has a point at all, and a step shortens all distances by a fixed factor below $1$, there is exactly one point that stays, and [wherever one begins, repeating the step leads to it](R:dev.ana.contract.banach.repeating-a-step). An equation for an unknown curve is then a question about one point.

[[#hats]]A point should have coordinates. Georg Faber found them [in 1910](https://arxiv.org/abs/1112.4205). *Draw another curve.* Compare its height over the middle with the mean of the heights at the two ends. That says how high the first roof has to be, upwards or downwards. Do the same with each half, and go on.

[[hill|A curve for me]] [[flat|Wipe it out]]

**Every continuous curve that is $0$ at both ends is a sum of such roofs, step after step, and in only one way.** {faber} After $n$ steps the roofs pass through $2^n+1$ points of the curve, and the places below them are equally spaced. Over a closed interval a continuous curve changes by as little as one likes [between points that are near enough, everywhere at once](R:dev.top.filters.extend.settling-down). So the roofs come close to it. And there is only one way, for at the middle of a piece no later roof changes anything.

## 1948: chance
@ What if nobody decides how high the roofs are?

[[#dice]]Now let chance choose the height of each roof, upwards or downwards.

[[throw|Throw]] [[many|Many at once]]

A speck of dust in water is pushed from all sides. Suppose that how far it moves to the right in a time $h$ is a random number, normally distributed, with the mean $0$ and the variance $h$, and that what it does later does not depend on what it did before. Suppose that we know where it is at the beginning and at the end of such a time. Where is it in the middle? On average halfway, and the variance of the difference is $\tfrac h4$. {middle} For the difference is half of what the first half of the way has more than the second, and this has the variance $\tfrac14\left(\tfrac h2+\tfrac h2\right)$. It stays so when the end is known. The way in the first half less the way in the second, and the whole way, have the covariance $\tfrac h2-\tfrac h2=0$, and for normally distributed numbers of this kind that means that [the one says nothing about the other](/atom/prob.brownian.gaussian).

So a roof over a piece of the length $h$ must have a height of the size $\tfrac12\sqrt h$. From step to step this is multiplied by $\sqrt{1/2}=0.707\dots$ Paul Lévy builds the path in this way, [middle after middle](https://arxiv.org/abs/1505.04525), in his book of 1948.

{T: Let the heights be independent and normally distributed, with the mean $0$ and the standard deviation $\frac12\cdot2^{-n/2}$ for the roofs of step $n=0,1,2,\dots$ With probability one the roofs then come close to a continuous curve, everywhere at once. It is the path of a Brownian motion that begins at $0$ and must be back at $0$ after the time $1$. And with probability one it has a slope nowhere.} The number $0.707$ lies above a half, as it did for the curves without slopes. That alone proves nothing here, for chance also makes low roofs, and the proof needs more. But it is so, and what Hermite turned away from is what a speck of dust does all the time, as far as this description of it holds.

## What comes back
@ What did the one number decide?

[[#gauges]]Here is the number alone. *Pull it slowly from $0$ to $1$, and watch the three marks.*

With each step the pieces become half as wide. The roofs of the next step are $r$ times as high. Slopes are heights divided by widths, so what the next step does to them is $2r$ times as much. Bends are slopes divided by widths, and there the factor is $4r$. Each time a factor is compared with $1$:

- *$r<1$.* Then there is a curve at the end. The area under it is $\dfrac1{2(1-r)}$, for the roofs of step $n$ have together the area $\tfrac12r^n$, where $n=0$ is the first step. {size} With a quarter this is $\tfrac23$, and that is four thirds of the first triangle.
- *$2r<1$.* Then the slopes settle.
- *$4r=1$.* Then every step bends the curve as much as the one before, and no corner remains.

Archimedes, Weierstrass and Banach each asked one of these things. The answers hang together because to go from heights to slopes costs a factor of $2$ at each step, whatever one builds.

And what is there at the end of something that has no end? *Not a last roof.* There is a number, a slope or a curve, and it is known by this: the steps come as close to it as anyone demands, and stay there. For our curve it can even be said in one line that comes to an end, $f(x)=s(x)+r\,f(2x)$.

## Around it
@ Where does the likeness stop?

Many subjects speak of coming near. With each neighbour there is a point where the likeness stops.

- **Topology.** It keeps what is continuous and forgets how steep it is. Move each point $(x,0)$ of the line to $(x,f(x))$. That is continuous, and so is the way back, for every $r<1$. {graph} So for topology the parabola and the curve without slopes are the same line.
- **Geometry.** A curve that has a slope everywhere, and one that changes continuously, has a length. For $r<\tfrac12$ our curve has one too, in spite of its corners. {length} From $\tfrac12$ on, below $1$, it has none. {T: Between any two of its points there are chains of chords as long as one likes. For by a theorem of Lebesgue a curve of finite length that has one height over each $x$ has a slope at almost every $x$.}
- **Linear algebra.** The roofs are [axes for curves](/subject/linear), and the heights are coordinates. But finite sums of roofs have only straight pieces, so the parabola is not among them. {finite} It needs a sum without end, and for that one must first say what is near. Linear algebra has no word for this.
- **Numbers.** What is near is a choice. Call a whole number small if it can be divided by $2$ many times. [In this sense](R:dev.nt.digits.expansion.digits-to-the-left) $1+2+4+8+\dots$ has the value $-1$, for the first $n$ terms make $2^n-1$. {two} But if one fills the gaps that this nearness leaves, the new numbers cannot be put in an order that is kept when one adds the same number on both sides, and in which the product of two positive numbers is positive. {order} For then no square would be negative, and among them [$-7$ is a square](/atom/nt.padic.squares). "Neither larger nor smaller" proves nothing there.
- **Computing.** One of the ways in which JPEG 2000 stores a picture without loss [begins with our roofs](https://arxiv.org/abs/1608.00613). It keeps every second number of a row, and of the others only the difference, with its sign, from the mean of their two neighbours, rounded down. Where the picture is smooth, these are small numbers. Then it corrects the numbers that it kept, and repeats all this with them. But a picture has finitely many points, and after a few steps this comes to an end.
- **Physics.** A stone that is thrown upwards has a height that is a parabola in time, if one leaves out the air and takes its weight to be the same at every height. The outline of a mountain looks more like our curve above a half. But a mountain has a smallest grain, and there the roofs stop. The curve goes on.

## The parts
@ Where does one go in?

Each part of the subject is an argument of its own. Two of them are written.

::treatises

So much came from a curve over a line. Functions of several variables, functions of a complex variable, and the equations that say how a thing changes from one moment to the next have histories of their own.
