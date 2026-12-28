---
title: The primes
question: From how far must one look to see a law?
subject: Numbers
treatise: primes
needs: >-
  You need logarithms, [infinite sums](R:dev.ana.series.blocks.over-the-edge), [factoring into primes](R:dev.nt.division.exponents.one-factorisation), and complex numbers. From the third section on, some of the way is only told.
---

Each step is a prime. Down here nothing says when the next one comes. Go on down the page, and you go up.

Why does the staircase never end? Euclid's reason takes one line: the number $p_1p_2\cdots p_k+1$ leaves $1$ on division by each of the $p_i$, so it has a prime factor that is not among them. Euler's reason says more. Every number is [a product of primes in one way only](R:dev.nt.division.exponents.one-factorisation), so

$$\begin{aligned}\prod_{p\le x}\frac1{1-\frac1p}&=\prod_{p\le x}\Bigl(1+\frac1p+\frac1{p^2}+\cdots\Bigr)\\&\ge\ \sum_{n\le x}\frac1n\ >\ \log x .\end{aligned}$$

The first equality adds up a geometric series for each prime. Multiplied out, the product gives $\frac1n$ for every number $n$ made of primes up to $x$, and among these are all numbers up to $x$. Take logarithms. The logarithm of $\frac1{1-1/p}$ exceeds $\frac1p$ by less than $\frac1{p(p-1)}$, and these together are less than $1$. So for every $x>1$ the sum $\sum_{p\le x}\frac1p$ exceeds $\log\log x-1$. {reciprocals} So this sum has no bound, while that of $\frac1{n^2}$ has one. **There are more primes than squares,** in this sense, and they were counted without finding one.

## From a thousand
@ How are the primes spread among the numbers?

Near a thousand the steps are about $7$ apart, near ten million about $16$. That is the natural logarithm of the place where one stands. The steps were counted with a machine. Where does a logarithm come from, among whole numbers?

From one number that knows many primes. The middle number of a row in Pascal's triangle,

$$\binom{2n}{n}=\frac{(n+1)(n+2)\cdots 2n}{1\cdot2\cdots n},$$

is less than $4^n$, the sum of its row. Each prime between $n$ and $2n$ divides the top and not the bottom, so the product of these primes is less than $4^n$. For $n=15$ the middle number is $155{,}117{,}520=2^4\cdot3^2\cdot5\cdot17\cdot19\cdot23\cdot29$, and there they are, all four primes between $15$ and $30$. Each is larger than $n$. If there are $k$ of them, $n^k<4^n$, so for $n\ge2$

$$k<\log 4\cdot\frac{n}{\log n} .$$ {upper}

The other way round, the middle number is the largest in its row, so it is at least $\frac{4^n}{2n+1}$. And if a power of a prime divides it, that power is at most $2n$. For among the numbers up to $2n$ there are at most one more multiples of $p^j$ than twice those up to $n$, and none if $p^j>2n$. So $p$ is left over at most once for each $j$ with $p^j\le2n$. So it is at most $(2n)^{\pi(2n)}$, where $\pi(x)$ is the number of primes up to $x$, and there must be *enough* primes:

$$\pi(2n)\ \ge\ \frac{n\log4-\log(2n+1)}{\log 2n} .$$ {lower}

Take the first bound for all powers of two $n$ from $\sqrt x$ to $x$, and add. Each $\log n$ is at least half of $\log x$, the $n$ add up to at most $2x$, and below the first of them there are at most $2\sqrt x$ primes, which is little against $\frac x{\log x}$. So the bound holds, with a larger constant, for all primes up to $x$. For the other side take for $n$ the whole part of $\frac x2$. If $x$ is large, this gives a multiple of $\frac x{\log x}$, and for the small $x$ from $2$ on one makes the constant smaller. So $\pi(x)$ stays between two multiples of $\frac x{\log x}$. {chebyshev} This was Chebyshev's discovery, about 1850. The gold curve is drawn by the finer rule that near $t$ one number in $\log t$ is prime, $\displaystyle\mathrm{li}(x)=\int_0^x\frac{dt}{\log t}$, where the infinite parts on both sides of $t=1$ cancel.

## From ten million
@ Why is the prime number theorem true?

The steps have melted into a line, and the line lies on the curve. The rule promises $664{,}918$ primes, and there are $664{,}579$. {count} That $\frac{\pi(x)\log x}{x}$ tends to $1$ is the **prime number theorem**. {pnt} Gauss guessed it as a boy, from tables. Hadamard and de la Vallée Poussin proved it in 1896, a hundred years later.

The proof is long, and here is only its heart. Two steps are left out: that [$\zeta$ can be continued to the line](/atom/nt.explicit.continuation), and that [the absence of zeros on it is enough](/atom/nt.analytic.prime-number-theorem). {left} It goes through Euler's product, with $n^{s}$ in place of $n$ and a complex number $s$:

$$\zeta(s)=\sum_{n}\frac1{n^s}=\prod_p\frac1{1-p^{-s}} .$$

This holds where the real part of $s$ is larger than $1$, and from there $\zeta$ is continued to the line where it is $1$. At $s=1$ it is infinite, and that infinity alone would give the main term. What could spoil it is a zero of $\zeta$ on the line above and below, at $s=1+it$ with $t\ne0$. Roughly, a zero there would mean that the primes prefer places where $\cos(t\log p)$ is near $-1$, and the staircase would sway for ever.

*There is none.* The whole argument rests on one inequality,

$$3+4\cos\theta+\cos2\theta=2(1+\cos\theta)^2\ge0 .$$ {line}

Let $\sigma>1$. The logarithm of the product says that $\log|\zeta(\sigma+it)|$ is the sum of $\frac{\cos(kt\log p)}{k\,p^{k\sigma}}$ over all primes $p$ and all $k\ge1$. Take $\theta=kt\log p$ in the inequality, and add all of them up:

$$\zeta(\sigma)^3\;|\zeta(\sigma+it)|^4\;|\zeta(\sigma+2it)|\ \ge\ 1 .$$

Now let $\sigma$ fall to $1$. The first factor grows like $\frac1{(\sigma-1)^3}$. If $1+it$ were a zero, the second would shrink at least like $(\sigma-1)^4$. And the third stays bounded, since $\zeta$ is infinite only at $1$. So the product would tend to $0$, and it cannot.

## Down again, onto the curve
Now take the law away. The picture shows $\pi(x)-\mathrm{li}(x)$, enlarged. The disorder is back.

It is not mere noise. {T:This section and the next tell what Riemann saw. The proofs need complex analysis, which goes beyond what is assumed here.} Riemann found in 1859 that this line is a steady drift downwards, about $\frac{\sqrt x}{\log x}$, and on top of it a sum of waves, one for each pair of zeros $\beta\pm i\gamma$ of $\zeta$ in the strip between $0$ and $1$. The proof was completed in 1895. The wave is, up to a shift and a factor that changes slowly, $x^\beta\cos(\gamma\log x)$. The height $\gamma$ is a frequency, and $\beta$ says how fast the wave grows. High waves are quieter, about in proportion to $\frac1\gamma$. The first has $\gamma=14.13\ldots$

The zeros lie in pairs with $\beta$ and $1-\beta$ at the same height, and all these waves share a factor $\frac1{\log x}$. Leave it aside. Then a wave that grows more slowly than $\sqrt x$ has a partner that grows faster. **The Riemann hypothesis says that all $\beta$ are $\tfrac12$:** all waves grow at the same rate, and the primes are as orderly as they can be. From $x=2$ on, the error would then be at most a multiple of $\sqrt x\log x$, and the converse is true as well. {riemann} In November and December 2026 [two](https://arxiv.org/abs/2612.09198) [proofs](https://github.com/openai/math/blob/main/lean/docs/384.md) of the hypothesis were announced, both found with the help of computer systems. Computers have checked them step by step, and mathematicians are now working to understand them.

From $2$ up to ten million the white line stays below the gold one. This was found by counting, with a machine. Jan Büthe reported in 2018, from [a long calculation with zeros of $\zeta$](https://arxiv.org/abs/1511.02032), that it does so up to $10^{19}$. The drift is why. Yet it crosses infinitely often. {T:Proved by Littlewood in 1914.} No table would have told him.

## Riemann's waves
@ What does the zeta function know?

Count the primes in another way, and the waves can be seen one by one. At every power of a prime $p$ let the staircase rise by $\log p$: at $2$ by $\log2$, at $3$ by $\log 3$, at $4$ again by $\log2$, at $6$ not at all. Call its height $\psi(x)$. This staircase has the plainest law of all. The prime number theorem says no more and no less than that $\frac{\psi(x)}x$ tends to $1$. {psi} For each prime up to $x$ adds at most $\log x$ in all. And however small $\varepsilon>0$ is, at most $x^{1-\varepsilon}$ of them add less than $(1-\varepsilon)\log x$. By Chebyshev's bound that is a vanishing share.

And there is a formula for it, *with nothing left over*. For every $x>1$ that is not a power of a prime,

$$\psi(x)=x-\sum_{\rho}\frac{x^{\rho}}{\rho}-\log2\pi-\tfrac12\log\Bigl(1-\frac1{x^2}\Bigr),$$

where $\rho$ runs over the zeros of $\zeta$ in the strip, from the lowest upwards, each together with its mirror image below. A zero of higher order would count as often as its order says. None has been found. [Hans von Mangoldt proved it](/atom/nt.explicit.formula) in 1895, after Riemann. {mangoldt}

[[#zeros]]Go on slowly. Without zeros there is a smooth line, which knows nothing of any prime. Each pair of zeros adds one wave, and as they come in, the line begins to bend, then to climb, and then it stands still and jumps, at $2$, $3$, $4$, $5$, $7$, $8$, $9$, $11$. *Nobody told it where the primes are.* The zeros know.

[[zeros|Hear the first zeros]]

A wave $x^{i\gamma}$ swings evenly if $x$ grows by equal factors in equal times. So one can listen to it, and each zero is a pure tone. The primes are what all of them play together.

## Four roads
@ How are the primes shared among the classes?

Apart from $2$ and $5$ every prime ends in $1$, $3$, $7$ or $9$. Can one of the four roads come to an end?

The last digits $1,3,7,9$ form a group under multiplication, so they have waves of their own. Apart from $0$ there are four functions $\chi$ on them with $\chi(mn)=\chi(m)\chi(n)$. The powers of $3$ end in $3,9,7,1$, so $\chi(3)$ decides everything, and its fourth power is $1$. One is constant. Another is $+1$ on $1$ and $9$, and $-1$ on $3$ and $7$. Every road is a combination of the four, and each $\chi$ has its own product,

$$L(\chi)=\sum_n\frac{\chi(n)}{n}=\prod_p\frac1{1-\frac{\chi(p)}{p}} ,$$

where numbers with other last digits count as $0$, and the primes are taken in their order. For the three that are not constant, the sum and the product converge in this order, though not in every order, and they are equal. {product} For the constant $\chi$ it is infinite, and this feeds all four roads alike. A road could only run dry if some other $L(\chi)$ were $0$. For take logarithms, as at the beginning. If $\chi$ is not constant and $L(\chi)$ is not $0$, the products up to $x$ tend to a number that is not $0$. So from some $x$ on one can choose their logarithms near one of the logarithms of $L(\chi)$. Each new prime changes them by $-\log\bigl(1-\frac{\chi(p)}p\bigr)$, and that differs from $\frac{\chi(p)}p$ by at most $\frac1{p^2}$. So the sum of $\frac{\chi(p)}p$ stays bounded.

Now let $a$ be one of $1,3,7,9$. Add up $\overline{\chi(a)}\,\chi(n)$ over the four $\chi$. This gives $4$ if $n$ ends in $a$. If $n$ ends in another of the four digits, it gives $0$, for it is the sum of all fourth roots of $1$, or of $1$ and $-1$ twice. And for all other $n$ each term is $0$. So on the road $a$ the sum of $\frac1p$ is a quarter of four sums. The one for the constant $\chi$ has no bound, and the other three are bounded. So no road runs dry, if the three $L(\chi)$ are not $0$. For the one above,

$$\begin{aligned}L(\chi)=&\ \Bigl(1-\tfrac13-\tfrac17+\tfrac19\Bigr)\\&+\Bigl(\tfrac1{11}-\tfrac1{13}-\tfrac1{17}+\tfrac1{19}\Bigr)+\cdots ,\end{aligned}$$

and every bracket is positive, because $\frac1x$ falls more and more slowly. The other two take the values $i$ and $-i$ on $3$ and $7$, and the real part of each of the two series, $1-\frac19+\frac1{11}-\frac1{19}+\cdots$, is positive as well. **So all four roads go on for ever.** {roads} This is the way of Dirichlet's proof of 1837. For ten the last step is easy, and in general it is the hard one. That they share the primes equally in the long run needs the same for all $1+it$. It is true, and the four roads share equally in the long run. {equal} This is the prime number theorem for progressions.

## The law was in the distance
From near, the primes show no pattern. From far they have one, and it is smooth. Enlarge the difference, and there are waves. At every height the same trick was at work. Do not look at single primes. Look at one number, or one function, in which all of them take part: the middle number of Pascal's triangle, $\zeta$, $\psi$. And look from both sides, for the zeros say where the primes are, and the primes say where the zeros are.

## Where it goes
::inquiries
