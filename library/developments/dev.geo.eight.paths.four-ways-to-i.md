---
id: dev.geo.eight.paths.four-ways-to-i
title: Where does one find a function that is its own transform?
status: draft
commission: the reading "where-does-it-come-from" of the inquiry "nothing-better" in docs/proposals/levels
mathematics: dev.geo.eight.paths.four-ways-to-i/mathematics.yaml
raised: 2026-12-27
mathematics-changed: yes
assumes: []
---

The function $e^{-\pi|x|^2}$ is its own Fourier transform. If one makes the bell narrower, its transform becomes wider: in eight dimensions the transform of $e^{-\pi t|x|^2}$ is $t^{-4}e^{-\pi|x|^2/t}$, for every $t > 0$. So [a narrow bell and its wide partner][^bells] together are their own transform again,

$$e^{-\pi t|x|^2} + t^{-4}e^{-\pi|x|^2/t} ,$$

for the transform only exchanges the two. One may add up as many such pairs as one likes. Functions that are their own transforms are not rare at all.

[^bells]: ![bells]

But we want more of them. We need a function $f_+$ on $\mathbb R^8$ with $\hat f_+ = f_+$, and another one $f_-$ with $\hat f_- = -f_-$, and both shall be $0$ wherever $|x|^2$ is $2, 4, 6, \dots$, [from $4$ on even with double zeros][^why]. A sum of bells is positive everywhere. How does one teach it to vanish at given places?

[^why]: With two such functions one can hope to [prove that no packing in eight dimensions is denser than $E_8$](/atom/geo.eight.theorem). These are the squares of the lengths of its vectors.

:::write guess line
Which factor would you put in front of a mixture of bells, to force double zeros where $|x|^2$ is an even number? Guess in one line.
:::

## The zeros by force

Write $s$ for $|x|^2$. The function $\sin^2\frac{\pi s}2$ has double zeros exactly where $s$ is an even number. So let us try

$$f(x) = 4\sin^2\left(\frac{\pi s}2\right) \int_0^\infty \Phi(it)\,e^{-\pi st}\,dt .$$

This is a mixture of bells with a square in front. The weight is called $\Phi(it)$, since we shall soon want it at other complex numbers too. Now the zeros are right, but what has become of the transform? The transform of a product is nothing simple.

Here it helps that the sine is made of exponential functions:

$$-4\sin^2\frac{\pi s}2 = e^{\pi is} - 2 + e^{-\pi is} .$$

And $e^{\pm\pi is}e^{-\pi st} = e^{\pi is(it \pm 1)}$. So the product is a sum of bells once more, only that their widths are now complex. For a number $z$ in the upper half-plane, where $\operatorname{Im}z > 0$, let

$$e_z(x) = e^{\pi i|x|^2z} .$$

For $z = it$ this is the old bell. The rule for the transform is the old one too,

$$\hat e_z = z^{-4}\,e_{-1/z} ,$$

because [both sides are holomorphic in $z$ and agree for $z = it$](/atom/ana.complex.identity).

:::note
*One map to watch.* On bells the transform is nothing but the map $z \mapsto -\frac1z$ of the upper half-plane, with a factor.
:::

So $f$ is an integral of bells $e_z$ over [three vertical rays][^three], which rise from $-1$, from $0$ and from $1$. In the middle stands $-2\Phi(z)$, and at the sides the same weight, shifted to where it is now, $\Phi(z + 1)$ and $\Phi(z - 1)$.

[^three]: Up to a factor $i$. With $z = it$ one has $dz = i\,dt$. If $J$ is the integral of $\Phi(z)e_z(x)\,dz$ over the ray from $0$, then $f(x) = -4i\sin^2\left(\frac{\pi s}2\right)J$.

::drills second

## Through one point

What does $z \mapsto -\frac1z$ do to the three rays? The one in the middle goes to itself, turned round. That is good. But the ray above $-1$ goes to a half circle from $1$ to $0$, and this is none of our paths.

It need not stay a ray, though. [A path of integration may be moved, as long as the function under the integral is holomorphic and nothing happens at the ends][^move]. And $z \mapsto -\frac1z$ has one point in the upper half-plane that it leaves alone, the number $i$. So let us lead all three paths through $i$. From there on they run together, and the three weights add up to $\Phi(z + 1) - 2\Phi(z) + \Phi(z - 1)$. We call this $2\varrho(z)$.

[^move]: This is [Cauchy’s theorem](/atom/ana.complex.goursat). At the real points $-1$, $0$ and $1$ the weight has to be small, and high up it has to be so for large $s$. We come back to this.

:::figure rays
On the left the three rays. On the right the same integral over four pieces, three from the real line to $i$ and one from $i$ upwards.
:::

Now follow the four pieces.

::live geo-eight/four-paths

The two pieces at the sides change places, and so do the lower and the upper half of the middle ray. This is the whole trick. If the weights go along with it, the transform only exchanges the pieces, and $\hat f = f$, or $\hat f = -f$ if every piece comes back with the other sign.

## What the weight must satisfy

Let $\varepsilon$ be $1$ or $-1$, the sign that we want. [Substitute $w = -\frac1z$ in the integral of the transform][^subst]. A piece with the weight $\Theta(z)$ becomes one with the weight $w^2\,\Theta\left(-\frac1w\right)$.

[^subst]: From $\hat e_z = z^{-4}e_{-1/z}$ comes the factor $z^{-4} = w^4$, and from $dz = w^{-2}\,dw$ the factor $w^{-2}$. Together they make $w^2$.

Begin with the middle ray. Its lower half has the weight $-2\Phi$ and is run through upwards. Its image is the upper half, run through downwards. The upper half has the weight $2\varrho$. So the exchange succeeds if

$$\Phi(z) = \varepsilon z^2\,\varrho\left(-\frac1z\right) .$$

And the two sides? The weight $\Phi(z + 1)$ becomes $w^2\,\Phi\left(1 - \frac1w\right)$, and this should be $\varepsilon\,\Phi(w - 1)$. Insert the last equation on both sides. It is the same as to ask for $\varrho\left(-1 - \frac1{w-1}\right) = \varepsilon\,\varrho\left(-\frac1{w-1}\right)$, that is

$$\varrho(z + 1) = \varepsilon\,\varrho(z) .$$

There is nothing else to ask. The question for a function on $\mathbb R^8$ has become one for a function on a half-plane.

:::atom geo.eight.functional-equation | Four paths that change places
Let $\varrho$ be holomorphic on the upper half-plane, let $\varepsilon = \pm1$, and let $\Phi(z) = \varepsilon z^2\varrho\left(-\frac1z\right)$. Suppose that $\varrho(z + 1) = \varepsilon\,\varrho(z)$ and

$$\Phi(z + 1) - 2\Phi(z) + \Phi(z - 1) = 2\varrho(z)$$

for all $z$, and that $|\varrho(z)| \le Ce^{-\pi\operatorname{Im}z}$ for $\operatorname{Im}z \ge \frac12$. Then the integral over the four pieces, multiplied by $i$, is a continuous function $f$ on $\mathbb R^8$ with $|f(x)| \le C'e^{-\sqrt2\pi|x|}$, and $\hat f = \varepsilon f$.
:::

The bound for $\varrho$ takes care of the real points. When $z$ comes down to $0$ along the ray, $-\frac1z$ goes up, and so $\Phi(z)$ is very small there.

If $|\Phi(z)|$ is at most $C(1 + |z|^2)e^{2\pi\operatorname{Im}z}$ high up, then [the first formula, with the square in front, holds for all $s > 2$](/atom/geo.eight.double-zeros). So $f$ has double zeros where $s$ is $4, 6, 8, \dots$ At $s = 2$ the integral diverges if $\Phi(it)$ really grows like $e^{2\pi t}$. There the integral is large like $\frac1{s-2}$, and it takes one of the two zeros away. This is just what we want.

::drills zeros

## The defect of $E_2$

So we look for a function $\varrho$ with two rules, one for $z \mapsto z + 1$ and one for $z \mapsto -\frac1z$. This is the home of the [modular forms][^modular]. But the second rule is an odd one. It contains a second difference. A polynomial $z^2$ has the second difference $2$, and $z$ and $1$ have $0$. So this would do,

$$\Phi(z) = z^2\varrho(z) + z\,B(z) + C(z) ,$$

if $\varrho$, $B$ and $C$ have the period $1$.

[^modular]: With $q = e^{2\pi iz}$ let $\sigma_k(n)$ be the sum of the $k$th powers of the divisors of $n$, and
  $E_2 = 1 - 24\sum\sigma_1(n)q^n$, $\ E_4 = 1 + 240\sum\sigma_3(n)q^n$, $\ E_6 = 1 - 504\sum\sigma_5(n)q^n$, $\ \Delta = q\prod(1 - q^n)^{24}$.
  Then $E_4(-\frac1z) = z^4E_4(z)$, $E_6(-\frac1z) = z^6E_6(z)$ and $\Delta(-\frac1z) = z^{12}\Delta(z)$.

Where do such polynomials in $z$ come from? From a flaw. The function $E_2$ would like to be a modular form, like $E_4$ and $E_6$, and it does not quite succeed:

$$E_2\left(-\frac1z\right) = z^2E_2(z) + \frac{6z}{\pi i} .$$

Usually the second term is a nuisance. Here it is what we need. For a term with $z^2$ and one with $z$ and one with $1$, the flaw has to occur twice. So take a square:

$$\varphi = \frac{(E_2E_4 - E_6)^2}{\Delta} .$$

The bracket $A = E_2E_4 - E_6$ goes under $z \mapsto -\frac1z$ to $z^6A + \frac{6z^5}{\pi i}E_4$. Square this, divide by $z^{12}\Delta$ and multiply by $z^2$, and you have

$$\Phi_+ = z^2\varphi - \frac{12i}\pi\,z\,\frac{AE_4}\Delta - \frac{36}{\pi^2}\,\frac{E_4^2}\Delta ,$$

a polynomial of the kind that we wanted, with $\varrho = \varphi$. It satisfies all the rules for $\varepsilon = 1$. And [it is small high up][^small], since the series of $E_2E_4 - E_6$ begins with $720q$.

[^small]: The first coefficients cancel, $1 - 1 = 0$, and the next give $240 - 24 + 504 = 720$. So $\varphi$ begins with $720^2q$.

## Three letters

For $\varepsilon = -1$ we need $\varrho(z + 1) = -\varrho(z)$. A series in $q$ cannot do this, but one in $p = e^{\pi iz}$ can. There are three functions of this kind that the two maps only exchange.

:::atom nt.modforms.level-two | Three functions that change places
Let $r_4(n)$ be the number of ways to write $n$ as a sum of four squares of whole numbers, and let

$$\begin{aligned} U &= 16\sum_{n\text{ odd}} \sigma_1(n)p^n, \\ V &= 1 + \sum_{n \ge 1} r_4(n)p^n, \\ W &= 1 + \sum_{n \ge 1} (-1)^nr_4(n)p^n . \end{aligned}$$

Then $V = U + W$. The map $z \mapsto z + 1$ takes $U, V, W$ to $-U, W, V$. The map $z \mapsto -\frac1z$ takes them to $-z^2W$, $-z^2V$, $-z^2U$. None of the three has a zero in the upper half-plane.
:::

So the search becomes [a game with three letters][^letters]. One tries fractions in which $z^2$ occurs once more below than above, and finds

$$\psi = 128\left(\frac{U + V}{W^2} + \frac{U - W}{V^2}\right) .$$

[^letters]: ![letters]
  The third letter goes to itself each time, and signs and factors $z^2$ are left out here.

Under $z \mapsto z + 1$ the two fractions change places, and each changes its sign. So $\psi(z + 1) = -\psi(z)$. The other map gives

$$\begin{aligned} \Phi_-(z) &= -z^2\psi\left(-\frac1z\right) \\ &= 128\left(\frac{V + W}{U^2} + \frac{W - U}{V^2}\right) . \end{aligned}$$

:::pause
And the second difference? Calculate $\Phi_-(z + 1) - \Phi_-(z)$.
+++
Under $z \mapsto z + 1$ the first fraction becomes $\frac{W + V}{U^2}$, as before, and the second one becomes $\frac{V + U}{W^2}$. So the difference is $128\left(\frac{U + V}{W^2} - \frac{W - U}{V^2}\right) = \psi(z)$. As all three letters have the period $2$, it is the same for $\Phi_-(z - 1) - \Phi_-(z)$. The second difference is $2\psi$.
:::

:::atom geo.eight.two-solutions | Two solutions, one for each sign
The function $\varphi$ satisfies all the conditions with $\varepsilon = 1$, and $\psi$ satisfies them with $\varepsilon = -1$. High up on the imaginary axis $\Phi_+(it)$ is nearly $-\frac{36}{\pi^2}e^{2\pi t} + \frac{8640}\pi t - \frac{18144}{\pi^2}$, and $\Phi_-(it)$ is nearly $e^{2\pi t} + 144$. In both cases the difference is at most $Ce^{-\pi t}$ for $t \ge 1$.
:::

::drills letters

There they are, two functions on $\mathbb R^8$ with $\hat f_+ = f_+$ and $\hat f_- = -f_-$, and with zeros at the lengths of $E_8$. Maryna Viazovska found them in 2016. Whether some mixture of the two has the right signs is another question, and it is [not a small one](/atom/geo.eight.inequality).

:::recall guess
This was your guess for the factor. Did you also expect what it does to the paths?
:::

:::write exchange proof | The two sides, with nothing in front of you
Let $\varrho$ and $\Phi$ be functions on the upper half-plane with $\Phi(z) = \varepsilon z^2\varrho\left(-\frac1z\right)$ and $\varrho(z + 1) = \varepsilon\varrho(z)$, where $\varepsilon = \pm1$. Prove that $w^2\,\Phi\left(1 - \frac1w\right) = \varepsilon\,\Phi(w - 1)$ for all $w$ in the upper half-plane, and say what this means for the integrals from $-1$ to $i$ and from $1$ to $i$.
+++ hint
$1 - \frac1w = \frac{w-1}w$. What is $-1$ divided by this?
+++ hint
$-\frac w{w-1} = -1 - \frac1{w-1}$.
+++
By definition $\Phi\left(\frac{w-1}w\right) = \varepsilon\,\frac{(w-1)^2}{w^2}\,\varrho\left(-1 - \frac1{w-1}\right)$. Since $\varrho(z - 1) = \varepsilon\varrho(z)$, this is $\frac{(w-1)^2}{w^2}\,\varrho\left(-\frac1{w-1}\right)$. And $\Phi(w - 1) = \varepsilon(w-1)^2\varrho\left(-\frac1{w-1}\right)$. So $w^2\,\Phi\left(1 - \frac1w\right) = \varepsilon\,\Phi(w-1)$.

The transform turns the integral of $\Phi(z+1)e_z$ from $-1$ to $i$ into one along an arc from $1$ to $i$, with the weight $w^2\,\Phi\left(1 - \frac1w\right)$. This is $\varepsilon$ times the weight that stands on the path from $1$ to $i$. The arc may be replaced by the straight path. So the transform turns the first integral into $\varepsilon$ times the second.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- To transform a product, write one factor as a sum of exponential functions. Then it only shifts something.
- If a symmetry does not fit the paths, lead them through a point that it leaves alone.
- Do not guess the conditions on the unknown weight. Let the pieces change places, and read the conditions off.
- A second difference kills $1$ and $z$ and leaves $z^2$ as a constant. So look for polynomials whose coefficients are periodic.
- What spoils one symmetry may be exactly what another problem needs.
:::

## Problems

:::write selfmade proof | A function of your own
Let $h$ be a continuous function of $t \ge 1$ that is $0$ for large $t$. Put $f(x) = \int_1^\infty h(t)\left(e^{-\pi t|x|^2} - t^{-4}e^{-\pi|x|^2/t}\right)dt$ on $\mathbb R^8$. Show that $\hat f = -f$ and $f(0) = \int_1^\infty h(t)(1 - t^{-4})\,dt$. Find an $h$, other than $0$, for which $f(0) = 0$.
+++ hint
What does the transform do to the bracket?
+++ hint
$h$ may be positive in one place and negative in another.
+++
The transform exchanges the two bells in the bracket and so changes its sign. The integral over $t$ runs over a finite piece, and there the bracket and its integral over $x$ are bounded, so one may transform under the integral. Hence $\hat f = -f$. For $x = 0$ the bracket is $1 - t^{-4}$. This is positive for $t > 1$. So take two hats $h_1, h_2 \ge 0$ over different pieces, one over $2 \le t \le 3$ and one over $4 \le t \le 5$. Let $c_1, c_2 > 0$ be their integrals against $1 - t^{-4}$. For $h = c_2h_1 - c_1h_2$ we get $f(0) = c_2c_1 - c_1c_2 = 0$.
:::
