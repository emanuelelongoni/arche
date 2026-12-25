---
id: dev.ana.integral.fundamental-one.broken-milometer
title: Why are area and slope inverse to each other?
status: draft
commission: the reading "why-area-slope-inverse-each" of the inquiry "riemann-integral" in docs/proposals/levels, written in the lane "analysis" of docs/commissions/first-readings/README.md
checks: dev.ana.integral.fundamental-one.broken-milometer/checks/
mathematics: dev.ana.integral.fundamental-one.broken-milometer/mathematics.yaml
assumes: []
---

The milometer of the car is broken. Only the needle for the speed still works. How far have we come?

The passenger takes a notebook. For every minute they write down the lowest and the highest speed that the needle showed. In a minute at $60$ to $72$ kilometres an hour we have made at least $1$ kilometre and at most $1.2$. The passenger adds up all the smaller numbers, and all the larger ones. The true way lies between the two sums.

:::write guess line
We drive for one hour. The speed never falls. It begins at $0$ and ends at $120$ kilometres an hour. How far apart are the two sums? Guess first, and then try to find out. You do not know how the speed grew.
:::

## Too little and too much

[Draw the speed][^stack] over the time. In each minute the lower number is a box under the graph, and the upper number is a box that reaches over it. What the two sums differ by is the small box in between.

[^stack]: ![stack]
  A speed that never falls. The green boxes are the lower sum. The light boxes on top are what the upper sum has more. On the right they are pushed together into one column.

If the speed never falls, each of these small boxes begins at the height at which the one before ended. Push them all into one column. They fit on top of each other, without gaps and without overlap. The column is as high as the whole rise, $120$ kilometres an hour, and as wide as one minute. So the two sums differ by exactly $2$ kilometres, however the speed grew.

And if the passenger looks every second? Then it is $\frac1{30}$ of a kilometre. The two sums can be brought as close as we like. Only one number can lie between all of them.

:::atom ana.integral.riemann | The integral
Let $f$ be a bounded function on the numbers from $a$ to $b$, where $a < b$. Cut this interval into finitely many pieces. The *lower sum* adds up, for all pieces, the width of the piece times the greatest lower bound of $f$ on it. The *upper sum* does the same with the least upper bound.

If for every $\varepsilon > 0$ there is a cutting for which the two sums differ by less than $\varepsilon$, then $f$ is *integrable*. The one number that lies between all lower and all upper sums is the *integral* $\int_a^b f(x)\,dx$.
:::

The sign $\int$ is a long S, for *sum*. Behind it stands a height times a small width. One also puts $\int_a^a f = 0$, and $\int_b^a f = -\int_a^b f$ for the way back.

:::pause
The passenger uses minutes, the driver every seventh minute and the traffic lights. Why can the lower sum of the one not be larger than the upper sum of the other?
+++
Cut at all the places at which one of the two cuts. If a piece is cut once more, the lower sum does not get smaller: on each part the lowest value is at least that of the whole piece. In the same way the upper sum does not get larger. So

$$\text{lower}_1 \le \text{lower}_{\text{both}} \le \text{upper}_{\text{both}} \le \text{upper}_2 .$$
:::

Which functions can be integrated? Those that never fall, by the column of boxes, and in the same way those that never rise. And those that are continuous: on short enough pieces [such a function varies as little as we like][^uniform], everywhere at once.

[^uniform]: On a closed interval, for every $\varepsilon > 0$ [one $\delta$ is enough for all points](/atom/ana.cont.uniform). If the pieces are shorter than $\delta$, the two sums differ by at most $\varepsilon\,(b - a)$.

:::atom ana.integral.continuous | Two large families
A function on the numbers from $a$ to $b$ is integrable if it is continuous. It is also integrable if it never falls.
:::

:::atom ana.integral.false-bounded | Has every bounded function an integral?
Every bounded function on the numbers from $0$ to $1$ is integrable.
:::

:::pause
Find a function for which the lower sum is always $0$ and the upper sum always $1$.
+++
Let $f(x) = 1$ if $x$ is a fraction of whole numbers, and $0$ if not. In every piece, however short, there are numbers of both kinds. So nothing lies between the sums $0$ and $1$ that deserves to be chosen, and the claim is false. (With [another idea of length](/atom/ana.lebesgue.existence) this function gets an integral after all.)
:::

From the sums one reads off [the rules](/atom/ana.integral.rules) that one expects. The integral of $f + g$ is the sum of the integrals. A larger function has a larger integral, or the same. And if one stops on the way, the two parts add up: $\int_a^c f + \int_c^b f = \int_a^b f$.

::drills sums

## The milometer runs

Now let the end move. Let $f$ be integrable from $a$ to $b$, and let

$$F(x) = \int_a^x f(t)\,dt .$$

This is a milometer: at every moment it shows how far we have come. How fast does it run? Its slope should be the speed. Can we prove it?

[Make a short step $h$.][^strip] The area grows by a strip, from $x$ to $x + h$.

[^strip]: ![strip]
  The area up to $x$, and the strip that a step adds. The box over the step has the height $f(x)$.

:::pause
Let $f$ be continuous at $x$. Compare the strip with the box of the width $h$ and the height $f(x)$. How large is the error, compared with $h$?
+++
Let $\varepsilon > 0$. For small $h$ all values of $f$ in the strip lie between $f(x) - \varepsilon$ and $f(x) + \varepsilon$. So the area of the strip lies between $(f(x) - \varepsilon)\,h$ and $(f(x) + \varepsilon)\,h$. It differs from $f(x)\,h$ by at most $\varepsilon h$. This is an error that is small compared with $h$. (For steps to the left it is the same with the signs turned.)
:::

So $F(x + h) = F(x) + f(x)\,h + \text{small}$, and [that is what a slope is][^slope].

[^slope]: $F'(x) = c$ says that $F(x + h) = F(x) + c\,h + r(h)$ with $\frac{r(h)}h \to 0$. [How does one calculate with slopes?](/read/dev.ana.deriv.mean-value.two-cameras)

:::atom ana.integral.fundamental-one | The slope of the area is the height
Let $f$ be integrable on the numbers from $a$ to $b$, and let $F(x) = \int_a^x f(t)\,dt$. Then $F$ is continuous. If $f$ is continuous at $x$, then $F$ has a slope at $x$, and $F'(x) = f(x)$.
:::

If $f$ jumps at $x$, the milometer still runs without a jump. It only changes its pace, and its graph may have a kink there.

This answers a question that has nothing to do with areas. Is a given function the slope of something? If it is continuous, *always*, for we can build the milometer.

:::atom ana.integral.antiderivative | Every continuous function is a slope
Let $f$ be continuous on the numbers from $a$ to $b$. Then $F(x) = \int_a^x f(t)\,dt$ has the slope $f(x)$ at every point $x$ from $a$ to $b$. Every other function with these slopes is $F + c$ with a constant $c$.
:::

The second part we know: the difference of two such functions is [level at every point of an interval][^level], so it is constant. Think of two passengers who read the same needle. They agree on every distance, but they may disagree about where the trip began. The functions with the slope $f$ are like [points without an origin](/read/dev.grp.actions.torsor.points-without-origin): their differences are numbers, but none of them is the first.

[^level]: [What does the sign of a slope say?](/read/dev.ana.deriv.sign.under-your-feet)

::drills runs

## From the slope back to the way

Now the other direction. The milometer has been repaired, and it shows $F(x)$. Its slope is the speed $f(x)$. Is the area under the speed the way that the milometer shows?

:::write back proof | Both directions
Let $F$ be a function with $F'(x) = f(x)$ for every $x$ from $a$ to $b$.

1. Let $f$ be continuous. Show that $\int_a^b f(x)\,dx = F(b) - F(a)$ with what you know already.
2. Now let $f$ be only integrable. Cut the interval into pieces. By the mean value theorem the change of $F$ on a piece is the width of the piece times a slope of $F$ somewhere on it. What follows for the lower and the upper sum?
+++ hint
For the second part: add up the changes of $F$ on all pieces. What cancels?
+++
1. The function $\int_a^x f$ also has the slope $f$, so it differs from $F$ by a constant. At $a$ it is $0$, so it is $F(x) - F(a)$. At $b$ this is the claim.
2. Let the cuts be at $a = x_0 < x_1 < \dots < x_n = b$. The change $F(x_i) - F(x_{i - 1})$ is $f(t_i)(x_i - x_{i - 1})$ for some $t_i$ in the piece. So it lies between the smallest and the largest box over this piece. Add over all pieces. On the left everything inside cancels, and $F(b) - F(a)$ remains. It lies between the lower and the upper sum, *for every cutting*. But if $f$ is integrable, only one number does this.
:::

:::atom ana.integral.fundamental-two | The change is the area under the slope
Let $F$ have a slope at every point from $a$ to $b$, and let the slope $F'$ be integrable there. Then

$$\int_a^b F'(x)\,dx = F(b) - F(a) .$$
:::

The two proofs are not the same. The first needs a continuous slope and builds the milometer. The second does not build anything. It [adds up the changes, and all that is inside cancels][^border]. Only the two ends remain.

[^border]: This is the seed of something large. In the plane and in space, too, one can add up changes over a region so that only its border remains. One of the consequences: [a disc cannot be mapped smoothly onto its border so that the border stays where it is](/atom/ana.forms.no-retraction).

And what a gain this is! To find the area under $x^2$ from $0$ to $1$ one would have to add up squares and take a limit. Now it is enough to *guess* a function with the slope $x^2$.

:::pause
Find $\int_0^1 x^2\,dx$, and the area under one arch of the sine, from $0$ to $\pi$. (The slope of $\cos x$ is $-\sin x$.)
+++
$\frac{x^3}3$ has the slope $x^2$. So the area is $\frac13 - 0 = \frac13$.

$-\cos x$ has the slope $\sin x$. So the area is $-\cos\pi + \cos0 = 2$. A whole number, under such a curve!
:::

Can one leave out that the slope is integrable? Not quite. The function $F(x) = x^2\sin\frac1{x^2}$, with $F(0) = 0$, has a slope at every point. But near $0$ [the slope passes every bound][^wild], upwards and downwards. So there are no lower and upper sums between $0$ and $1$, although $F(1) - F(0)$ makes sense.

[^wild]: For $x \ne 0$ it is $2x\sin\frac1{x^2} - \frac2x\cos\frac1{x^2}$. At $0$ it is $0$, because $|F(x)| \le x^2$.

:::recall guess
Two kilometres: the whole rise, for one minute.
:::

::drills back

## How it hangs together

::proofs strip-and-sum

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- The integral is the one number between all lower and all upper sums, if there is only one.
- A function that never falls has an integral, because the differences of the boxes fit into one narrow column. A continuous function on a closed interval has one, too.
- If the right end moves, the area grows by a strip, and the strip is nearly a box. So the slope of the area is the height, wherever the height is continuous.
- The change of a function is the sum of its changes on pieces, and everything inside cancels. So the change is the area under the slope, if the slope is integrable.
- Every continuous function on an interval is the slope of another function, and two functions with the same slope on an interval differ by a constant.
:::

## Problems

:::write average proof | The average is reached
Let $f$ be continuous from $a$ to $b$, where $a < b$. The number $\frac1{b - a}\int_a^b f(x)\,dx$ is the *average* of $f$.

1. Show that $f$ takes its average at some point between $a$ and $b$. Which theorem about slopes is this?
2. Give an integrable function that never takes its average.
3. Let $f(x) = \frac1x$ on the numbers from $1$ to $b$. Show that $\ln b \le b - 1$, where $\ln b = \int_1^b\frac{dx}x$ and $b > 1$.
+++ hint
What is the slope of $\int_a^x f$?
+++
1. Let $F(x) = \int_a^x f$. Its slope is $f$. By the mean value theorem there is a $t$ between $a$ and $b$ with $f(t) = F'(t) = \frac{F(b) - F(a)}{b - a}$, and this is the average. So the mean value theorem for $F$ says that $f$ reaches its average. [With weights](/atom/ana.integral.mean-value) it is true as well.
2. Let $f$ be $0$ from $0$ to $1$ and $1$ after it, up to $2$. The average is $\frac12$.
3. The average is a value $\frac1t$ with $t > 1$, so it is less than $1$. Hence $\ln b < b - 1$.
:::

:::write popcorn proof | Jumps at all fractions
For $x$ from $0$ to $1$ let $f(x) = \frac1q$ if $x = \frac pq$ is a fraction in lowest terms, and $f(x) = 0$ if $x$ is no fraction of whole numbers.

1. How many points are there with $f(x) \ge \frac1{10}$? Is this number finite?
2. Show that $f$ is integrable. What is the integral?
3. Let $F(x) = \int_0^x f$. At which points is $F'(x) = f(x)$? What does this say about the theorem on the slope of the area?
+++ hint
Give the finitely many points with large values very short pieces.
+++
1. Finitely many: the denominator is at most $10$, and for each denominator there are finitely many fractions. (There are $33$.)
2. Every piece contains numbers that are no fractions, so every lower sum is $0$. Let $\varepsilon > 0$. Only finitely many points have a value of at least $\varepsilon$, say $k$. Put them into pieces with the total width of at most $\varepsilon$. There the boxes have at most the height $1$, and all others at most the height $\varepsilon$. So the upper sum is at most $2\varepsilon$. The integral is $0$. This is worked out in [the library](/atom/ana.integral.eg-popcorn).
3. $F$ is $0$ everywhere, and so is its slope. So $F'(x) = f(x)$ exactly where $f(x) = 0$, that is, at the numbers that are no fractions. There $f$ is continuous, and the theorem applies. At a fraction $f$ is not continuous. The slope of the area exists there, but it is not the height.
:::
