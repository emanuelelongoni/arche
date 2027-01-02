title: Four beetles
question: How does one read the future from a rule for the rate?
design: first-equations
needs: derivative and integral, exponential function and logarithm, cosine, continuity and the intermediate value, slope of a curve
colour: #96321f
form: chapters

# Four beetles
@ When do they meet, and what is the good of knowing the way?

Four beetles sit in the corners of a square whose side is one metre. At the same moment each begins to walk towards the next one, always exactly towards the place where that one is *now*, and all are equally fast. The one it is after moves too, so each has to turn a little all the time.

*How far does each of them walk before they meet?*

One could try to find the curves first. That is much work. Before you begin, look at the square itself.

:::piece beetles
:::

*Let them walk, and choose how many there are.* The picture turns and shrinks, but at each moment it is a square. Why should it be one? Turn the whole picture by a quarter. It is the same picture, with the same rule, only with other names. Now a rule like this, "from where you are, go this way", [leaves only one future for each beginning](A:ana.contract.picard) as long as the beetles are apart. So the turned future is the same future. What was a square remains one.

:::try catch
How long is the way of each beetle?
+++ A hint
Forget where the beetles are. Look at one number only: the side $l$ of the square. How fast does it change?
+++ Another hint
One beetle walks along the side towards the next one. In which direction does the next one walk, seen from the first?
+++ Ours
Let the speed be $1$. A beetle walks straight towards its neighbour. This shortens the side at the rate $1$. The neighbour walks at a right angle to this side. At this moment that does not change the distance at all. So
$$l' = -1 .$$
The side loses one metre for each metre that is walked. It was one metre long, so each beetle walks *one metre*. That is as far as the way to the next corner would have been, had the neighbour sat still.
:::

We did not ask *where* the beetles are. We asked for one number, and how fast it changes. It changes at a constant rate, and so its whole future could be read off at once.

:::try hexagon
Now six beetles start from the corners of a regular hexagon with the side $1$. How far do they walk? And three, from the corners of a triangle?
+++ A hint
The neighbour no longer walks at a right angle. How much of its speed goes *away* from you?
+++ Ours
With $n$ beetles the direction turns by $\frac{360^\circ}n$ from one side to the next. The neighbour runs away along the side with the part $\cos\frac{360^\circ}n$ of its speed. So
$$l' = -\left(1 - \cos\tfrac{360^\circ}n\right) .$$
For six this is $-\frac12$, and each walks $2$. For three it is $-\frac32$, since the neighbour comes partly towards you, and each walks $\frac23$.
:::

:::try around
How often do the four beetles run round the centre before they meet?
+++ A hint
How large is the angle between a beetle's direction and the line from it to the centre?
+++ Another hint
How much smaller has the square become after one round? And after the next?
+++ Ours
The angle between a side of a square and the line to its centre is always $45^\circ$. At the distance $r$ from the centre a beetle comes nearer at the rate $\cos45^\circ$, and it goes round, sideways, at the rate $\sin45^\circ$. These are equal. So while the direction of a beetle, seen from the centre, turns by the small angle $d\theta$, it goes sideways by $r\,d\theta$, and $r$ loses just as much: $dr = -r\,d\theta$. That means $r = r_0e^{-\theta}$.

After one round the distance has been divided by $e^{2\pi} = 535.5$, after two by $535.5$ again. It never is $0$ after finitely many rounds. So they run round the centre *infinitely often*, on a way of one metre, in a finite time. The first round takes nearly all of it. When it is over, less than two millimetres are left of the metre.
:::

The question about the way had an answer in one line, and the question about the rounds a strange one. Both came from the same rule. It is a matter of asking the rule for the right number.

What if the beetles do not sit in the corners of a regular figure, but anywhere, ten of them, spread over a floor? Then no turning helps, and there is no hope of a formula. But the question has not changed. Which number should we look at?

:::try anywhere
Let $n \ge 2$ beetles start at any places, the first after the second, the second after the third, and the last after the first. Let $L$ be the sum of all $n$ distances from hunter to hunted. Show that $L$ falls, and at least at the rate $1 - \cos\frac{360^\circ}n$, as long as no beetle has caught its prey.
+++ A hint
Let $\theta_i$ be the angle by which the direction turns from the side of beetle $i$ to the side of beetle $i+1$, between $0^\circ$ and $180^\circ$. At what rate does the side of beetle $i$ change?
+++ Another hint
Show that the angles add up to at least $360^\circ$. What would it mean for the directions if the sum were smaller?
+++ Ours
Each side changes at the rate $-(1 - \cos\theta_i)$, as before. So
$$L' = -\sum_i(1 - \cos\theta_i) ,$$
and no part of the sum is negative.

Now draw the directions of the sides as points on a circle, and walk from the first to the second, on to the third, and at last back to the first, each time the shorter way. If this walk were shorter than the whole circle, it would leave a point out, so it would cover only an arc. It ends where it began, so it would have to run through the arc to one end and back to the other, and the arc would be shorter than half the circle. Then all sides would point more or less the same way: each would have a part along the middle of the arc. But the sides lead round and back to the beginning, so they add up to $0$. That can't be.

So $\sum\theta_i \ge 360^\circ$. One of the $n$ angles is at least $\frac{360^\circ}n$, and this one alone gives the promised rate.
:::

:::try everyone
Conclude that all beetles meet, wherever they start, and give a time after which it must have happened.
+++ A hint
What happens when a beetle catches its prey?
+++ Ours
From then on both are at the same place and hunt the same beetle, so they walk together. Now there are fewer hunters, and the sum of the distances is the same as just before. With $m$ hunters it falls at least at the rate $1 - \cos\frac{360^\circ}m$, and for $2 \le m \le n$ this is not less than $1 - \cos\frac{360^\circ}n$. So at the speed $1$ the sum is $0$ at the latest after the time
$$\frac{L}{1 - \cos\frac{360^\circ}n} .$$
When it is $0$, they are all at the same place.
:::

:::law All beetles meet
Let $n \ge 2$ beetles in a plane hunt each other in a ring, each at the speed $1$ straight towards the next. If the distances between hunter and hunted add up to $L$ at the start, then all of them are at one place at the latest after the time $\dfrac L{1 - \cos\frac{360^\circ}n}$.
:::

Nobody can write down the ways of ten beetles from ten places. Yet we know how the story ends, and by when.

:::answer 0
A first answer, however rough. **How does one read the future from a rule for the rate?** What have we asked the rule, what have we not asked, and what did we get to know?
:::

# A rope round a post
@ What does a constant factor do?

A ship of many tons pulls at a rope. On the quay stands one sailor. He has laid the rope three times round an iron post, holds the free end in his hand, and the ship stays where it is.

The rope presses on the post, and so it rubs. How much a surface can hold by rubbing depends on how strongly it is pressed: it is at most $\mu$ times the pressing force, with a number $\mu$ that depends on the two materials. For rope on iron we take $\mu = 0.3$.

:::try slice
Let $T(\theta)$ be the pull in the rope after it has gone round by the angle $\theta$, measured as a length on the circle of radius $1$, so that a full turn is $2\pi$. $T(0)$ is the hand of the sailor. How fast can $T$ grow with $\theta$? Does it matter how thick the post is?
+++ A hint
Take a small piece of rope that goes round by the angle $d\theta$. At both ends it is pulled with nearly the same force $T$, but not in quite opposite directions.
+++ Another hint
The two pulls together press the piece against the post. With which force?
+++ Ours
At each end the pull points a little inwards, by the angle $\frac{d\theta}2$. Together the two press the piece on the post with the force $2T\sin\frac{d\theta}2$, and for small angles this is nearly $T\,d\theta$. So the rubbing can hold at most $\mu T\,d\theta$. This is what the pull can grow by. When the rope is just about to slip,
$$T' = \mu T .$$
The thickness of the post does not occur. On a thicker post the same angle has more rope, but each centimetre is pressed less.
:::

This is another kind of rule. The rate is not constant. It is in proportion to what is there already. What does such a rule know, and what does it not know?

It does not know *where* one is on the post. The second turn has the same rule as the first. And it does not know how strong the pull is in newtons: if $T$ follows the rule, then so does $2T$.

:::try turns
Use these two remarks only. If the first turn makes the pull $q$ times as large, what do three turns do? Then find $q$, and say what the sailor holds if he pulls with $100$ newtons.
+++ A hint
The second turn begins with the pull $qT(0)$.
+++ Another hint
For $q$ one needs the rule after all. Is there a function that is its own rate, up to the factor $\mu$? How do you see that there is no other?
+++ Ours
A beginning $q$ times as large gives everything $q$ times as large. So the second turn makes $q\cdot q$ out of $1$, and three turns make $q^3$.

The function $e^{\mu\theta}$ follows the rule. If $T$ follows it too, then $T(\theta)\,e^{-\mu\theta}$ has the rate $\mu Te^{-\mu\theta} - \mu Te^{-\mu\theta} = 0$, so it is constant, and $T(\theta) = T(0)\,e^{\mu\theta}$. One turn gives $q = e^{0.3\cdot2\pi} = 6.59$, and three turns give $e^{5.65} = 286$. From $100$ newtons come $28\,600$. This is the weight of nearly three tons, held with a hand that could just lift a bucket of water.
:::

:::piece rope
:::

*Change the turns, and what the hand does.* Each further turn multiplies. It is the same multiplication at each place, and that is why it runs away.

The angle plays the part of time here. Nothing in the word "rate" needs a clock. Along a post, down a shaft, or along a road, wherever a quantity changes from place to place, there may be a rule for how fast.

:::try pillar
A stone pillar shall carry a load. The stone may be pressed with at most $10$ million newtons on each square metre. But the pillar itself is heavy, one cubic metre weighs $27\,000$ newtons, and the lower parts have to carry the upper ones. How must the area $A$ of the pillar grow downwards so that the stone is pressed equally at each height? How far down is it before the area has doubled?
+++ A hint
Let $y$ be the depth below the top. What does a slice of thickness $dy$ add to the weight that is carried, and how much area does this need?
+++ Ours
The slice weighs $27\,000\,A\,dy$ newtons, and this needs the additional area $\frac{27\,000}{10^7}A\,dy$. So $A' = 0.0027\,A$ if $y$ is counted in metres, and the area grows like $e^{0.0027y}$. It doubles after $\frac{\ln2}{0.0027} = 257$ metres, then again after $257$ metres, and so on. At no height is the pillar too weak. But a pillar of ten kilometres would have to be $2^{39}$ times as wide in area at the foot as at the top, nearly $550$ thousand million times. *How large* the load at the top is does not matter for this number.
:::

For a rope on a post one can ask for the pull after any angle, and there is a formula. This is a stroke of luck, and it should not deceive us. In the next case there is a formula too, but it is of little use. One sees more without it.

# A little too much
@ What does the rate know, if it depends on the state alone?

In a large lake live fish. If there are few, they multiply, and the more there are, the more young ones. If the lake is full, there is no room for more. Let $x$ be the stock as a share of the full lake, so $x = 1$ is full, and choose the unit of time well. The simplest rule with both properties is
$$x' = x(1 - x) .$$
Now somebody catches fish, and in each unit of time the same amount $h$:
$$x' = x(1 - x) - h .$$

:::piece lake
:::

*Choose the catch and the stock at the start.* On the left is the rule itself, the rate over the stock. Where the curve is above the line, the stock grows, so the point moves to the right. Where it is below, the point moves to the left. On the right is what happens in the course of time.

:::try rest
For which catches are there stocks that do not change? What happens to the others?
+++ A hint
Where is $x(1-x) = h$? How large can $x(1-x)$ be?
+++ Ours
The parabola $x(1-x)$ has its top at $x = \frac12$, with the value $\frac14$. If $h < \frac14$, there are two places with the rate $0$,
$$x_- = \frac{1 - \sqrt{1-4h}}2 , \qquad x_+ = \frac{1 + \sqrt{1-4h}}2 .$$
Between them the rate is positive, outside it is negative. So whoever starts above $x_-$ goes to $x_+$, from the left or from the right. Whoever starts below $x_-$ loses all the fish. If $h > \frac14$, the rate is negative everywhere, and the lake will be empty, however full it was.
:::

We have used something that deserves a proof. We said that the stock *goes to* $x_+$. Could it not run past, turn round, and swing to and fro, as things often do?

:::try noway
Let $x' = f(x)$, where $f$ has a continuous derivative. Show that $x$ never turns back: it is constant, or it always grows, or it always falls. Where can it be heading if it stays bounded for ever?
+++ A hint
To turn back, it must have the rate $0$ at some moment. What else could the thing do from this place?
+++ Another hint
Rules of this kind leave [one future, and one past, for each state](A:ana.contract.picard).
+++ Ours
Suppose that the rate is $0$ at the moment $t_0$, at the place $c = x(t_0)$. Then $f(c) = 0$. So to rest at $c$ for ever obeys the rule, and it goes through the same state at the same moment. There is only one such motion. So $x$ rests, and has always rested.

If $x$ does not rest, its rate is therefore never $0$. It is continuous, so it always has the same sign.

If $x$ grows and stays bounded, it tends to a number $c$, and its rate tends to $f(c)$. If this were not $0$, then $x$ would go on growing at nearly this rate and would not stay bounded. So $f(c) = 0$: it is heading for a place of rest.
:::

:::law No turning back
Let $f$ have a continuous derivative, and let $x' = f(x)$ for all times $t \ge 0$. Then $x$ is constant, or it grows all the time, or it falls all the time. If it stays bounded, it tends to a place where $f$ is $0$.
:::

On a line, with a rule that looks only at the state, nothing can swing. The future is very simple. The only thing that can be interesting is how long it takes. And for this the rule has an answer that needs no formula for $x$: at the place $x$ the thing needs the time $\frac{dx}{|f(x)|}$ for the way $dx$. So *time is an area*, the area under the curve of $\frac1{|f|}$.

:::try passage
Let the catch be only a little too large, $h = \frac14 + \varepsilon$. How long does it take until a full lake is empty? Compare $\varepsilon = 0.01$ and $\varepsilon = 0.0025$.
+++ A hint
Write the rule with $u = x - \frac12$.
+++ Another hint
$x(1-x) = \frac14 - u^2$. And $\int\frac{du}{u^2 + \varepsilon} = \frac1{\sqrt\varepsilon}\arctan\frac u{\sqrt\varepsilon}$.
+++ Ours
The rate is $-(u^2 + \varepsilon)$, and $u$ goes from $\frac12$ to $-\frac12$. So the time is
$$\int_{-1/2}^{1/2}\frac{du}{u^2+\varepsilon} = \frac2{\sqrt\varepsilon}\arctan\frac1{2\sqrt\varepsilon} .$$
For small $\varepsilon$ the last factor is nearly $\frac\pi2$, and the time is nearly $\frac\pi{\sqrt\varepsilon}$. For $\varepsilon = 0.01$ one gets $27.5$, for $\varepsilon = 0.0025$ it is $58.8$. If the catch comes four times as close to the bearable one, the end is put off about twice as long.
:::

Look where this time is spent. Around $x = \frac12$ the rate is nearly $0$, and there the stock lingers. Over years the fishermen see a stock that hardly changes at half the full lake, and all seems well. Then it goes down, faster and faster. The rate at which it goes down is no secret. It has been in the rule from the beginning, and only the time was long.

:::try share
Another agreement: nobody catches a fixed amount. Instead each unit of time a fixed *share* $e$ of the stock is caught, by a fixed number of boats, say. So $x' = x(1-x) - ex$. Which share brings the most in the long run? And what happens if one takes a little too much here?
+++ A hint
Where does the stock come to rest?
+++ Ours
For $e < 1$ the rate $x(1 - e - x)$ is positive up to $x = 1 - e$ and negative above. So from any stock except $0$ the lake goes to $1 - e$, and the catch in each unit of time is then $e(1-e)$. This is largest for $e = \frac12$, and it is $\frac14$. It is the same greatest catch as before.

But if one takes a little too much, say $e = 0.55$, the stock goes to $0.45$ and the catch to $0.2475$. One loses a little, notices it, and can go back. With the fixed amount the same mistake empties the lake. The best catch is the same number in both agreements. In one it lies on a gentle hill, in the other on the edge of a cliff.
:::

:::read R:dev.ana.rates.travel-time.the-last-friday | The last Friday
What happens if the rate grows with the state so fast that infinity is reached on a certain day.
:::

:::answer 1
**How does one read the future from a rule for the rate?** For one number whose rate depends on this number alone, what does one have to look at? Which questions need a calculation, and which don't?
:::

# Sharks and fish
@ What becomes possible with two numbers?

During the war of 1914 to 1918 little was fished in the Adriatic Sea. Afterwards the zoologist Umberto D'Ancona went through [the figures of the fish markets](https://en.wikipedia.org/wiki/Lotka%E2%80%93Volterra_equations) and found something that puzzled him. In the years of the war the share of sharks and other hunters in the catch had been *larger*. One would think that a rest does good to all fish. Why did it do more good to the hunters? He asked the mathematician Vito Volterra.

Let $x$ be the amount of small fish and $y$ that of the sharks. Without sharks the small fish would grow in proportion to their number. The sharks eat them, and the more there are of both, the more often they meet. Without fish the sharks would die out. With positive numbers $a, b, c, d$ this gives
$$x' = x(a - by) , \qquad y' = y(dx - c) .$$

:::piece sharks
:::

*Choose a beginning, and let the years pass.* Many small fish feed many sharks. Many sharks leave few fish. Then the sharks starve, and the fish come back. With two numbers a thing can turn back, and here it does so for ever.

There is no formula for $x$ and $y$ as functions of time in the usual signs. So let us forget the time. If one looks only at the curve in the plane of $x$ and $y$, its slope is $\frac{y'}{x'}$, and time drops out.

:::try forget
Find an expression in $x$ and $y$ that never changes during the motion.
+++ A hint
$\frac{dy}{dx} = \frac{y\,(dx - c)}{x\,(a - by)}$. Here the $d$ in $\frac{dy}{dx}$ is the sign of the derivative, and the one in $dx - c$ is the number. Bring everything with $y$ to one side and everything with $x$ to the other.
+++ Another hint
$\left(\frac ay - b\right)y' = \left(d - \frac cx\right)x'$ holds at each moment. Of what are the two sides the rates?
+++ Ours
The left side is the rate of $a\ln y - by$, the right side that of $dx - c\ln x$. So
$$H = \left(dx - c\ln x\right) + \left(by - a\ln y\right)$$
has the rate $0$. The number $H$ is settled at the start and stays.
:::

:::try loop
Conclude that every motion with $x, y > 0$ is a rest or runs round the point $\left(\frac cd, \frac ab\right)$ on a closed curve, always in the same sense.
+++ A hint
Draw the function $dx - c\ln x$ for $x > 0$. Where is it smallest? What does it do near $0$ and far away?
+++ Another hint
Fix the value of $H$. For which $x$ are there two values of $y$, for which one, for which none?
+++ Ours
The first part of $H$ falls until $x = \frac cd$ and rises afterwards, towards infinity on both sides. The second part does the same with $y = \frac ab$. If $H$ has its smallest value, both parts have theirs, and the thing sits at the point $\left(\frac cd, \frac ab\right)$, where both rates are $0$.

If $H$ is larger, then $x$ can move between two bounds, at which the second part is as small as it can be. For each $x$ strictly between them there are two values of $y$, one above $\frac ab$ and one below. At the bounds they come together. So all states with this $H$ form one closed curve around the point.

On the upper arc $y > \frac ab$, so $x' < 0$, and on the lower one $x' > 0$. Both rates are $0$ together only at the point in the middle, which is not on the curve. So the speed along the curve has a smallest value that is positive, and the curve has a finite length. The motion runs round all of it in a finite time and begins again.
:::

Nothing settles here. The curve is chosen at the start and never forgotten. Yet there is a balance of another kind, and it answers D'Ancona's question.

:::try mean
Show that the mean of $y$ over one round is $\frac ab$, and that of $x$ is $\frac cd$. *Whatever* the round.
+++ A hint
The rule for $x$ says $\frac{x'}x = a - by$. Of what is the left side the rate?
+++ Ours
It is the rate of $\ln x$. After one round $x$ is what it was, so $\ln x$ has changed by $0$ in all. So the mean of $a - by$ over the round is $0$, and the mean of $y$ is $\frac ab$. The rule for $y$ gives the other mean in the same way.
:::

:::try harvest
Now there are fishermen. They take small fish and sharks alike, a share $e$ of each in each unit of time. What happens to the two means? What did D'Ancona see?
+++ A hint
Which of the four numbers does the fishing change, and how?
+++ Ours
The rules become $x' = x(a - e - by)$ and $y' = y(dx - (c + e))$. That is the same system with $a - e$ in place of $a$ and $c + e$ in place of $c$. As long as $e < a$ the means are
$$\begin{aligned}&\tfrac{c+e}d \ \text{ for the small fish} ,\\ &\tfrac{a-e}b \ \text{ for the sharks} .\end{aligned}$$
Moderate fishing means *more* small fish on the average, and fewer sharks. In the war it was the other way round: less fishing, more sharks and fewer small fish. That fits the figures from the markets.
:::

:::law Fishing helps the small fish
Let $a, b, c, d > 0$, $0 \le e < a$, $x' = x(a - e - by)$, $y' = y(dx - c - e)$, and $x, y > 0$. Then the means over one round are $\frac{c+e}d$ for $x$ and $\frac{a-e}b$ for $y$.
:::

The library has this with [the closed curves and the means](A:ana.plane-flows.predator). It is worth keeping in mind in a garden. A poison that kills greenfly and ladybirds alike is fishing. In this model it leaves more greenfly on the average than before.

But how much of this survives if the model is a little wrong? It must be a little wrong. Without sharks the small fish would grow for ever, and no sea is so large.

:::try crowd
Let the small fish hinder each other a little, too: $x' = x(a - by - \varepsilon x)$ with a small $\varepsilon > 0$. Let $(p, q)$ be the point where both rates are $0$. Show that the same expression $H$, now with its smallest value at $(p, q)$, no longer stays the same.
+++ A hint
$p = \frac cd$, and $a = bq + \varepsilon p$. Take $H = d\,(x - p\ln x) + b\,(y - q\ln y)$.
+++ Ours
With $a = bq + \varepsilon p$ and $c = dp$ the rules read $x' = x\bigl(b(q-y) + \varepsilon(p-x)\bigr)$ and $y' = dy(x-p)$. So the rate of $H$ is
$$d(x-p)\bigl(b(q-y) + \varepsilon(p-x)\bigr) + bd\,(y-q)(x-p) = -\varepsilon d\,(x-p)^2 .$$
It is never positive, so the motion slips from its curve to smaller and smaller ones.
:::

It can be shown that all of them [end at the resting point](A:ana.plane-flows.lasalle), provided that $\varepsilon$ is so small that $q > 0$. The endless round was a knife's edge. An arbitrarily small hindrance turns the circles into spirals. The means are more robust: whatever the motion does, as long as it stays between positive bounds, the long mean of $x$ is still $\frac cd$, by the same argument. So one has to ask not only what a rule says, but also which of its answers would survive if the rule were a little different.

# Fences
@ What if the rule changes in the course of time?

Here is a rule that looks harmless:
$$x' = x^2 - t .$$
The rate depends on the state, and also on the time. No solution of it can be written with the usual functions and their integrals. (Joseph Liouville showed in 1841 [which equations of this family](https://encyclopediaofmath.org/wiki/Riccati_equation) can be solved like that, and this one is not among them.) So nobody will hand us a formula. What *can* one know?

:::piece ridge
:::

*Choose the beginning $x(0)$ and look where it leads.* The small strokes show the rule: at each place the slope that a solution must have there. The dark curve is where the slope is $0$, that is $x^2 = t$. Some solutions fall down and then creep along the lower branch. Others shoot up. Can you find a beginning between them, so that the solution stays near the upper branch? Take one digit more, and again one digit more.

Two things can be seen, and we would like to be sure of them. *Below, all come together. Above, exactly one stays.* The tool for both is a fence.

:::try fence
Let $x' = f(t, x)$, and let $\alpha$ be a curve that is less steep than the rule at all its places: $\alpha'(t) < f(t, \alpha(t))$. Show that a solution that is on the curve or above it at one time is above it ever after.
+++ A hint
Suppose that the solution touches the curve again, for the first time. How do the two slopes compare there?
+++ Ours
Let $w = x - \alpha$. Wherever $w = 0$, the solution is on the curve, and its slope $f(t, \alpha(t))$ is larger than that of the curve. So $w' > 0$ there: *whenever $w$ is $0$, it is just passing from negative to positive.* If $w \ge 0$ at one time, it is therefore positive directly afterwards. If it were $0$ again later, take the first such time. Before it $w$ was positive, so there it could not be growing. That contradicts $w' > 0$.
:::

:::law The fence
Let $x' = f(t, x)$ and $\alpha'(t) < f(t, \alpha(t))$ for all $t \ge t_0$. If $x(t_0) \ge \alpha(t_0)$, then $x(t) > \alpha(t)$ for all $t > t_0$ for which the solution exists. The same holds with all three signs turned round.
:::

One can only climb over such a fence in one direction. Two fences can form a funnel, and what is in a funnel can't get out.

:::try funnel
For $t > 0$ look at the two branches $x = \sqrt t$ and $x = -\sqrt t$. Which way do solutions cross them? What happens to a solution that is once between them?
+++ Ours
On both branches the slope of the rule is $0$. The upper branch rises, so it is steeper than the rule: solutions cross it downwards. The lower branch falls, so it is less steep than the rule, and solutions cross it upwards. Whatever is between them stays between them. There $x^2 < t$, so it falls for ever.
:::

:::try creep
Show more: such a solution comes as near to the lower branch as one likes, $x(t) + \sqrt t \to 0$.
+++ A hint
Set up a third fence, a little above the lower branch. Try $x = -\sqrt{t - \delta}$ with a small $\delta > 0$.
+++ Another hint
On this curve the rule has the slope $-\delta$. How steep is the curve itself when $t$ is large? And how fast does a solution fall that is still above it?
+++ Ours
On the curve $-\sqrt{t-\delta}$ the rule says $x' = (t - \delta) - t = -\delta$. The curve itself has the slope $-\frac1{2\sqrt{t-\delta}}$, and for large $t$ this is nearer to $0$ than $-\delta$. So from some time on, solutions cross the curve only downwards.

Do they reach it? As long as a solution of the funnel is above it, there are two cases. If $x^2 \le t - \delta$, it falls at least at the rate $\delta$. If $x > \sqrt{t - \delta}$, near the upper branch, its rate is at most $0$, while $\sqrt{t-\delta}$ grows beyond all bounds. So it can't stay there. From then on it falls at the rate $\delta$ or faster, and the fence itself falls ever more slowly. So it must meet the fence.

After that $x$ lies between $-\sqrt t$ and $-\sqrt{t-\delta}$. The distance of these two is $\frac\delta{\sqrt t + \sqrt{t-\delta}}$, and it tends to $0$.
:::

So there is a whole crowd of beginnings, and one and the same end. After a while nobody can tell where a solution has come from. Such a rule *forgets*.

Upstairs it is the reverse. Between the curves $\sqrt t$ and $\sqrt{t+1}$ is a narrow lane that becomes narrower and narrower. On the lower curve solutions fall out of the lane. On the upper one the rule says $x' = (t+1) - t = 1$, while the curve has at most the slope $\frac12$. So there they leave the lane upwards. Everything runs away from this lane. Is there anything that stays?

:::try stays
Show that at least one beginning $x(0)$ between $0$ and $1$ stays in the lane for ever.
+++ A hint
Divide the beginnings into those that leave the lane downwards and those that leave it upwards. Suppose that there are no others.
+++ Another hint
If a solution leaves the lane downwards, what do those do that begin very near to it?
+++ Ours
The beginning $0$ leaves downwards: at the time $0$ it is on the lower curve, and afterwards below. The beginning $1$ leaves upwards. Let $U$ be the set of all beginnings in $[0,1]$ that are above the upper curve at some time, and $D$ the set of those that are below the lower one at some time.

If a solution is above the upper curve at a certain moment, then all that begin near enough to it are above it at that moment, too, since solutions [depend continuously on their beginning](A:ana.contract.dependence). The same holds for $D$. So $U$ and $D$ are both open in $[0,1]$. They have no beginning in common, because of the fences: who has left upwards stays above. If together they were all of $[0,1]$, then the interval would be cut into two open parts that are not empty. An interval can't be cut like that. So something is left over. It never leaves the lane.
:::

:::try onlyone
Show that there is only one.
+++ A hint
Take two solutions $x < z$ that both stay in the lane. What is the rate of $z - x$?
+++ Ours
$(z - x)' = z^2 - x^2 = (z+x)(z-x)$. In the lane both are at least $\sqrt t \ge 0$, so the distance never shrinks. But the lane has the width $\sqrt{t+1} - \sqrt t = \frac1{\sqrt{t+1}+\sqrt t}$, and this tends to $0$. So $z - x$ can't be positive.
:::

There is exactly one, and it begins at $x(0) = 0.72901\dots$ It is like a coin that stands on its edge. Every finite list of digits is wrong for it, and sooner or later a solution notices.

:::try explode
And those that leave upwards? Show that they do not live for ever: they reach infinity at a finite time.
+++ A hint
Above the upper fence the rate is more than $1$. So sooner or later $x$ is larger than $\sqrt{2t}$, and stays so.
+++ Another hint
If $t < \frac{x^2}2$, then $x' > \frac{x^2}2$. What does this mean for $\frac1x$?
+++ Ours
Suppose that the solution lived for ever. Above the upper fence $x^2 - t > 1$, so $x$ grows at least as fast as $t$, and this overtakes $\sqrt{2t+2}$. On the curve $\sqrt{2t+2}$ the rule has the slope $t + 2$, and the curve has a smaller one. So $x$ stays above it, by the fence. From then on $t < \frac{x^2}2$, and $x' > \frac{x^2}2$. So the rate of $\frac1x$, which is $-\frac{x'}{x^2}$, is less than $-\frac12$. After the time $\frac2x$ at the latest $\frac1x$ would be $0$ or negative. That can't be, for $x$ is positive. So the solution ends before.
:::

We have no formula, and yet we know the fate of every solution that begins between $0$ and $1$: one stays on the ridge, those above it shoot up to infinity, those below it join the lower branch.

:::answer 2
**How does one read the future from a rule for the rate?** You have now read futures with a formula, with an area, with a number that does not change, and with fences. What do these ways have in common, and what decides which one to try?
:::

# Curves made to order
@ Can one ask for the future and look for the thing?

So far the rule was given, and we asked what would happen. A builder asks the other way round. *This* shall happen. What must the thing look like? The answer is again a rule for a rate, but now it is the thing that grows from it.

:::try clock
Water runs out of a vessel through a small hole in the bottom. If the water stands at the height $h$, it leaves with a speed in proportion to $\sqrt h$. The vessel shall serve as a clock: the water shall sink *equally much in each hour*, so that one can draw the hours as evenly spaced lines. The vessel is round, with the radius $r$ at the height $h$. Which shape does it need?
+++ A hint
When the level sinks by $dh$, how much water has left?
+++ Ours
The water that leaves in the time $dt$ is in proportion to $\sqrt h\,dt$, and it is also $\pi r^2\,|dh|$. If $h$ falls at a constant rate, then $r^2$ must be in proportion to $\sqrt h$, so
$$r = k\,h^{1/4} .$$
Such a vessel is very pointed at the hole. At a sixteenth of the height it is still half as wide as at the top.
:::

Here the rule for the rate had only to be read backwards. More is needed if the wish concerns a whole curve.

A square wheel bumps along on a flat road. Its axle goes up and down. Let us leave the wheel as it is and build another road, on which the axle stays at the same height. Is there one?

:::piece wheel
:::

*Turn the wheel.* It does not slip, and the axle does not rise or fall. There are such tracks in several museums, with tricycles to ride on. How does one find the road?

:::try road
Let the axle move along the line at the height $0$, and let the road lie at the depth $y(x)$ below the place $x$. The wheel has the radius $r(\theta)$, that is, it touches the ground with the point whose distance from the axle is $r(\theta)$ when it has turned by $\theta$. Which two equations tie the road to the wheel?
+++ A hint
At each moment the wheel turns about the point where it touches the road, for this point does not slip. In which direction does the axle move then? And how fast?
+++ Ours
The axle moves at a right angle to its connection with the touching point. It shall move level. So the touching point lies *vertically below* the axle, and the depth is the radius: $y = r(\theta)$. While the wheel turns by $d\theta$ about this point, the axle advances by $r\,d\theta$. So
$$y = r(\theta) , \qquad dx = r(\theta)\,d\theta .$$
:::

:::try hump
Find the road for a wheel with straight sides whose middles are at the distance $1$ from the axle. It touches with the middle of a side when $\theta = 0$.
+++ A hint
How far is a straight line from the axle in the direction that makes the angle $\theta$ with the perpendicular?
+++ Another hint
$r = \frac1{\cos\theta}$. Calculate the slope $\frac{dy}{dx}$, and then ask how it changes with $x$.
+++ Ours
From $y = \frac1{\cos\theta}$ one gets $dy = \frac{\sin\theta}{\cos^2\theta}\,d\theta$, and $dx = \frac{d\theta}{\cos\theta}$. So the slope is $p = \frac{dy}{dx} = \tan\theta$. Its rate is
$$\frac{dp}{dx} = \frac{1}{\cos^2\theta}\cdot\cos\theta = \frac1{\cos\theta} = y .$$
So $y' = p$ and $p' = y$, with $y = 1$ and $p = 0$ at $x = 0$. The sum $y + p$ is its own rate and begins with $1$, so it is $e^x$. The difference $y - p$ has the rate $-(y - p)$, so it is $e^{-x}$. This gives
$$y = \frac{e^x + e^{-x}}2 .$$
It is a depth, so the road is a hump. Each side of the square rolls over one hump, from $\theta = -45^\circ$ to $45^\circ$. At its ends the hump has the slopes $-1$ and $1$, so two neighbouring humps meet at a right angle, and into it the corner of the square fits exactly.
:::

One has seen this curve before, upside down. A chain that hangs between two nails has the same shape.

:::try chain
Why? Let $s$ be the length of chain from its lowest point to a certain place. Compare what the slope is there, for the chain and for the road.
+++ A hint
A piece of chain from the lowest point to the place is held by two pulls: a horizontal one at the lowest point, and one along the chain at the other end. And it has a weight.
+++ Ours
The pull at the upper end must balance the horizontal pull $c$ at the lowest point and the weight, which is in proportion to $s$. So the slope there is $\frac{ws}c$, where $w$ is the weight of a unit of length. Choose the unit of length so that this is $s$: *the slope is the length.*

On the road the wheel has rolled off the length $s$ from the top of the hump, so its touching point is at the distance $s$ from the middle of its side. This distance is $\tan\theta$, since the side is at the distance $1$ from the axle. And $\tan\theta$ is the slope. So for the road, too, the slope is the length. Both curves begin level and follow the same rule, so they are the same curve, one turned over.
:::

The chain knows nothing of wheels, and the wheel knows nothing of weights. They have the same rule for the rate, and so the same shape.

:::try spiral
Which wheel rolls on a straight road that goes *downhill* all the time, while its axle stays at the same height? Let the slope be $45^\circ$.
+++ A hint
Now $y$ is known and the wheel is wanted. What does the rule say about $r$ and $\theta$?
+++ Another hint
$dy = dx$ on this road.
+++ Ours
$dy = dr$ and $dx = r\,d\theta$. So $\frac{dr}{d\theta} = r$, and $r = r_0e^\theta$. The rim is the curve on which *the beetles* ran. There the distance from the centre and the way around it also changed equally fast. A wheel like that never closes. It grows as it rolls, and at the top of the road, where axle and road meet, it would have turned infinitely often.
:::

# The last digit
@ Where does the reading end?

We have seen that one can know a great deal without a formula. It is time to ask what one cannot know.

Look into the water clock, or into any barrel with a hole. If the walls are straight, the level follows the rule $h' = -k\sqrt h$ as long as there is water. Then it is empty and stays empty.

:::try empty
You find an empty barrel with a hole in the bottom. When did it run dry? What does the rule say?
+++ A hint
How does $\sqrt h$ change?
+++ Ours
The rate of $\sqrt h$ is $\frac{h'}{2\sqrt h} = -\frac k2$, so $\sqrt h$ sinks evenly to $0$. If the barrel ran dry at the time $T$, then $h = \left(\frac k2(T - t)\right)^2$ before, and $0$ afterwards. All these curves follow the rule, for each $T$, and at the moment when you look they are all at $0$. So the state "empty" has a single future and very many pasts. Nobody can tell when the last drop fell.
:::

This does not contradict what was said about the beetles and the lake. There the rate had to depend *smoothly* on the state. Here $\sqrt h$ is infinitely steep at $0$. Such a rule can have [several solutions through one point](A:ana.contract.false-unique). Turn the time round, and you get a rule that does not settle the future: a puddle of depth $0$ that may begin to rise at any moment.

The second end lies elsewhere. The rule may settle the future completely, and we can still not read it.

:::try digits
Return to the ridge of $x' = x^2 - t$. Suppose that you know the right beginning with an error of $10^{-k}$. Show that the error grows about like $10^{-k}\,e^{\frac43t^{3/2}}$ as long as it is small. Until which time do $10$ digits last? And $1000$?
+++ A hint
The distance of two solutions grows at the rate $z + x$ times itself. Near the ridge, how large is $z + x$?
+++ Ours
Near the ridge both are about $\sqrt t$, so the distance has about the rate $2\sqrt t$ times itself. This gives the factor $e^{\int_0^t2\sqrt s\,ds} = e^{\frac43t^{3/2}}$. The error has the size $1$ when $\frac43t^{3/2} = k\ln10$, so at
$$t = \left(\tfrac34k\ln10\right)^{2/3} .$$
For $k = 10$ this is about $6.7$, for $k = 1000$ about $144$. A hundred times as many digits give about twenty times as much time.
:::

Not all rules behave like this. The same rule makes the beginning worthless on the lower branch, where all solutions flow together and any beginning will do. Whether an error grows or dies depends on the place, and this too can be read from the rule: it is a matter of how the rate changes *from one state to the neighbouring one*.

How many numbers does it take until something really confusing can happen? With one number, and a rate that depends on it alone, nothing can even turn back. With two numbers a motion can go in circles. But the paths can't cross, since each state has one future. In the plane a closed path separates inside from outside, so a path that stays bounded is badly in the way of its own continuation. In the end it [has to settle, near points of rest or round a closed curve](A:ana.plane-flows.poincare-bendixson). With three numbers a path has room to pass over itself. In 1963 the meteorologist Edward Lorenz published three short rules for three numbers whose solutions wind round two places in turn, now three times here, now twice there, and never repeat themselves. That what he saw on his computer is really in the equations [was proved by Warwick Tucker](https://en.wikipedia.org/wiki/Lorenz_system) around the year 2000.

And there is an end even for the simplest question, whether a solution lives for ever. For $x^2 - t$ we could answer it with two fences. Daniel Graça, Jorge Buescu and Manuel Campagnolo have shown that no single procedure [can answer it for all systems](https://hdl.handle.net/10400.1/1016) whose rates are polynomials, with coefficients and beginnings that one can calculate. For each rule one has to find one's own fences.

# Your turn
@ Which number should one look at?

Four problems. In each the first question is not "what is the solution?" but "which quantity has a simple rule?".

:::try duck
**The duck and the fox.** A duck is in the middle of a round lake. On the shore runs a fox, four times as fast as the duck swims. The duck can take off from land, but not from the water. The fox can't swim. Can the duck get to the shore before the fox?
+++ A hint
If she swims straight to the shore, away from the fox: the lake has the radius $1$. She needs $1$, the fox $\frac\pi4$. That is not enough. What could she do first?
+++ Another hint
Look at the *angle* between the two, as seen from the centre. At which distances from the centre can the duck change her angle faster than the fox can change his?
+++ Ours
Let the duck have the speed $1$. On a circle of radius $\varrho$ she turns round the centre at the rate $\frac1\varrho$, the fox at the rate $4$. As long as $\varrho < \frac14$, she is quicker. So she swims on a circle with the radius $0.22$, say. The difference of their angles changes at the rate $\frac1{0.22} - 4 > 0.5$, whatever the fox does, until he is exactly on the opposite side. Now she swims straight away from him. She needs $1 - 0.22 = 0.78$, and he has to run half round, which takes $\frac\pi4 = 0.785$. She is just in time.
:::

:::piece duck
:::

*Choose the circle on which she swims.* Too small, and the way out is too long. Too large, and she can't get away from him. Only the circles with a radius between $1 - \frac\pi4 = 0.215$ and $0.25$ save her.

:::try flu
**The last sick person.** In a town a disease goes round. $s$ is the share of those who have not had it, $i$ the share of those who are ill. If the time is counted in durations of the illness, the rules are $s' = -Rsi$ and $i' = Rsi - i$, where $R$ says how many people one sick person infects at the beginning. Let $R = 2$, and let the disease begin with very few sick people. How many are ill at the worst moment? Does everybody get it?
+++ A hint
There is no formula for the two curves in the course of time. What did you do with the sharks?
+++ Another hint
Divide the rules: $\frac{di}{ds} = -1 + \frac1{Rs}$. So which expression stays the same?
+++ Ours
$i + s - \frac{\ln s}R$ never changes. At the start it is $1$, or nearly so. The number of sick people grows as long as $Rs > 1$. So the worst moment is at $s = \frac1R$, and then
$$i = 1 - \frac{1 + \ln R}R .$$
For $R = 2$ this is $0.153$: about one in seven is ill at the same time.

In the end $i = 0$, and what remains is $1 = s - \frac{\ln s}R$, that is $s = e^{-R(1-s)}$. For $R = 2$ the solution below $1$ is $s = 0.203$. A fifth of the town never gets the disease. It does not stop because there is nobody left to infect. It stops because a sick person no longer meets enough of them.
:::

:::try dog
**The faithful dog.** A river is $100$ metres wide. The master stands on one bank, the dog jumps into the water exactly opposite. It swims always straight towards its master, and it swims exactly as fast as the river flows. Where does it land?
+++ A hint
Two numbers: the distance $r$ from the dog to the master, and how far the dog has drifted down the river, $w$. How fast does each change?
+++ Another hint
Let $\varphi$ be the angle between the line from the master to the dog and the direction of the river. The river carries the dog away from the master at the rate $v\cos\varphi$.
+++ Ours
Swimming shortens $r$ at the rate $v$, and the river lengthens it at the rate $v\cos\varphi$. The river carries the dog downwards at the rate $v$, and swimming brings it back at the rate $v\cos\varphi$. So
$$r' = -v + v\cos\varphi , \qquad w' = v - v\cos\varphi .$$
The sum $r + w$ *does not change*. At the start it is $100 + 0$. When the dog is near the bank of its master, its distance from him is all along the bank, so $r = w$, and both are $50$. The dog comes to the bank $50$ metres below its master. Strictly speaking it comes nearer and nearer to this place and never quite arrives.
:::

:::try snowball
**The snowball.** A ball of snow lies in the sun. It melts at a rate in proportion to its surface and remains a ball. After one hour half of the snow is gone. When will it be all gone?
+++ A hint
Not after two hours. Which quantity shrinks *evenly*?
+++ Ours
If the volume loses $kS\,dt$, where $S$ is the surface, then a layer of the thickness $k\,dt$ is lost everywhere. So the *radius* shrinks at a constant rate. Half of the volume means $\left(\frac12\right)^{1/3} = 0.7937$ of the radius. In one hour $0.2063$ of the radius has gone. So the ball lasts $\frac1{0.2063} = 4.85$ hours. The second half takes nearly four times as long as the first.
:::

## Still open

**How many rings?** Take two rules with polynomials of second degree, such as those of the sharks: $x' = P(x,y)$, $y' = Q(x,y)$. A closed path may stand alone, so that all its neighbours wind towards it or away from it. How many such lonely rings can there be? This belongs to the [sixteenth of the problems](https://en.wikipedia.org/wiki/Hilbert%27s_sixteenth_problem) that David Hilbert put before the mathematicians in 1900. There are pairs of second degree with four rings. Nobody has found five, and nobody has shown that there can't be five. Even whether each degree has some number of rings that is never exceeded was open for a long time. In September 2026 OpenAI published [a proof that it has](https://github.com/openai/math/blob/main/CONTENTS.md). In December three experts on such systems wrote that it [remains to be independently verified](https://arxiv.org/abs/2612.15971). In the same paper they found rules of third degree with twenty-five rings. The record had been thirteen.

**The shape of a crowd of beetles.** Beetles that begin at random places anywhere in space, each hunting the next, are seen on the computer to straighten their tangled ring and to end as a nearly regular circle that shrinks to a point. Thomas Richardson showed in 2001 that with seven or more beetles the regular polygon is the only stable shape. He [conjectured](https://arxiv.org/abs/1602.03259) that with more and more beetles the chance of ending in this shape tends to certainty. We know of no proof.

:::answer 3
**How does one read the future from a rule for the rate?** Answer for the last time. Say what one should ask of a rule, in which order, and which questions it will not answer.
:::

:::ours
**Our answer.** Do not begin by looking for the solution. Look for a quantity whose rate is simple. For the beetles it was the side of the square, for the dog a sum, for the snowball the radius. If the rate is constant, the future is a straight line. If it is in proportion to what is there, equal steps multiply by equal factors.

If the rate depends on one number alone, look where it is $0$. Between these places everything moves in one direction, and the time it takes is an area. With two numbers, forget the time and look for an expression that does not change. The curves on which it is constant are the ways, and means over a round can often be had for nothing. If the rule itself changes with time, set up fences: curves that can be crossed in one direction only. They show what must come together, and they show that something must stay on the ridge between two fates, although nobody can name its last digit.

The same rules can be read backwards. One wishes for a future, and the rule draws the vessel, the road, the wheel. And things that have nothing to do with each other have the same shape if their rates have the same rule.

What the rule does not give is a formula, in most cases. Where the rate is not smooth, it may not even settle what happens. Where neighbouring states drift apart, it settles everything, and still each further stretch of the future has to be paid for with further digits of the present.
:::

:::found
- One number with a constant rate, in a crowd of beetles that nobody could follow
- The factor of a turn of rope, and the pillar that is pressed equally everywhere
- No turning back on a line, and time as an area: the lake that seems to rest before it empties
- Sharks and fish: the closed curves, the means that all rounds share, and why less fishing favoured the sharks
- The fence, the funnel, and the one solution on the ridge
- A clock, a road for a square wheel, and the chain that has the same rule
- The empty barrel and the price of a digit
:::
