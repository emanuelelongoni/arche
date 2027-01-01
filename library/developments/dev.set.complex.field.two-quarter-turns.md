---
id: dev.set.complex.field.two-quarter-turns
title: What is a number that turns the plane?
status: draft
commission: the reading "what-number-turns-plane" of the inquiry "quarter-turns" in docs/proposals/levels
mathematics: dev.set.complex.field.two-quarter-turns/mathematics.yaml
assumes: []
raised: 2027-01-01
mathematics-changed: yes
---

Multiply every number on the line by $-1$. What was on the right is now on the left: the line has been turned half round about $0$. Do it a second time, and everything is back in its place.

:::write guess line
Is there a number that does *half* of this, so that multiplying by it twice makes the half turn? Where would it be? Guess before you read on.
:::

On the line there is none. To multiply by it twice would be the same as to multiply by $-1$ once, so its square would be $-1$. But a positive number has a positive square, a negative number has a positive square too, and $0\cdot0=0$.

This is the end only for somebody who stays on the line.

## Off the line

Think of a number as an arrow that begins at $0$. The half turn takes the arrow $1$ to the arrow $-1$. Half of a half turn is a quarter turn. It takes the arrow $1$, let us say to the left, [straight up into the plane][^quarter].

[^quarter]: ![quarter]
  One quarter turn takes $1$ to a place that is not on the line. The second one takes it to $-1$.

So if numbers may be points of the plane, there is a good candidate. We call it $i$. It is the point one step above $0$, and to multiply by it shall mean: *turn by a quarter, to the left.*

Then $i\cdot i=-1$ is no riddle. It says that two quarter turns are a half turn.

:::pause
Where does the quarter turn to the left take the arrow $(x,y)$? Check that two of them give $(-x,-y)$.
+++
The arrow $(1,0)$ goes to $(0,1)$ and $(0,1)$ goes to $(-1,0)$. The arrow $(x,y)$ is $x$ steps along the first and $y$ steps along the second, and the whole picture is turned together. So $(x,y)$ goes to $(-y,x)$. Once more: $(-y,x)$ goes to $(-x,-y)$.
:::

## How to multiply points

Now we have real numbers on the line and one new number above it. If we want to add and multiply freely, then $3+2i$ has to be a number too. It is the point $(3,2)$. So every point of the plane is a number.

Adding is easy. One puts the arrows end to end, which means that one adds the coordinates. But what is the product of two points?

:::pause
The first idea is to treat both alike and multiply the coordinates as well: $(a,b)\cdot(c,d)=(ac,bd)$. Most laws of calculation hold, simply because they hold in each coordinate. What goes wrong?
+++
$(1,0)\cdot(0,1)=(0,0)$. Two numbers that are not zero have the product zero, so one can never divide by either of them. And nothing has been won: here the number one is $(1,1)$ and minus one is $(-1,-1)$, and this is not a square, since $-1$ is not a square in either coordinate.
:::

This is a respectable structure, and [it has its own uses](/read/dev.ring.crt.pair.which-remainders-occur). But it is not what we are looking for. We wanted a number that *does* something.

So let us ask what a number does. $3$ says to an arrow: "Become three times as long." $i$ says: "Turn by a quarter." Then $3+2i$ says both, and adds the results:

> Take three times the arrow, and add twice the turned arrow.

:::atom set.complex.numbers | Complex numbers
A *complex number* is a point $w=(a,b)$ of the plane, written $a+bi$. It is multiplied by an arrow $z$ like this:
$$w\cdot z=a\,z+b\,(\text{$z$ after a quarter turn to the left}).$$
In coordinates $(a+bi)(c+di)=(ac-bd)+(ad+bc)\,i$, and so $i\cdot i=-1$. One calls $a$ the *real part* and $b$ the *imaginary part* of $a+bi$. The numbers $a+0i$ are the real numbers. The set of all complex numbers is called $\mathbb C$.
:::

One picture holds all of this. On ordinary squared paper one step along is $1$, and one step up is $i$. Let $z$ not be $0$. Now draw squared paper on which one step along is $z$, and one step up is the turned $z$. On this paper $a+bi$ is an *address*: $a$ steps along and $b$ steps up. *The product $(a+bi)z$ is the point that has this address.* (For $z=0$ there is no paper, and every instruction gives $0$.)

:::figure recipe
The squared paper of an arrow $z$. Three steps along and two steps up lies $(3+2i)z$, whatever arrow other than $0$ one takes for $z$.
:::

Below is the paper of $2+i$. Each flag has one address on it. Drag the two numbers in the sentence sideways to change them. The third flag needs parts of a step, and trying is enough: how to calculate them is said under "Dividing".

::live set-complex/recipe

:::pause
Let $3+2i$ act on $1+i$, with a pencil and without the formula. Then let $1+i$ act on $3+2i$. Should one have expected the result?
+++
The arrow $1+i$ is $(1,1)$, and after a quarter turn it is $(-1,1)$. So the first result is $3(1,1)+2(-1,1)=(1,5)$, that is $1+5i$.

The other way round: $(3,2)$ and, turned, $(-2,3)$. Once the one and once the other gives $(1,5)$ again. Two papers, two ways, and the same point. This calls for a reason.
:::

::drills multiply

## Why the laws hold

Did we have a choice with the product? If the laws are to hold that everybody knows from the line, then $(a+bi)z$ must be $az+b(iz)$. And $iz$ was to be the quarter turn. So the product is forced. But this only says: if there is a good product, it is this one. Do the laws hold?

One can multiply out three brackets twice and compare eight terms with eight terms. This convinces, but it does not explain. Try it with instructions.

:::write laws proof | The brackets and the order
1. Why is $w(vz)=(wv)z$ for all complex numbers $w,v,z$?
2. Why is $wv=vw$? Multiplying is carrying out one instruction after another, and with instructions the order usually matters: first socks and then shoes.
+++ hint
$w$ says "$a$ times the arrow and $b$ times the turned arrow". From how many different movements are all these instructions made?
+++
1. Let $w=a+bi$ and $v=c+di$. First $v$ makes $cz+d\,iz$ from $z$, where $iz$ is the turned arrow.

   Now $w$ needs this new arrow after a quarter turn. One may turn its two pieces one by one: $cz$ becomes $c\,iz$. And $d\,iz$ becomes $-dz$, because $z$ has then made two quarter turns.

   So $w$ adds $a$ times $cz+d\,iz$ and $b$ times $c\,iz-dz$. Together this is
$$w(vz)=(ac-bd)\,z+(ad+bc)\,iz .$$
   This is one instruction again, and $ac-bd$ and $ad+bc$ are the coordinates of $wv$. So it is $(wv)z$.

2. The numbers $ac-bd$ and $ad+bc$ stay the same if $a,b$ change places with $c,d$. The reason lies one step deeper. All our instructions are made from one single movement, the quarter turn, and from real factors. A quarter turn does not mind whether it comes before or after another quarter turn. If mirrors were allowed as well, the order would matter at once.
:::

So the brackets do not matter because *carrying out instructions one after another needs no brackets*, and the order does not matter because everything comes from one turn. The laws for sums are clear, since one adds in each coordinate. That $w(z+z')=wz+wz'$ holds because the quarter turn turns a sum as a whole.

## Dividing

To divide $t$ by $w$ means to look for the number that leads from $w$ to $t$. It is the address of $t$ on the squared paper of $w$. If $w$ is not $0$, this paper covers the whole plane, and every point has exactly one address on it. *So one can divide by every number except $0$.* (For $0$ there is no paper. All its squares have shrunk to one point.)

How does one read the address without drawing? It is enough to know how one comes back to $1$. From $2+i$ the way back is $\frac25-\frac15i$, and this arrow points down as steeply as $2+i$ points up. So let us try [the mirror image][^mirror]. For $w=3+4i$ it is $\bar w=3-4i$. It lies as far below the line as $w$ lies above it, and
$$(3+4i)(3-4i)=9+16=25 .$$
Only a real number is left, and it is not $0$, so we can divide by it. So $\frac1{3+4i}=\frac{3-4i}{25}$.

[^mirror]: ![mirror]
  $w=3+4i$ and its mirror image $\bar w$. Both have the length $5$, and $w\bar w=25$.

In the same way $(a+bi)(a-bi)=a^2+b^2$ for every number $a+bi$. By the theorem of Pythagoras this is the square of the length of the arrow, and it is positive if the arrow is not $0$. One calls $\bar w$ the *conjugate* of $w$, and the length $|w|$ its *absolute value*, so that $w\bar w=|w|^2$.

:::atom set.complex.field | All laws but one
The laws by which one calculates with real numbers hold for complex numbers as well: in sums and in products the order and the brackets do not matter, products distribute over sums, $0$ and $1$ play their usual parts, and every number has a negative. And every number $w=a+bi$ other than $0$ has exactly one inverse, $\frac1w=\frac{a-bi}{a^2+b^2}$.

But there is no order that fits the calculation: one cannot call some complex numbers positive so that the rules for positive numbers hold.
:::

The second part is still to come. First, the mirror image gives us something else for nothing. The mirror image of a product is the product of the mirror images, because $ac-bd$ does not notice if $b$ and $d$ both change their sign, and $ad+bc$ changes its own. So we may put the factors in another order:
$$|zw|^2=zw\,\bar z\,\bar w=z\bar z\,w\bar w=|z|^2|w|^2 .$$

*The length of a product is the product of the lengths.* The squares on the paper of $z$ have sides of the length $|z|$, so this could be expected.

:::pause
Let $z=2+i$ and $w=3+2i$. What does the formula say about the numbers $5$, $13$ and $65$? And what does it say if you take $3-2i$ in place of $3+2i$?
+++
$|z|^2=4+1=5$ and $|w|^2=9+4=13$. The product is $4+7i$, so $5\cdot13=65=4^2+7^2$. With $3-2i$ the product is $8-i$, so $65=8^2+1^2$ as well. A product of two sums of two squares is again a sum of two squares, and the plane says of which. [Which whole numbers are sums of two squares?](/read/dev.geo.incidence.distance.root-sixty-five)
:::

:::atom set.complex.modulus | Lengths are multiplied
For all complex numbers $z$ and $w$ we have $\overline{z+w}=\bar z+\bar w$, $\overline{zw}=\bar z\,\bar w$, $z\bar z=|z|^2$ and
$$|zw|=|z|\,|w| .$$
Further $|z+w|\le|z|+|w|$, and equality holds exactly if one of the two is a multiple of the other by a real number $t\ge0$.
:::

So the lengths of two numbers decide the length of the product, but not the length of the sum: two arrows of length $1$ can have a sum of any length from $0$ to $2$. Every length $r$ from $0$ to $2$ occurs: take $\frac r2+i\sqrt{1-\frac{r^2}4}$ and its mirror image. A longer one never does, because a detour is not shorter than the straight way.

::drills divide

## What is lost

On the line one can compare. Which of $i$ and $1$ is the larger one? One could of course invent some order for the points of the plane, for example by the alphabet: first compare the real parts, and if they agree the imaginary parts. The question is whether an order can fit the calculation, as it does on the line.

What do we need? For each $z\ne0$ exactly one of $z$ and $-z$ is positive. Sums and products of positive numbers are positive.

:::write order proof | No order fits
Show that this cannot be done in the plane.
+++ hint
What do the two rules say about squares?
+++
Let $z\ne0$. One of $z$ and $-z$ is positive, and its product with itself is positive. But $(-z)(-z)=zz$. So every square of a number other than $0$ is positive. Now $1=1\cdot1$ and $-1=i\cdot i$ are both squares. So both would be positive, but only one of $1$ and $-1$ may be.
:::

*This is the price.* As soon as $-1$ is a square, no "greater" and "less" can obey these rules. So if an inequality is to fit the calculation, it must compare real numbers, for example the lengths of two complex numbers.

There is a second loss, less well known, and it has led many people astray.

:::pause
Where is the mistake?
$$-1=\sqrt{-1}\,\sqrt{-1}=\sqrt{(-1)(-1)}=\sqrt1=1$$
+++
At the second sign of equality. For $a,b\ge0$ the rule $\sqrt a\sqrt b=\sqrt{ab}$ holds, because one has agreed that $\sqrt a$ is the root that is not negative, and a product of two such numbers is not negative. This agreement speaks only of real numbers $a\ge0$. It says nothing about the roots of $-1$, and no agreement for all complex numbers can keep the rule. With $a=b=1$ the rule says $\sqrt1\sqrt1=\sqrt1$, and since $\sqrt1\sqrt1=1$, this forces $\sqrt1=1$. Then the calculation shows that $\sqrt{-1}$, whichever of its two values one takes, spoils the rule.
:::

:::atom set.complex.false-roots | Not true
It is not possible to choose one square root $\sqrt a$ for every complex number $a$ in such a way that $\sqrt a\sqrt b=\sqrt{ab}$ always holds.
:::

This is why we have not written $\sqrt{-1}$ until now. "The" root of $-1$ does not exist. There are two, for the quarter turn to the *right* does half of the half turn as well: $(-i)(-i)=-1$. There are no others. For $z^2=-1$ says $(z-i)(z+i)=0$, and since one can divide by every number other than $0$, one of the two factors is $0$.

And no equation that is made from real numbers, sums and products can tell the two apart. If it holds for $i$, it holds for $-i$ as well, because the mirror image respects sums and products, leaves the real numbers alone and exchanges the two. That $i$ is above the line and not below it is our choice.

:::recall guess
If you went one step up from $0$, or one step down, you were right. If you found only one of the two, you have met the reason why the sign $\sqrt{\phantom x}$ leads astray here.
:::

::drills lost

[It took a long time][^cardano] until people were content with these numbers. Here is what helped in the end: a number is not a thing that one has to find somewhere. It is enough to say how one calculates with it, and then to show that the laws hold. This is [how all numbers come into the world](/read/dev.set.numbers.pairs.minus-times-minus), the negative ones too. And what does the plane give in return for the lost order? [Angles.](/read/dev.set.complex.turn.three-squares)

[^cardano]: Cardano asked in 1545 for two parts of $10$ with the product $40$. He found $5+\sqrt{-15}$ and $5-\sqrt{-15}$, checked them, and called such arithmetic as subtle as it is useless. Wessel, a surveyor, described the numbers as arrows in 1797.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A complex number $a+bi$ is a point of the plane and an instruction: $a$ times the arrow, and $b$ times the arrow turned by a quarter.
- So for $z\ne0$ the product $wz$ is the point with the address $w$ on the squared paper of $z$, and to divide is to read an address.
- $i^2=-1$ says that two quarter turns are a half turn.
- The product is forced by the laws. The brackets do not matter since instructions are carried out one after another. The order does not matter since all of them are made from one turn.
- $w\bar w=|w|^2$. This is how one calculates a quotient, and it is why lengths are multiplied.
- No order fits the calculation, and one cannot choose square roots that respect products.
:::

## Problems

:::write cardano proof | Two parts of ten
1. Find two numbers with the sum $10$ and the product $40$.
2. Two complex numbers have a real sum and a real product. Must they be real? If not, how do they lie to each other?
3. Can two numbers with the sum $10$ and the product $40$ have different lengths?
+++ hint
In the second part write the numbers as $a+bi$ and $c+di$. When is the sum real? And then the product?
+++
1. Let the numbers be $5+z$ and $5-z$, which have the sum $10$. The product is $25-z^2$, so $z^2=-15$, and $z=\sqrt{15}\,i$ or $z=-\sqrt{15}\,i$. The two parts are $5+\sqrt{15}\,i$ and $5-\sqrt{15}\,i$.

2. No. If the sum is real, then $d=-b$. The product $(a+bi)(c-bi)=(ac+b^2)+(bc-ab)i$ is real exactly if $b=0$ or $a=c$. So either both numbers are real, or they are mirror images of each other.

3. If they were real, one of them would be at least $5$ and the other one $10$ minus this, and $(5+t)(5-t)=25-t^2$ is never $40$. So by the second part they are mirror images, and these have the same length. It is $\sqrt{40}$, as the product is $z\bar z$.
:::

:::write aubel proof | Squares on a crooked quadrilateral
[Draw any quadrilateral][^four] with the corners $a,b,c,d$, in this order, and put a square on each side, always on the right of somebody who walks from $a$ to $b$ to $c$ to $d$ and back to $a$. Let $p,q,r,s$ be the centres of the squares on $ab$, $bc$, $cd$ and $da$. Show that the line from $p$ to $r$ and the line from $q$ to $s$ are equally long and, if their length is not $0$, stand at a right angle.
+++ hint
From $a$ one comes to $p$ by half the side $b-a$ and then by the same arrow turned to the right. What does the quarter turn do to the arrow $r-p$?
+++
To turn to the right is to multiply by $-i$. So
$$p=a+\frac{b-a}2-i\,\frac{b-a}2=\frac{a+b}2-i\,\frac{b-a}2,$$
and in the same way for $q$, $r$ and $s$. Therefore
$$\begin{aligned}2(r-p)&=(c+d-a-b)-i\,(a+d-b-c),\\2(s-q)&=(a+d-b-c)-i\,(a+b-c-d).\end{aligned}$$
Multiply the first line by $i$. It becomes $i\,(c+d-a-b)+(a+d-b-c)$, and this is the second line. So $s-q=i\,(r-p)$: *the one arrow is the other one after a quarter turn.* The quadrilateral may be as crooked as you like, and it may even cross itself. (If $r=p$, then $s=q$ too, and both lines are points.) The theorem is called after van Aubel. [And if one goes on with the centres?](/read/dev.geo.triangle.rounds.crooked-quadrilateral)
:::

[^four]: ![four-squares]
  Four squares on the sides of a quadrilateral, and the two lines between opposite centres.
