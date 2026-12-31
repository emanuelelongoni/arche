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

On the line there is none. Twice this number would be once $-1$, so its square would be $-1$. But a positive number has a positive square, a negative number has a positive square too, and $0\cdot0=0$.

This looks like the end. It is the end only for somebody who stays on the line.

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

That is all.

:::atom set.complex.numbers | Complex numbers
A *complex number* is a point $w=(a,b)$ of the plane, written $a+bi$. It is multiplied by an arrow $z$ like this:
$$w\cdot z=a\,z+b\,(\text{$z$ after a quarter turn to the left}).$$
In coordinates $(a+bi)(c+di)=(ac-bd)+(ad+bc)\,i$, and so $i\cdot i=-1$. The numbers $a+0i$ are the real numbers. The set of all complex numbers is called $\mathbb C$.
:::

:::figure recipe
The number $3+2i$ acts on an arrow $z$. Three times $z$, then twice the turned $z$. The way ends at $(3+2i)z$, whatever arrow one takes for $z$.
:::

:::pause
Let $3+2i$ act on $1+i$, with a pencil and without the formula. Then let $1+i$ act on $3+2i$.
+++
The arrow $1+i$ is $(1,1)$, and after a quarter turn it is $(-1,1)$. So the first result is $3(1,1)+2(-1,1)=(1,5)$, that is $1+5i$.

The other way round: $(3,2)$ and, turned, $(-2,3)$. Once the one and once the other gives $(1,5)$ again. The two ways through the plane are quite different, and yet they end at the same point.
:::

::live set-complex/recipe

::drills multiply

## Why the laws hold

Did we have a choice? If the laws are to hold that everybody knows from the line, then $(a+bi)z$ must be $az+b(iz)$. And $iz$ was to be the quarter turn. So the product is forced. This does not yet say that the laws *do* hold. We have only used that they should.

The usual way to check them is to multiply out three brackets twice and to compare eight terms with eight terms. This convinces, but it does not explain. Try it with instructions.

:::write laws proof | The brackets and the order
1. Why is $w(vz)=(wv)z$ for all complex numbers $w,v,z$?
2. Why is $wv=vw$? Multiplying is carrying out one instruction after another, and with instructions the order usually matters: first socks and then shoes.
+++ hint
$w$ says "$a$ times the arrow and $b$ times the turned arrow". From how many different movements are all these instructions made?
+++
1. Let $w=a+bi$ and $v=c+di$. Write $J$ for the quarter turn. It takes a sum of arrows to the sum of the turned arrows, and a multiple to the same multiple. Carry out $v$ and then $w$ on an arrow $z$:
$$\begin{aligned}w(vz)&=a(cz+dJz)+bJ(cz+dJz)\\&=acz+adJz+bcJz+bdJJz\\&=(ac-bd)z+(ad+bc)Jz .\end{aligned}$$
In the last line $JJz=-z$ was used. What stands there is one instruction again, with the numbers $ac-bd$ and $ad+bc$. These are the coordinates of $wv$. So it is $(wv)z$.

2. The numbers $ac-bd$ and $ad+bc$ stay the same if $a,b$ change places with $c,d$. The reason lies one step deeper. All our instructions are made from one single movement, the quarter turn, and from real factors. A quarter turn does not mind whether it comes before or after another quarter turn. If mirrors were allowed as well, the order would matter at once.
:::

So the brackets do not matter because *carrying out instructions one after another needs no brackets*, and the order does not matter because everything comes from one turn. The laws for sums are clear, since one adds in each coordinate. That $w(z+z')=wz+wz'$ holds because $J$ turns a sum as a whole.

## Dividing

To divide by $w$ means to undo what $w$ did. Suppose that $w=3+4i$. Which number leads back to $1$?

[The mirror image helps.][^mirror] Take $\bar w=3-4i$, which lies as far below the line as $w$ lies above it. Then
$$(3+4i)(3-4i)=9+16=25 .$$
Only a real number is left, and by real numbers we can divide. So $\frac1{3+4i}=\frac{3-4i}{25}$.

[^mirror]: ![mirror]
  $w=3+4i$ and its mirror image $\bar w$. Both have the length $5$, and $w\bar w=25$.

In the same way $(a+bi)(a-bi)=a^2+b^2$ for every number $a+bi$. This is positive if $a$ and $b$ are not both $0$. By the theorem of Pythagoras it is the square of the length of the arrow. One calls $\bar w$ the *conjugate* of $w$, and the length $|w|$ its *absolute value*, so that $w\bar w=|w|^2$.

:::atom set.complex.field | All laws but one
All the laws for adding and multiplying real numbers hold for complex numbers as well, and every number $w=a+bi$ other than $0$ has exactly one inverse, $\frac1w=\frac{a-bi}{a^2+b^2}$.

But there is no order that fits the calculation: one cannot call some complex numbers positive so that the rules for positive numbers hold.
:::

The second part is still to come. First a gift. The mirror image of a product is the product of the mirror images, because $ac-bd$ does not notice if $b$ and $d$ both change their sign, and $ad+bc$ changes its own. So we may put the factors in another order:
$$|zw|^2=zw\,\bar z\,\bar w=z\bar z\,w\bar w=|z|^2|w|^2 .$$

*The length of a product is the product of the lengths.*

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

The last line is about a triangle with the sides $z$, $w$ and $z+w$: a detour is not shorter than the straight way. One can calculate this too. In $|z+w|^2=|z|^2+z\bar w+\bar zw+|w|^2$ the two numbers in the middle are mirror images of each other. Their sum is twice the real part of $z\bar w$, and no real part is larger than the length, which is $|z||w|$ here. So $|z+w|^2\le(|z|+|w|)^2$. If there is equality, $z\bar w$ lies on the positive half of the line or is $0$, and then $z$ and $w$ do not point in different directions.

::drills divide

## What is lost

On the line one can compare. Which of $i$ and $1$ is the larger one? One could of course invent some order for the points of the plane, for example by the alphabet: first compare the real parts, and if they agree the imaginary parts. The question is if an order can fit the calculation, as it does on the line.

What do we need? For each $z\ne0$ exactly one of $z$ and $-z$ is positive. Sums and products of positive numbers are positive.

:::write order proof | No order fits
Show that this cannot be done in the plane.
+++ hint
What do the two rules say about squares?
+++
Let $z\ne0$. One of $z$ and $-z$ is positive, and its product with itself is positive. But $(-z)(-z)=zz$. So every square of a number other than $0$ is positive. Now $1=1\cdot1$ and $-1=i\cdot i$ are both squares. So both would be positive, but only one of $1$ and $-1$ may be.
:::

*This is the price.* As soon as $-1$ is a square, "greater" and "less" are gone. An inequality between complex numbers therefore always speaks of something real, for example of their lengths.

There is a second loss, less well known, and it has led many people astray.

:::pause
Where is the mistake?
$$-1=\sqrt{-1}\,\sqrt{-1}=\sqrt{(-1)(-1)}=\sqrt1=1$$
+++
At the second sign of equality. For $a,b\ge0$ the rule $\sqrt a\sqrt b=\sqrt{ab}$ holds, because one has agreed that $\sqrt a$ is the root that is not negative, and a product of two such numbers is not negative. In the plane nothing is negative or positive, so this agreement is lost. And no other one can take its place: the calculation shows that $\sqrt{-1}$, whichever of its two values one takes, spoils the rule.
:::

:::atom set.complex.false-roots | Not true
It is not possible to choose one square root $\sqrt a$ for every complex number $a$ in such a way that $\sqrt a\sqrt b=\sqrt{ab}$ always holds.
:::

This is why we have not written $\sqrt{-1}$ until now. "The" root of $-1$ does not exist. There are two.

:::recall guess
The number that does half of the half turn is $i$, one step above $0$. But the quarter turn to the *right* does it as well: $(-i)(-i)=-1$. There are no others. For $z^2=-1$ says $(z-i)(z+i)=0$, and since one can divide by every number other than $0$, one of the two factors is $0$. No calculation can tell the two apart, because the mirror image respects sums and products and exchanges them. That $i$ is above the line and not below it is our choice.
:::

::drills lost

[It took a long time][^cardano] until people were content with these numbers. Here is what helped in the end: a number is not a thing that one has to find somewhere. It is enough to say how one calculates with it, and then to show that the laws hold. This is [how all numbers come into the world](/read/dev.set.numbers.pairs.minus-times-minus), the negative ones too. And what does the plane give in return for the lost order? [Angles.](/read/dev.set.complex.turn.three-squares)

[^cardano]: Cardano asked in 1545 for two parts of $10$ with the product $40$. He found $5+\sqrt{-15}$ and $5-\sqrt{-15}$, checked them, and called such arithmetic as subtle as it is useless. Wessel, a surveyor, described the numbers as arrows in 1797.

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A complex number $a+bi$ is a point of the plane and an instruction: $a$ times the arrow, and $b$ times the arrow turned by a quarter.
- $i^2=-1$ says that two quarter turns are a half turn.
- The product is forced by the laws. The brackets do not matter since instructions are carried out one after another. The order does not matter since all of them are made from one turn.
- $w\bar w=|w|^2$. This is how one divides, and it is why lengths are multiplied.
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

:::write four proof | The parallelogram and its diagonals
Show that $|z+w|^2+|z-w|^2=2|z|^2+2|w|^2$ for all complex numbers $z$ and $w$. Say it in words for a parallelogram. Which parallelograms have two diagonals of the same length?
+++ hint
$|z+w|^2=(z+w)(\bar z+\bar w)$.
+++
$$\begin{aligned}|z+w|^2&=|z|^2+z\bar w+\bar zw+|w|^2,\\|z-w|^2&=|z|^2-z\bar w-\bar zw+|w|^2 .\end{aligned}$$
Add the two lines. In a parallelogram the squares of the two diagonals have the same sum as the squares of the four sides.

The diagonals are equally long exactly if $z\bar w+\bar zw=0$. This is twice the real part of $z\bar w$, so $z\bar w=ti$ with a real $t$. If $w\ne0$, multiply by $w$ and divide by $|w|^2$: $z$ is a real multiple of $iw$. So $z$ is perpendicular to $w$, and *the parallelogram is a rectangle.*
:::
