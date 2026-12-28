title: One is left over
question: When does a number prove that a thing is there?
design: fixed-points
needs: remainders, how to follow a proof; limits in the third chapter
colour: #1c4fd6
form: chapters

# Partners
@ What does an odd number know?

Most proofs that something exists show it to you. Some do not. They count something else, find a number, and say: so it must be there.

We begin with almost nothing.

:::piece pairs
:::

Thirteen points cannot be put into pairs without leaving one over. Of course not, thirteen is odd. But look at what you were *not* told. Suppose somebody else joins the points, in a closed room, by a rule that you do not know. They come out and say only that nobody has two partners. You still know that some point is alone. You do not know which one. You could not point at it. You have a proof that it is there.

That is the whole idea. It is almost nothing, and it reaches very far.

:::answer 0
A first answer, however rough. **When does a number prove that a thing is there?**
:::

## The rule in the closed room

Let us say exactly what was used. There is a finite set $X$. There is a rule $s$ that sends each $x$ in $X$ to an $s(x)$ in $X$, and using it twice brings you back: $s(s(x)) = x$. Such a rule is called an *involution*. If $s(x) = y$ and $y$ is not $x$, then $s(y) = x$, so $x$ and $y$ are partners, and neither has another partner. If $s(x) = x$, then $x$ is *alone*.

:::law The law of pairs
Let $s$ be an involution of a finite set $X$. Then the number of elements of $X$ and the number of those that are alone are both even or both odd.
:::

*Proof.* The elements that are not alone fall into pairs $\{x, s(x)\}$. No two pairs share an element. So the elements that are not alone are even in number, and taking away an even number does not change whether a number is even. $\square$

It takes three lines, and it can be read in more than one direction.

:::try directions
The law compares two numbers. If you know something about one of them, you learn something about the other. What are the different ways to use it? Try to find three.
+++ A hint
In the closed room you knew the size of $X$. What if you know who is alone, and not how large $X$ is? And what if you know *one* of those who are alone?
+++ Ours
1. *The size is odd.* Then somebody is alone. This proves that a thing is there.
2. *The size is even, and you know one who is alone.* Then there is another one. This proves that a second thing is there, from the first.
3. *You know all who are alone.* Then you know whether $X$ is odd or even, without counting it.

There is a fourth case, and it is worth as much as the others. *The size is even, and you know nobody who is alone.* Then you have learned nothing. The number $0$ is even too.
:::

## Three small uses

**Divisors.** How many divisors has $360$? And is that number even? We count the positive divisors of positive whole numbers. One can list them. But a divisor $d$ of $n$ has a natural partner, the number $\frac nd$, and the partner of $\frac nd$ is $d$ again. Who is alone? A divisor with $d = \frac nd$, that is, $d^2 = n$. So *a positive whole number has an odd number of divisors exactly when it is a square*. This is the third way: we knew who is alone, and learned about the size.

**Hands.** Nine people meet, and some of them shake hands.

:::try hands
Can it be that each of the nine has shaken exactly three hands? Look for a set and an involution on it.
+++ A hint
Neither the people nor the handshakes are the right set. In a handshake there are two hands.
+++ Ours
Let $X$ be the set of all pairs $(\text{person}, \text{handshake})$ in which the person takes part in the handshake. The partner of (Ann, her handshake with Bo) is (Bo, the same handshake). Nobody is alone, so $X$ is even. But if each of nine people had shaken three hands, $X$ would have $27$ elements. So it cannot be.

The same argument gives more. Whatever happened at the meeting, *the number of people who shook an odd number of hands is even*. For the size of $X$ is the sum over all people of the hands they shook, and a sum is even only if it has an even number of odd terms. The sentence will come back where nobody shakes hands.
:::

**The whole numbers.** Send $n$ to $-n$. Only $0$ is alone. Now send $n$ to $1 - n$ instead. This is an involution too, and nobody is alone, because $n = 1 - n$ has no solution in whole numbers. So is the set of whole numbers odd, or even? The question has no answer. The law needs a finite set, and here one sees that it does.

## A number whose square is $-1$

Now something that is not obvious at all. Take a prime $p$, other than $2$, and calculate with the remainders on division by $p$. For $p = 13$ we have $5 \cdot 5 = 25 = 26 - 1$, so $5^2 = -1$. In the remainders of $13$ there is a number whose square is $-1$. For $p = 7$ the squares are $1, 4, 2, 2, 4, 1$, and none of them is $6 = -1$.

Here is what a search gives:

- There is a square root of $-1$ for $p = 5, 13, 17, 29, 37, 41$.
- There is none for $p = 3, 7, 11, 19, 23, 31$.

You probably see the pattern. The primes in the first row leave $1$ on division by $4$, and those in the second row leave $3$. We want to *prove* it, for all primes at once. For a prime with four hundred digits nobody will search.

We may use one fact about remainders of a prime: *each remainder $x$ except $0$ has exactly one inverse*, a remainder $\frac1x$ with $x \cdot \frac1x = 1$. So a product is $0$ only if one of its factors is.

:::read R:dev.nt.division.linear-congruence.what-remainders-keep | What do remainders keep?
Open it if you have not calculated with remainders before, or want to see why there is an inverse.
:::

A square root of $-1$ is an $x$ with $x = -\frac1x$. That is an invitation. Let $X$ be the remainders other than $0$, and send $x$ to $-\frac1x$. Doing it twice brings $x$ back. Those who are alone are precisely the square roots of $-1$. And the size of $X$ is $p - 1$.

:::try minusone
Now apply the law. What do you learn?
+++ Ours
Nothing. The size $p - 1$ is even for *every* prime $p$ except $2$. For $p = 13$ it is $12$, for $p = 7$ it is $6$, and the law cannot see a difference between them. We are in the fourth case.
:::

The difference between $12$ and $6$ is that $12$ can be halved twice. So one should halve once before pairing. Do not take the remainders themselves. Take the sets $\{x, -x\}$. They have two elements each, because $x = -x$ would mean $2x = 0$. So there are $\frac{p-1}2$ of them. For $p = 13$ that is $6$, and for $p = 7$ it is $3$. Now they are different.

:::try halves
Send $\{x, -x\}$ to $\{\frac1x, -\frac1x\}$. Who is alone? Use the law to settle for which primes $-1$ is a square.
+++ A hint
A set $\{x, -x\}$ is alone if $\frac1x$ is $x$ or if $\frac1x$ is $-x$. What does each of these say about $x^2$?
+++ Another hint
One set is always alone. Which? How many can there be with $x^2 = 1$, and how many with $x^2 = -1$? Remember that $x^2 = y^2$ means $(x - y)(x + y) = 0$.
+++ Ours
The set $\{x, -x\}$ is alone if $x^2 = 1$ or $x^2 = -1$. If $x^2 = y^2$, then $(x-y)(x+y) = 0$, so $y$ is $x$ or $-x$. So at most one set has $x^2 = 1$, and that is $\{1, -1\}$. And at most one has $x^2 = -1$.

So one or two sets are alone. There are two exactly when $-1$ is a square. By the law, the number of all sets, $\frac{p-1}2$, is then even, and otherwise it is odd. And $\frac{p-1}2$ is even exactly when $p$ leaves $1$ on division by $4$.
:::

:::law When $-1$ is a square
Let $p$ be a prime other than $2$. Among the remainders of $p$ there is one whose square is $-1$ exactly when $p$ leaves $1$ on division by $4$.
:::

Notice which of the ways was used. The set $\{1, -1\}$ is always alone. If the size is even, there must be another one, and that other one is what we were looking for.

And notice what went wrong on the first attempt. The involution was the natural one, and it was useless, because the number it was applied to was always even. *The set has to be chosen so that its size says something.* From now on this is the real work.

# Windmills
@ Which primes are the sum of two squares?

Here are some primes that are the sum of two squares:
$$5 = 1 + 4,\quad 13 = 4 + 9,\quad 17 = 1 + 16,\quad 29 = 4 + 25,\quad 41 = 16 + 25 .$$

With $3$, $7$, $11$, $19$ and $23$ it cannot be done, and the reason is short. The square of an even number leaves $0$ on division by $4$, and the square of an odd number leaves $1$. So a sum of two squares leaves $0$, $1$ or $2$, and never $3$.

That excludes every prime that leaves $3$. It says nothing in favour of the others. And yet, as far as one searches, *every* prime that leaves $1$ on division by $4$ is a sum of two squares. Even $1000033$ is one of them, and it is $408^2 + 913^2$. Pierre de Fermat claimed it in a letter to Marin Mersenne, in the seventeenth century. The first proof we know of is Leonhard Euler's, a hundred years later. In 1990 Don Zagier published a proof in a single sentence. It shortens a proof by Roger Heath-Brown, and it is the law of pairs, used twice.

The sentence is famous for being impossible to guess. We shall take it slowly, and with a picture that Alexander Spivak found later, so that you can guess it after all.

## A larger set

We want $p = x^2 + (\text{something})^2$. One of the two numbers has to be even, because $p$ is odd. So we look for whole numbers with
$$p = x^2 + 4y^2 .$$

That is a hard question, because we do not know how to make such numbers. So let us ask for less. Allow the two factors in $y \cdot y$ to be different:
$$p = x^2 + 4yz, \qquad x, y, z \text{ positive whole numbers.}$$

This is easy to solve. Take an odd number $x$ with $x^2 < p$. Then $p - x^2$ is divisible by $4$, and we may split $\frac{p - x^2}4$ into two factors in any way we like.

:::try triples
Find all triples $(x, y, z)$ for $p = 29$. How many are there? Is there one with $y = z$?
+++ Ours
For $x = 1$ we need $yz = 7$, for $x = 3$ we need $yz = 5$, and for $x = 5$ we need $yz = 1$. This gives $(1,1,7)$, $(1,7,1)$, $(3,1,5)$, $(3,5,1)$ and $(5,1,1)$. There are five of them. The last has $y = z$, and it says $29 = 5^2 + 2^2$.
:::

Now you can see the plan. Let $X$ be the set of all these triples. It is finite, as none of the numbers can be larger than $p$. On $X$ there is an obvious involution:
$$\text{swap}: \quad (x, y, z) \mapsto (x, z, y).$$
Those who are alone have $y = z$, and that is what we want. *So all we have to show is that the number of triples is odd.* For $p = 29$ it is $5$.

But how can one show that a number is odd if one does not know it? By the law of pairs, in the other direction. We need a *second* involution on the same set, one for which we can say who is alone, and it should be exactly one.

:::try second
Before we look for it, be clear about what is needed. Why would a second involution help, and why is "swap" itself no use for this?
+++ Ours
If a second involution leaves exactly one triple alone, then the size of $X$ is odd. Then the first involution, swap, must leave somebody alone as well, and we have our two squares. The two involutions need not have anything to do with each other. Only the size of the set passes from one to the other. We cannot use swap to find the size, because we do not know who is alone under it. That is the question.
:::

## The picture

A triple is three numbers, and one can stare at three numbers for a long time. So draw it. Draw a square with side $x$, and lay four rectangles around it, each with the sides $y$ and $z$, so that they go round like the sails of a windmill. The area is $x^2 + 4yz$, so each triple is a windmill of area $p$.

:::piece windmill
:::

*Go through the windmills of a few primes, and look at the outline.* Swapping $y$ and $z$ can change it. Is there something that one can do to a windmill that does not change its outline?

:::try outline
Rub out the lines inside, so that only the outline is left. How much of the windmill can you recover from it?
+++ A hint
Look at the four inner corners of the outline, those where the shape has a notch. At each of them two edges end. Each of the two edges could be continued into the shape.
+++ Ours
The outline can be cut into a square and four sails in *two* ways, though for some windmills the two are the same. At each notch two edges of the outline meet, and one can lengthen either the one or the other. By lengthening one of them at all four notches, one gets the windmill that one had. By lengthening the other ones, one gets another square with the same centre and four other sails. The outline is the same, so the area is still $p$. (Sometimes the new sails go round in the other direction. The three numbers do not notice that.)

And if one does it again, one is back at the first way. *Recutting is an involution.*
:::

That is the second involution. It takes one windmill to the other windmill with the same outline. Who is alone? Those for which both ways of cutting are the same.

:::try alone
Play with the button "Recut" until you find windmills that it does not change. What do they look like? For which triples does it happen, if $p$ is a prime?
+++ A hint
What is special about the picture when the two edges that meet at a notch, lengthened, give the same square?
+++ Ours
It happens when the sails are exactly as wide as the square, $x = y$. Then the outline is a cross. The area is $x^2 + 4xz = x(x + 4z)$. A prime is a product of two positive whole numbers in one way only, and $x$ is the smaller factor, so $x = 1$ and $1 + 4z = p$. So exactly one windmill is alone, the thin cross $(1, 1, \frac{p-1}4)$. And it exists because $p$ leaves $1$ on division by $4$.
:::

So there is an odd number of windmills. So somebody is alone under "swap". So $p = x^2 + 4y^2$. That is the proof.

## The proof without the picture

A picture can deceive, and here there are different cases: the sails may be narrower than the square, or a little wider, or much wider. So let us write down what recutting does to the numbers, and check it. Each notch lies on the line of one side of the old square. Measure along this line, from the middle of the side to the notch. That is half the side of the new square. One finds:
$$\text{recut}: \quad (x, y, z) \mapsto \begin{cases} (x + 2z,\; z,\; y - x - z) & \text{if } x < y - z,\\ (2y - x,\; y,\; x - y + z) & \text{if } y - z < x < 2y,\\ (x - 2y,\; x - y + z,\; y) & \text{if } x > 2y. \end{cases}$$

This is Zagier's formula, which looks as if it had fallen from the sky. You have seen where it comes from. The first case is the one with long sails, and there the new square is larger. The third is the one with narrow sails, and there it is smaller.

There are four things to check, and each is a line of school algebra.

1. *Every triple is in one of the cases.* If $x = 2y$, then $p = 4y^2 + 4yz$ would be divisible by $4$. If $x = y - z$, then $p = (y-z)^2 + 4yz = (y + z)^2$ would be a square. Neither can happen for a prime $p$ that leaves $1$ on division by $4$.
2. *The new numbers are positive, and give the same $p$.* Positive they are by the condition in each case. In the first case, for example, $(x + 2z)^2 + 4z(y - x - z) = x^2 + 4xz + 4z^2 + 4yz - 4xz - 4z^2 = x^2 + 4yz$. The other two are the same kind of sum.
3. *Doing it twice brings one back.* A triple from the first case goes to one with $x' = x + 2z > 2z = 2y'$, so to the third case. There $(x' - 2y',\, x' - y' + z',\, y') = (x,\; x + 2z - z + y - x - z,\; z) = (x, y, z)$. In the same way the third case goes to the first and back. The second case goes to the second: $y' - z' = 2y - x - z$ is smaller than $x' = 2y - x$, and that is smaller than $2y' = 2y$. Then $2y - (2y - x) = x$, and the rest comes back as well.
4. *Exactly one is alone.* The first and the third case are exchanged, so nobody there is alone. In the second case alone means $2y - x = x$, so $x = y$, and we have seen that this is $(1, 1, \frac{p-1}4)$.

:::law Two squares
A prime that leaves $1$ on division by $4$ is the sum of two squares.
:::

The number of windmills is never found. It is only shown to be odd, and nobody needs more.

## The number leads the way

So far this is a proof that shows nothing. It says that a prime of a hundred digits is a sum of two squares, if it leaves $1$ on division by $4$, and it seems to give no idea of which. But the two involutions together do more than that.

*Start at the thin cross, and take turns: swap, recut, swap, recut.* Press "Walk" to see it done.

:::try walk
Do it by hand for $p = 13$, beginning with $(1, 1, 3)$. Where does it stop? Then explain why, for every such prime, this walk must stop at a windmill with $y = z$.
+++ A hint
Think of each windmill as a room. From each room there are two doors, one is "swap" and one is "recut". Behind each door is another room, except where a windmill is alone. There the door leads nowhere. How many rooms have fewer than two doors that work?
+++ Ours
For $13$: from $(1,1,3)$ swap leads to $(1,3,1)$. Here $1 < 3 - 1$, so the first case applies, and recut leads to $(3, 1, 1)$. Now swap changes nothing. We have arrived, and $13 = 3^2 + 4 \cdot 1^2$.

In general: go through the rooms, and never go back through the door you have come in by. You cannot come to a room for the second time. For take the first room that you come to again. If it is not the thin cross, it would need three doors, two for the first visit and another for coming back. If it is the thin cross, it would need two working doors, and it has only one. There are finitely many rooms, so the walk must end. It ends in a room with only one working door. The thin cross is the only one where recut does not work. So it is one where swap does not work, and there $y = z$. (For $5$ there is only one windmill, and one has arrived before the first step.)
:::

So the proof contains a method after all. The method may be slow. For $41$ the walk passes all eleven windmills, and for a large prime there are very many. (Does it always pass all of them? Let the windmills walk for $229$.) But one follows a corridor and never has to search. The thought "a corridor with two ends" is stronger than the law of pairs, and it deserves to be looked at by itself.

## Take the prime away

:::try notprime
Where did we use that $p$ is a prime? Look at $21$, $45$ and $65$, which all leave $1$ on division by $4$ and are not squares. How many windmills are alone under recut? What does the law say about each of these numbers?
+++ A hint
Alone means $n = x(x + 4z)$. In how many ways can one write $21$ as a product of two different factors? Does the larger one always differ from the smaller one by a multiple of $4$?
+++ Ours
In step 1 we needed only that $n$ leaves $1$ on division by $4$ and is not a square. In step 4 we used that $p$ has only one factorisation. For any such positive $n$, write $n = ab$ with whole numbers $0 < a < b$. Both are odd, and as $ab$ leaves $1$, both leave the same on division by $4$. So $b = a + 4z$, and each factorisation gives a windmill that is alone. Their number is half the number of divisors of $n$.

- $21 = 1 \cdot 21 = 3 \cdot 7$: two are alone, so the number of windmills is even, and the law says nothing. In fact $21$ is not a sum of two squares.
- $45 = 1 \cdot 45 = 3 \cdot 15 = 5 \cdot 9$: three are alone, an odd number. So $45$ *is* a sum of two squares: $36 + 9$.
- $65 = 1 \cdot 65 = 5 \cdot 13$: two are alone, and the law says nothing. But $65 = 64 + 1 = 49 + 16$, and even in two ways.

So: *if a positive whole number $n$ leaves $1$ on division by $4$, is not a square, and half the number of its divisors is odd, then $n$ is a sum of two squares.* The proof is the same. And if the half is even, both things can happen.
:::

This last point deserves a moment. For $21$ and for $65$ the count gives the same answer, "even". One of them is a sum of two squares and the other is not. An even number does not say that nothing is there. It says nothing.

Which numbers are sums of two squares, and in how many ways, is a question with a full answer. It is found by admitting a number $i$ with $i^2 = -1$ and asking which primes then stop being primes. The square root of $-1$ that the pairs gave us is the first step there.

:::read R:dev.nt.whole.gaussian-table.when-i-is-admitted | When $i$ is admitted
The other road to the same theorem. It is longer, and it explains more: there you see all the ways to write a number as two squares, and why there are that many.
:::

:::answer 1
You have now seen a number prove that two squares exist. **When does a number prove that a thing is there?** What would you say now? What had to be chosen, and what had to be proved?
:::

# Corridors
@ Can a remainder say something about things that are not finite?

From windmill to windmill you walked as if from room to room, and the walk had to end where you wanted. Let us take the rooms seriously.

Imagine a house with finitely many rooms, in which every room has at most two doors. Some doors lead to another room and some lead outside. Go in from outside, and always leave a room by the door through which you did not come. You cannot walk in a circle, for the reason you found with the windmills, and there are only finitely many rooms. So one of two things happens. You come out of the house again by another door, or you end in a room that has only one door.

:::try house
A house has seven doors to the outside, and no room has more than two doors. What can you say?
+++ Ours
There is a room with exactly one door. Each walk that begins outside ends outside or in such a room. The walks that end outside pair the outer doors with each other. Seven is odd, so some outer door is not paired, and the walk from it ends in a room with one door.

More exactly, *the number of rooms with one door is odd whenever the number of outer doors is*. For let every room count its doors, and add up. An inner door is counted twice, from its two sides, and an outer door once. So the sum is odd. The rooms with two doors or none add an even number to it, so the rooms with one door are odd in number.
:::

It is a law of pairs with a map in the hand. The number says that the room exists, and the corridor leads to it.

## Three labels

Now for a house. Take a large triangle and cut it into finitely many small ones, so that they meet edge to edge. Label the corners of the large triangle $1$, $2$ and $3$. Give each other corner of a small triangle one of the labels $1$, $2$ and $3$ too, with a rule for the border only:

- On the side between the corners $1$ and $2$ there are only the labels $1$ and $2$. On the side between $2$ and $3$ only $2$ and $3$, and on the third side only $1$ and $3$.
- Inside the large triangle, each of the three labels is allowed.

:::piece sperner
:::

*Try to label the points so that no small triangle has all three labels.* Inside you may choose freely among the three labels.

:::try sperner
You will not succeed. Show that some small triangle has all three labels. Make a house out of the picture: the small triangles are the rooms. Which edges should be doors?
+++ A hint
Say that an edge is a door if its ends have the labels $1$ and $2$. How many doors has a small triangle with the labels $1, 2, 3$? With $1, 1, 2$? With $1, 3, 3$?
+++ Another hint
Now count the outer doors. On which side of the large triangle can they be? Walk along that side from the corner $1$ to the corner $2$. How often does the label change?
+++ Ours
A small triangle with the labels $1,2,3$ has one door. One with $1,1,2$ or $1,2,2$ has two doors. Any other has no edge with $1$ and $2$ at its ends, so it has none. So no room has more than two doors, and a room with exactly one door is what we want.

Doors to the outside can lie only on the side between $1$ and $2$, because on each of the others one of these labels is missing. Along that side one starts at $1$ and ends at $2$. So the label changes an odd number of times. So the number of outer doors is odd, and then the number of rooms with one door is odd too.
:::

:::law Sperner's lemma
However one labels the points by these rules, the number of small triangles with all three labels is odd. So there is at least one.
:::

Emanuel Sperner proved it in 1928. He wanted something else with it, a statement about dimension. That it also proves the next theorem was noticed later.

## A point that does not move

Lay a triangular sheet of rubber on a table and draw its outline. Pick it up, crumple it, fold it, stretch it, without tearing, and put it down anywhere *within the outline*. Then look at it from directly above. Some point of the sheet is seen exactly where it was before. (It may have been lifted from the table. We follow only its place in the picture from above.)

:::law Brouwer's fixed point theorem, for a triangle
Let $D$ be a triangle, with its inside and its border. Let $f$ be a continuous map from $D$ to $D$. Then there is a point $a$ in $D$ with $f(a) = a$.
:::

What could a parity have to do with that? There are infinitely many points here, and we saw with the whole numbers that the law of pairs fails for infinite sets. But we may use it for finite pictures, one after the other, and let them become finer.

First we need a label for each point, one that knows about $f$. Describe a point $a$ of the triangle by three numbers $a_1, a_2, a_3$. Let $a_1$ be its perpendicular distance from the line through the other two corners, divided by the distance of the first corner from this line. So $a_1$ is $1$ at the first corner and $0$ on the opposite side. In the same way $a_2$ and $a_3$ belong to the other two corners.

The three numbers are never negative, and they change continuously with $a$. Their sum is $1$: join $a$ to the three corners, and the triangle falls into three parts, whose shares of the area are $a_1$, $a_2$ and $a_3$. And they determine the point. For $a_1$ says on which parallel to one side it lies, $a_2$ does the same for another side, and two such lines meet only once. Now compare $a$ with $b = f(a)$.

:::try label
If $f(a) \ne a$, then for at least one $i$ the number has become smaller: $a_i > b_i$. Why? Give $a$ the smallest such $i$ as its label. Check that the rules for the border hold.
+++ Ours
The three numbers have the sum $1$ before and after. If none became smaller, then none could have become larger, so all three stayed the same, and $a = b$.

At the first corner $a = (1, 0, 0)$. Here $a_2$ and $a_3$ are $0$ and cannot become smaller, so the label is $1$. The other corners are similar. On the side between the corners $1$ and $2$ we have $a_3 = 0$, which cannot become smaller. So the label is $1$ or $2$. The same holds for the other sides. These are precisely Sperner's rules.
:::

The label says in which direction $f$ pushes the point: *closer to the line through the two corners other than $i$*. A small triangle with all three labels is a place where $f$ pushes towards all three lines almost at once. One cannot be pushed far in this way.

*Proof of the theorem.* Suppose that $f(a) \ne a$ for all $a$. Then every point has a label. Cut the triangle into small triangles whose sides are all shorter than $\frac1n$. By Sperner's lemma one of them has all three labels. Let $u_n$, $v_n$ and $w_n$ be its corners with the labels $1$, $2$ and $3$.

Do this for $n = 1, 2, 3, \dots$ The points $u_n$ all lie in the triangle, which is bounded and contains its border. So a part of the sequence converges to some point $a$ of the triangle: choose a part along which the first coordinate converges, and from it a part along which the second does too. Along the same part, $v_n$ and $w_n$ converge to $a$ too, because they are at a distance of less than $\frac1n$ from $u_n$.

Now look at the first number. For each $u_n$ it became smaller. As $f$ is continuous, this passes to the limit in the form $a_1 \ge f(a)_1$. From the $v_n$ one gets $a_2 \ge f(a)_2$, and from the $w_n$ one gets $a_3 \ge f(a)_3$. Both triples have the sum $1$, so all three are equalities, and $f(a) = a$. This is a contradiction, so some point does not move. $\square$

:::read R:dev.ana.line.equivalent-forms.six-promises | In how many ways can one say that the line has no gaps?
We used that a bounded sequence of numbers has a part that converges. Open this if you want to see why, and what else amounts to the same.
:::

:::try hypotheses
The theorem has three hypotheses that are easily overlooked: $f$ is continuous, the border belongs to $D$, and $D$ has no hole. Find a map without a fixed point when one of them is missing.
+++ A hint
Without the border, push everything towards a corner. With a hole, turn.
+++ Ours
- *Not continuous:* send every point to the first corner, but the first corner to the second.
- *Without the border:* move each point half of the way towards the first corner. Only the corner itself would stay, and it is not there.
- *With a hole:* take a ring and turn it by some angle that is not a full turn. Every point moves.
:::

So the theorem holds because of the shape of the triangle as a whole. It holds just as well for a disc. Lay the triangle over the disc so that they share an inner point, and stretch or shrink each ray from this point until the border of the disc comes to the border of the triangle. This is a continuous map $h$ from the disc to the triangle, with a continuous map back. If $f$ is a continuous map from the disc to itself, then $h \circ f \circ h^{-1}$ is a continuous map from the triangle to itself, and a fixed point $a$ of the one gives the fixed point $h^{-1}(a)$ of the other.

The proof is also a method, up to a point. Take a fine picture. If one of its corners does not move, you have found a fixed point, and you stop. Otherwise all of them have labels. Go in through a door on the outside and walk on through the doors. The walk may lead out again. Then try an outer door that you have not used. Their number is odd, so at last a walk ends inside, in a small triangle with all three labels. There $f$ moves the corners very little. But be careful with what that means. It is a place that is *nearly* fixed. How far away a true fixed point may be, one cannot tell from the small movement alone. A map that moves every point by a thousandth of its way towards one corner moves all points very little, and only that corner is fixed.

## A second round trip

One more house, of a different kind. Take a finite net of towns and roads in which exactly three roads meet in every town. Each road joins two different towns, and no two roads join the same two. A *round trip* goes through each town once and returns to where it began. Where it begins and in which direction it goes does not count: two round trips are the same if they use the same roads.

:::piece lollipop
:::

:::law Smith's theorem
Choose a road. The number of round trips that use this road is even. So if there is one, there is another.
:::

This is the second way to use a parity, from one to another. The proof is a corridor, found by Andrew Thomason in 1978. Try to find it with the cube in the picture.

:::try smith
Let the road go from $u$ to $v$. Take as rooms not the round trips but the *paths* that start with $u, v$ and go through all towns once. Such a path ends in some town $w$. Three roads meet at $w$, and the path uses one of them. What can you do with the other two?
+++ A hint
Let a road at $w$ that is not used lead to the town $x$. If $x$ is not $u$, add this road. Now $x$ has too many roads. Take one away, so that you have a path again.
+++ Another hint
If you take away the road from $x$ to the next town after it on the path, that town becomes the new end. Check that the step can be undone by a step of the same kind.
+++ Ours
Let the path be $u, v, \dots, x, x', \dots, w$, and let there be a road from $w$ to $x$ that is not on the path, with $x \ne u$. Go from $u$ to $x$ as before, then jump to $w$, and go back to $x'$. This is again a path through all towns that starts with $u, v$, and its end is $x'$. From there the road to $x$ is not used, and taking it leads back to the first path. So this is a *door* between two rooms.

The path has two unused roads at its end $w$. Each of them is a door, unless it leads to $u$. If it leads to $u$, then the path together with this road is a round trip that uses the road $uv$. And each round trip that uses the road $uv$ arises from exactly one such path. So a room has two doors, or, if it belongs to a round trip, one.

There is no outside here. So the corridors pair the rooms with one door with each other, and their number is even.
:::

One gets to the second round trip by just following doors. But, *on trust*, the corridor can be extremely long. As far as we know, nobody has found a method that is fast for every net, even though everybody knows that there is something to be found. "It is there" and "here it is" are different statements, and parity can put a great distance between them.

# Three at a time
@ What replaces a pair?

Until now everything came in twos. An even number alone told us nothing. But thirteen is also a number that leaves $1$ on division by $3$, and by $4$. Could one use that?

:::piece beads
:::

Make all words of a given length from a few colours, and turn them: the last letter goes to the front. Those words that become one another by turning form a *lot*. The picture shows the lots.

:::try lots
Look at the lots for the lengths $2$ to $7$. For which lengths do all lots have the full size, except for the words of a single colour? Say what you see, and then why.
+++ A hint
Turn a word until it looks for the first time as it did at the beginning, say after $d$ turns. After $n$ turns, where $n$ is the length, it certainly looks as it did. What has $d$ to do with $n$?
+++ Ours
It happens when the length is a prime.

Let $d$ be the smallest positive number of turns after which the word $w$ looks the same. The lot of $w$ then has $d$ words. Write $n = qd + r$ with $0 \le r < d$. After $n$ turns the word looks the same, and after $qd$ turns too, so also after $r$ turns. As $r < d$ and $d$ was the smallest, $r = 0$. So $d$ divides $n$.

If $n$ is a prime, then $d$ is $1$ or $n$. For $d = 1$ all letters are equal. For the length $4$ there is also $d = 2$, and there you see the word that alternates between two colours. For the length $6$ there are $d = 2$ and $d = 3$.
:::

So for a prime length $p$ and $a$ colours, there are $a^p$ words. Exactly $a$ of them have one colour. The others lie in lots of $p$. So $p$ divides $a^p - a$.

:::law Fermat's congruence
If $p$ is a prime and $a$ is a whole number that is not negative, then $a^p - a$ is divisible by $p$.
:::

Here one sees *why*: the quotient is the number of lots of $p$ words. That is more than the usual calculation tells. The converse fails, by the way. The number $341 = 11 \cdot 31$ divides $2^{341} - 2$ and is not a prime. A number can come out right for another reason.

Now forget the beads and keep the argument. What did we use? A rule $r$ that sends a finite set to itself and is the identity after $p$ steps.

:::law The law of $p$
Let $p$ be a prime, and let $r$ be a map from a finite set $X$ to itself such that doing it $p$ times changes nothing. Then the size of $X$ and the number of $x$ with $r(x) = x$ leave the same remainder on division by $p$.
:::

For $p = 2$ this is the law of pairs. All three ways to use it are still there. If the size of $X$ is not divisible by $p$, somebody is alone. If it is, and we know one who is alone, there are others, and at least $p$ in all.

## Elements of order three

This is where groups come in. A *group* is a set with a multiplication for which $(xy)z = x(yz)$, with an element $e$ that changes nothing, and with an inverse $x^{-1}$ for each $x$. Think of the symmetries of some figure, with "first do $y$, then $x$" as the product $xy$. The order in which one multiplies may matter.

:::read R:dev.grp.actions.fixed-point-congruence.modulo-p | What does a prime see of a group action?
If groups are new to you, begin with [how little one needs for a group](R:dev.grp.foundations.one-sided-axioms.how-little).
:::

A group with an even number of elements contains an element other than $e$ whose square is $e$. That is the law of pairs again: pair $x$ with $x^{-1}$. Alone are those with $x = x^{-1}$, that is, $x^2 = e$. One of them is $e$ itself, and as the size is even, there is another.

:::try three
Now let the number of elements be divisible by $3$. We want an element other than $e$ with $x^3 = e$. The pairing $x \leftrightarrow x^{-1}$ is no help. *What takes its place?* Find a set, and a rule on it that is the identity after three steps, so that the elements who are alone are the solutions of $x^3 = e$.
+++ A hint
Look at the pairing in another way. A partner of $x$ is a $y$ with $xy = e$. So the pairs are the solutions of $xy = e$, and the rule turns $(x, y)$ into $(y, x)$.
+++ Another hint
Take the triples $(x, y, z)$ with $xyz = e$. What rule on them is the identity after three steps? Does it lead to such a triple again?
+++ Ours
Let $X$ be the set of the triples $(x, y, z)$ with $xyz = e$, and turn them: $(x, y, z) \mapsto (y, z, x)$. This stays in $X$: from $xyz = e$ one gets $yz = x^{-1}$, and so $yzx = e$. Alone are the triples $(x, x, x)$ with $x^3 = e$.

How large is $X$? One may choose $x$ and $y$ freely, and then $z = (xy)^{-1}$ is forced. If the group has $m$ elements, $X$ has $m^2$. If $3$ divides $m$, it divides $m^2$. So the number of solutions of $x^3 = e$ is divisible by $3$. It is not $0$, because $e$ is one. So there are at least two others.
:::

:::piece rings
:::

Nothing here depends on the three.

:::law Cauchy's theorem
Let $G$ be a finite group and $p$ a prime that divides the number of its elements. Then the number of $x$ in $G$ with $x^p = e$ is divisible by $p$. In particular there is an $x$ other than $e$ with $x^p = e$.
:::

*Proof.* Let $X$ be the set of all $(x_1, \dots, x_p)$ with $x_1 x_2 \cdots x_p = e$. One may choose the first $p - 1$ freely, and then the last is forced. So $X$ has $|G|^{p-1}$ elements, a multiple of $p$. Turning stays in $X$ and is the identity after $p$ steps. By the law of $p$, the number of those who are alone is a multiple of $p$ too, and they are the $(x, \dots, x)$ with $x^p = e$. $\square$

The proof is due to James McKay, in 1959, more than a hundred years after the theorem.

:::try howmany
Such an $x \neq e$ has *order* $p$: its powers $e, x, x^2, \dots, x^{p-1}$ are different, and they form a subgroup with $p$ elements. How many such subgroups has $G$? Say what you can about their number.
+++ A hint
Two different subgroups of this kind have only $e$ in common. Why? How many elements of order $p$ does each of them contain?
+++ Ours
Let there be $s$ of them. Each element of such a subgroup, except $e$, has powers that fill the whole subgroup, because $p$ is a prime. So two of them that share an element other than $e$ are equal. So the elements of order $p$ are shared out among them, $p - 1$ to each, and there are $s(p-1)$. With $e$ there are $1 + s(p - 1)$ solutions of $x^p = e$. This is a multiple of $p$, and it is $sp - (s - 1)$. So $s - 1$ is a multiple of $p$ too: *$s$ leaves $1$ on division by $p$.*

The group of the six symmetries of a triangle has three subgroups with two elements, and $3$ leaves $1$ on division by $2$. The twelve rotations of a tetrahedron have four subgroups with three elements, and $4$ leaves $1$ on division by $3$.
:::

:::try four
And if the number is not a prime? The four symmetries of a rectangle that is not a square form a group. Each of them, done twice, is the identity. So there is no element of order four. Where does the proof break if one puts $4$ in the place of $p$?
+++ Ours
In the law of $p$. The rings $(x, y, x, y)$ with $xyxy = e$ come back after *two* turns. So there are lots of two, and the sizes of the lots tell us only that the number of those who are alone is even. And even if there are others than $e$ among them, $x^4 = e$ does not say that $x$ has order four. Here all four elements solve $x^4 = e$, and the three that are not $e$ have order two.
:::

:::answer 2
Pairs have become lots of $p$, and corridors have reached a theorem about continuous maps. **When does a number prove that a thing is there?** Write your answer as you would tell it to somebody who has read none of this.
:::

# What a prime sees
@ Why must it be a prime?

You have now met beads that turn, rings of group elements that turn, and windmills that are swapped. Each time a set was divided into lots, and the sizes of the lots were what mattered. Let us find the reason for the sizes, once and for all.

## Lots of any group

Let $G$ be a group and $X$ a set. $G$ *acts* on $X$ if each $g$ in $G$ sends each $x$ in $X$ to some $gx$ in $X$, so that $ex = x$ and $g(hx) = (gh)x$. Turning beads is such an action. The *lot* of $x$ is the set of all $gx$. (The usual word is *orbit*.) Two lots are equal or have nothing in common, because one can always go back with $g^{-1}$.

Some $g$ may leave $x$ where it is. These $g$ form a subgroup, the *stabiliser* of $x$.

:::try orbitsize
Let $G$ be finite, and let the stabiliser of $x$ have $k$ elements. How many different points has the lot of $x$?
+++ A hint
There are $|G|$ ways to move $x$. When do $g$ and $h$ move it to the same point?
+++ Ours
$gx = hx$ means $h^{-1}gx = x$, so $h^{-1}g$ is some $s$ in the stabiliser, and $g = hs$. So each point of the lot is reached by exactly $k$ elements of $G$. So the lot has $\frac{|G|}k$ points.
:::

:::law Lots and stabilisers
If a finite group $G$ acts on a set, then (size of the lot of $x$) $\cdot$ (size of the stabiliser of $x$) $= |G|$. So the size of each lot divides $|G|$.
:::

One case of it is a theorem by itself. Let a subgroup $H$ of $G$ act on the *elements of $G$*, by $x \mapsto hx$. Only $e$ leaves an $x$ where it is. So all lots have $|H|$ elements, and $|H|$ divides $|G|$.

Now you can see why primes are special. If $|G|$ is a power of $p$, then its divisors are $1, p, p^2, \dots$ So each lot is a single point or *a multiple of $p$*. There is nothing in between.

:::law The law of prime powers
Let $G$ be a group with $p^n$ elements, $p$ a prime, and let it act on a finite set $X$. Then the size of $X$ and the number of points that no element of $G$ moves leave the same remainder on division by $p$.
:::

:::piece lots
:::

A group with $9$ elements acts on a set of $20$ points. You are told nothing else, neither what the group is nor how it acts. And yet you know that at least two of the points never move.

:::try six
A group with $6$ elements acts on $5$ points. Must some point stay? And if a group with $15$ elements acts on $7$ points? On $8$?
+++ A hint
Which sizes can a lot have? Which sums of these sizes give the number, if you do not use $1$?
+++ Ours
With $6$ elements lots can have $1$, $2$, $3$ or $6$ points, and $5 = 2 + 3$. So perhaps nobody stays. And it does happen: take a turning of three points together with an exchange of two others.

With $15$ elements lots can have $1$, $3$, $5$ or $15$ points. From $3$ and $5$ alone one cannot make $7$. So on $7$ points *somebody stays*, though $15$ is not a power of a prime. But $8 = 3 + 5$, and on $8$ points nobody has to. Turn three of the points by one place and at the same time the other five by one place. Repeating this gives a group with $15$ elements, and it moves every point.

So the remainder modulo $p$ is not the only way a number can speak. The question behind it is always the same: *can the size be made of the lots that we do not want?* For the powers of a prime the answer can be read from one remainder, for all sizes at once. That is their advantage.
:::

## A group looks at itself

The best sets are often at hand. A group $G$ acts on its own elements by $x \mapsto gxg^{-1}$. A point that stays is an $x$ with $gxg^{-1} = x$, so $gx = xg$, for all $g$: an element that commutes with everything. These elements form the *centre* of $G$.

:::try centre
Let $G$ have $p^n$ elements, with $n \ge 1$. What does the law of prime powers say about its centre?
+++ Ours
The size of $G$ is a multiple of $p$, so the size of the centre is one too. It is not $0$, because $e$ belongs to it. So *there are at least $p$ elements that commute with everything.* It is the second way again: we know one, and conclude that there are others.
:::

Consider what this says. Take any multiplication table with $2^{10} = 1024$ elements that satisfies the rules of a group. There are more than forty-nine billion groups of this size that are really different (David Burrell counted them with a computer, and published the number in 2021). Each of them has an element other than $e$ that commutes with all others. Nobody has to look at the tables.

:::try psquared
Show that a group with $p^2$ elements is commutative.
+++ A hint
If not, take an $x$ that is not in the centre. Look at the set of all elements that commute with $x$. It is a subgroup. How large is it?
+++ Ours
Let $x$ not be in the centre. The elements that commute with $x$ form a subgroup $C$. It contains the centre, which has at least $p$ elements, and also $x$ itself. So it has more than $p$ elements. Its size divides $p^2$, so it is $p^2$. So everything commutes with $x$, and $x$ is in the centre after all. That is a contradiction.
:::

## A thing that is not a point

Here is the largest catch that this net has made. Let $G$ be a group with $p^k m$ elements, where $p$ does not divide $m$. If $H$ is a subgroup whose size is a power of $p$, then that power is at most $p^k$. *Is there a subgroup with exactly $p^k$ elements?* For $24 = 2^3 \cdot 3$ we ask for one with $8$ elements. Cauchy's theorem gives us only small ones.

It seems that our method does not fit. We look for a subgroup, and what could it be left alone by? But go back to the law of lots and stabilisers. There were two things in it, a lot and a *stabiliser*. A stabiliser is a subgroup. So let us not look for a point that stays, but for a point with a large stabiliser.

:::try sylowsize
Suppose that $G$ acts on some set $X$, and that the size of $X$ is *not* divisible by $p$. What follows for the stabiliser of some point?
+++ A hint
Not all lots can have sizes that are divisible by $p$.
+++ Ours
There is a lot whose size is not divisible by $p$. (Otherwise $X$ would be a sum of multiples of $p$.) Take a point of it, with the stabiliser $S$. Then (size of the lot) $\cdot\, |S| = p^k m$, and $p$ does not divide the first factor. So $p^k$ divides $|S|$. The stabiliser is at least large enough.
:::

Now we need an $X$ with a stabiliser that is not *too* large. In a proof that Helmut Wielandt published in 1959, one takes not elements but *sets* of elements. Let $X$ consist of all subsets $A$ of $G$ that have exactly $p^k$ elements. $G$ acts on them: $gA$ is the set of all $ga$.

:::try sylowbound
Let $S$ be the stabiliser of such a set $A$. So $sA = A$ for all $s$ in $S$. Show that $|S| \le p^k$.
+++ Ours
Take one element $a$ of $A$. For each $s$ in $S$ the product $sa$ lies in $A$. Different $s$ give different products. So $S$ has at most as many elements as $A$, that is, $p^k$.
:::

So everything depends on one number. How many subsets with $p^k$ elements has a set with $p^k m$ elements? If that number is not divisible by $p$, we are done. The usual proof takes the formula with factorials and counts the factors $p$ above and below. But we have learned another way to find the remainder of a number.

:::try sylowcount
Find the remainder of this number on division by $p$ with the law of prime powers. Which group do you let act on what?
+++ A hint
The size of the set matters, and nothing else about it. So arrange the $p^k m$ things as you like, for example on $m$ circles, with $p^k$ things on each.
+++ Another hint
Turn all circles at the same time by one place. That gives a group with $p^k$ elements. Which subsets with $p^k$ elements stay the same?
+++ Ours
Let the group of the $p^k$ turns act on the $m$ circles, all at once. If a subset stays the same under all turns, then with each thing it contains the whole circle. So it consists of whole circles. With $p^k$ elements it is *exactly one* circle, and there are $m$ circles. So the number of subsets leaves the same remainder as $m$. And $p$ does not divide $m$.
:::

For $24 = 8 \cdot 3$ the number of subsets with eight elements is $735471$, and it is odd, as $3$ is.

:::law Sylow's theorem, the first part
Let $G$ be a finite group with $p^k m$ elements, where $p$ is a prime that does not divide $m$. Then $G$ has a subgroup with exactly $p^k$ elements.
:::

*Proof.* The number of subsets of $G$ with $p^k$ elements leaves the remainder of $m$, so it is not divisible by $p$. So some lot has a size that is not divisible by $p$. The stabiliser $S$ of a set in it has a size that is divisible by $p^k$, and at most $p^k$. $\square$

Look at how often the subsets were divided into lots. The first time a group with $p^k$ elements moved them. We knew who stays, and learned the size. The second time $G$ itself moved them, and its size need not be a power of a prime. So the law of prime powers was no help, but the law of lots and stabilisers was: we knew the size, and learned that some lot is not divisible by $p$. It is the same step as with the windmills. *One set, two ways to divide it into lots, and only the size passes from one to the other.*

:::read R:dev.grp.sylow.existence.full-power-subgroup | A subgroup of the full power of $p$
Other proofs of the same theorem, and what one can do with it. After it, [how many such subgroups there are](R:dev.grp.sylow.conjugacy.conjugate-and-counted) is again a count of what stays.
:::

# When nothing is left over
@ What can a number not tell?

A method is understood only when one knows where it ends.

**Zero is silent.** Turn five beads round a circle, and look at the beads themselves, not at the words. A group with five elements acts on five points, and none of them stays. The size is divisible by $5$, and so is the number of those who stay, namely $0$. The law holds, and proves nothing. If the number that you find is $0$ modulo $p$, you need something more: one that you already know, or another set, as with the square root of $-1$.

**It does not say which.** In the closed room somebody is alone, and that is all. When there is a corridor, one can follow it, but it may be long. Take a prime with a hundred digits that leaves $1$ on division by $4$. Whoever wants its two squares must take another way. (There are fast ones.)

**It does not say how many.** The number of windmills with $y = z$ is odd. It is exactly one, for a prime that leaves $1$ on division by $4$ is the sum of the squares of two positive whole numbers [in only one way](A:nt.whole.gaussian-table), apart from their order. Parity does not see the difference between one and three.

**It must be finite.** Or it must be made finite, and then one needs a second idea to come back, as we needed limits for Brouwer's theorem.

## Another kind of number

Is the remainder the only number that can prove that a thing is there? No. You know another one. If ten letters are put into nine boxes, some box holds two. If the average age in a room is above thirty, somebody is older than thirty. *Something is always at least as large as the average, and something is at most as large.*

It sounds too simple to be of use. Here is something that Paul Erdős proved in this way in 1947. He counted arrangements. We toss coins, and it comes to the same.

There are $100$ people. Any two of them either know each other or do not. We would like it to be a well-mixed company: no ten of them should all know each other, and no ten should all be strangers. Can that be? One may try to arrange it by hand and will find it hard. Each arrangement has $4950$ pairs, and there are more than seventeen trillion groups of ten to look at.

:::try ramsey
Do not arrange anything. For each pair toss a coin, to decide whether they know each other. How many groups of ten who are all friends or all strangers do you expect *on average*? There are $45$ pairs in a group of ten, and $17310309456440$ groups of ten among $100$ people.
+++ A hint
For one group of ten, how likely is it that all $45$ coins fall on the same side?
+++ Ours
For one group the chance is $2 \cdot 2^{-45} = 2^{-44}$, all heads or all tails. The average of a sum is the sum of the averages, whether or not the parts have to do with each other. So on average there are
$$\frac{17310309456440}{2^{44}} = \frac{17310309456440}{17592186044416} = 0.98\dots$$
such groups. This is less than $1$. The number of such groups is a whole number in each arrangement. If it were at least $1$ in all of them, the average would be at least $1$. So there is an arrangement in which it is $0$.
:::

Again a number has proved that a thing is there, and again it does not show it. But the reason is a different one. An average below $1$ excludes that all are at least $1$. A remainder other than $0$ excludes that all lots are full. *In both cases one has a number that the world could not produce if the thing were missing.*

That is worth writing down, because it is general. Suppose that the thing is not there. Then the size, or the average, must be of a certain kind: even, divisible by $p$, at least $1$, a sum of threes and fives. Find the number in another way, and see that it is not of this kind.

# Your turn
@ Can you choose the set?

In the first three problems there is a set to choose, and a rule or a group that acts on it. The last one counts in another way. The hints lead a little further each time. Do not open them too early: one of these solved alone is worth more than all that was shown to you.

## Four problems

:::try wilson
**A product.** For a prime $p$, the product $1 \cdot 2 \cdot 3 \cdots (p-1)$ is one less than a multiple of $p$. For $p = 5$ it is $24 = 25 - 1$. Prove it. There is a proof with partners. If you find it, look for a second one with the law of $p$, in which $(p-1)!$ is the size of a set.
+++ A hint
For the first proof: which factors cancel each other in the product? For the second: in how many ways can $p$ people sit at a round table, if only the order around the table counts?
+++ Another hint
Give the people the numbers $0, 1, \dots, p-1$, and ask everybody to change their number from $x$ to $x + 1$, modulo $p$. Which seatings look the same afterwards?
+++ Ours
*With partners.* Each remainder $x$ from $1$ to $p-1$ has its inverse as a partner, and the two have the product $1$. Alone are those with $x^2 = 1$, which are $1$ and $-1$. So in the remainders of $p$ the whole product is $1 \cdot (-1) = -1$. (For $p = 2$ the two are the same, and $1 = -1$.)

*With a table.* There are $(p-1)!$ seatings of $p$ people round a table: fix the place of $0$, and the others can sit in any order. Renaming $x$ to $x + 1$ is the identity after $p$ steps. Let a seating be described by who sits to the left of whom, $x \mapsto \ell(x)$. It stays the same if $\ell(x + 1) = \ell(x) + 1$ for all $x$, so if $\ell(x) = x + c$ with a constant $c$. Here $c$ can be anything except $0$, and as $p$ is a prime, each such $c$ leads through all $p$ people. So $p - 1$ seatings stay, and $(p-1)!$ leaves the same remainder as $p - 1$. So it is one less than a multiple of $p$.
:::

:::try normal
**Where the centre is met.** Let $p$ be a prime, let $G$ have $p^n$ elements, and let $N$ be a *normal* subgroup: if $x$ is in $N$, then $gxg^{-1}$ is in $N$ for all $g$. Suppose that $N$ is more than $\{e\}$. Show that $N$ contains an element other than $e$ that commutes with all of $G$.
+++ A hint
You have shown this for $N = G$. What allows $G$ to act on $N$ instead?
+++ Ours
Because $N$ is normal, $G$ acts on $N$ by $x \mapsto gxg^{-1}$. The size of $N$ divides $p^n$ and is not $1$, so it is a multiple of $p$. The points that stay are the elements of $N$ that commute with all of $G$. Their number is a multiple of $p$, and $e$ is one of them. So there are at least $p$.
:::

:::try binom
**A binomial number.** Let $p$ be a prime. The number of ways to choose $p$ things out of $2p$ is $2$ plus a multiple of $p$. For $p = 3$ it is $20$, for $p = 5$ it is $252$. Show it. Then show that it is even $2$ plus a multiple of $p^2$.
+++ A hint
Take two circles with $p$ things each. For the second part, do not turn them together.
+++ Ours
Put the $2p$ things on two circles of $p$. Turn both at once: the subsets with $p$ elements that stay are the two circles. So the number is $2$ plus a multiple of $p$.

For the second part let each circle turn by itself. This is a group with $p^2$ elements. Take a subset with $p$ elements that is not one of the two circles. It has some elements on each circle, and on neither of them all $p$. A turn of the first circle by less than a full turn does not leave its part there the same: a set that such a turn does not change is empty or the whole circle, because $p$ is a prime. So only the identity leaves the subset the same, and its lot has $p^2$ elements. So the number is $2$ plus a multiple of $p^2$. For $p = 3$: $20 = 18 + 2$. For $p = 5$: $252 = 250 + 2$.
:::

:::try chevalley
**A solution that is not zero.** Let $p$ be a prime. Show that $x^2 + y^2 + z^2 = 0$ has a solution in the remainders of $p$ in which not all three are $0$. In fact, let $f$ be any polynomial in $n$ variables with coefficients in the remainders of $p$, without a constant term and of a degree $d$ that is less than $n$. Show that the number of solutions of $f = 0$ is divisible by $p$.
+++ A hint
There is no group here. But you can count modulo $p$ in another way. For a remainder $t$, the number $1 - t^{p-1}$ is $1$ if $t = 0$, and $0$ otherwise. That is Fermat's congruence.
+++ Another hint
So the number of solutions is, modulo $p$, the sum of $1 - f(x)^{p-1}$ over all $x = (x_1, \dots, x_n)$. Multiply out. What is the sum of $x_1^{e_1} \cdots x_n^{e_n}$ over all $x$ if one of the exponents is less than $p - 1$?
+++ Ours
Modulo $p$, the number of solutions is the sum over all $x$ of $1 - f(x)^{p-1}$. This is a polynomial of degree at most $d(p-1)$, which is less than $n(p-1)$. So in each of its terms $x_1^{e_1} \cdots x_n^{e_n}$ some exponent $e = e_i$ is less than $p - 1$. The sum of this term over all $x$ is a product of $n$ sums, one for each variable, and one of the factors is the sum of $t^e$ over all remainders $t$.

This factor is $0$. For $e = 0$ it is $1 + 1 + \dots + 1$, with $p$ terms. For $0 < e < p - 1$ there is a $c \neq 0$ with $c^e \ne 1$, because the polynomial $t^e - 1$ has at most $e$ zeros. (Each zero $a$ splits off a factor $t - a$, as with ordinary numbers, and in the remainders of a prime a product is $0$ only if one of its factors is.) When $t$ runs through all remainders, so does $ct$. So the sum $s$ satisfies $s = c^e s$, and $s = 0$.

So the number of solutions is divisible by $p$. As $f$ has no constant term, $(0, \dots, 0)$ is a solution. So there are at least $p$. This is a theorem of Claude Chevalley and Ewald Warning. In the example $d = 2$ and $n = 3$.
:::

## Still open

Smith's theorem says that a second round trip exists. Is there a fast way to find it? A problem of this kind has the shape *here is one end of a corridor, find another end*. If somebody gives you a list of all the rooms, that is easy: you walk. But here nobody does. The rooms have short names, written with the digits $0$ and $1$. With the question comes a list of simple steps, each of which makes a new digit from one or two digits that are already there. If one begins with the name of a room, the last digits are the names of its neighbours, at most two. With names of $100$ binary digits there can be $2^{100}$ rooms, and the corridor may go through most of them.

[Christos Papadimitriou described the class of these problems](https://en.wikipedia.org/wiki/PPAD_%28complexity%29) in 1994. If the corridors are one-way streets as well, so that each room has at most one entrance and at most one exit, one gets a class inside it, and nobody knows whether it is really smaller. To that one belongs the search for a point that Brouwer's map nearly leaves in its place. For this the map must be given by finitely many signs: as a list of steps, each of which adds two numbers, multiplies a number by a given fraction, or takes the larger or the smaller of two numbers. One also gives a fraction greater than $0$, and asks for a point that the map moves by less than that. (The point that stays may have coordinates that no finite list of digits writes down.)

Nobody knows whether all of these problems can be solved quickly. "Quickly" means here that the number of steps stays below some fixed power of the length of the question, that is, of the number of signs with which the steps and the fractions are written down. Many believe that it cannot be done. It would mean that there are things of which we can always prove that they are there, and for which no method is quick in every case.

:::answer 3
**When does a number prove that a thing is there?** Give your answer for the last time. A good one says what has to be chosen, what has to be counted twice, and when the method is silent.
:::

:::ours
**Our answer.** Suppose the things that we do *not* want can be sorted into lots whose sizes are all multiples of $p$. Then only the things that we want count modulo $p$. Now find the size of the whole set in another way. If it is not a multiple of $p$, the thing is there. If it is, and one such thing is known already, there are others.

The work is in the choice. One has to find a set in which the thing sought is what stays, and a group of prime power order that moves everything else. Or one lets any finite group act, finds a lot whose size is not divisible by $p$, and looks at the stabiliser of a point in it. That is how the subgroup with $p^k$ elements came. Often the set is larger than one would have thought: triples in place of pairs of squares, rings in place of elements, subsets in place of subgroups. And often its size is found by the same law, with another group.

The method is silent when the remainder is $0$ and nothing is known. It does not say which, nor how many. Behind it stands something more general: a number that could not be what it is if the thing were missing.
:::

:::found
- The law of pairs, and the law of $p$, with their three ways of use
- For which primes $-1$ is a square
- Every prime that leaves $1$ on division by $4$ is a sum of two squares, and a way to the two squares
- Sperner's lemma, Brouwer's theorem for a triangle, and Smith's theorem on round trips
- Fermat's congruence, Cauchy's theorem, and the number of subgroups with $p$ elements
- The centre of a group with $p^n$ elements, and groups with $p^2$ elements
- The first of Sylow's theorems
- Wilson's congruence, and the theorem of Chevalley and Warning
:::
