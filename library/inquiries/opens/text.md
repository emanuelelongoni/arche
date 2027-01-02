title: Finite looks
question: What is left of distance when only the open sets are kept?
design: opens
needs: distances, open sets and continuous functions; programs in one chapter, and the logarithm in one task
colour: #00707a
form: chapters

# Is it really zero?
@ What can finitely many looks tell you about a number?

A friend has hidden a number $x$ in a machine. You may look at it as often as you like, but no look is perfect. The first look shows a number that is less than $\frac1{10}$ away from $x$, the second one a number that is less than $\frac1{100}$ away, the third one less than $\frac1{1000}$, and so on.

:::piece looks
:::

*Take the third number and ask whether it is zero.* You may look ten times or a hundred times. If the number is not zero, a day comes on which you know it. If it is zero, you will see smaller and smaller numbers, and after each look you will have to say: perhaps.

So the two sentences "it is zero" and "it is not zero" are not on an equal footing, although each is the contrary of the other. One can come to light. The other can only remain standing.

Call a claim about a number *confirmable* if it has this property: whenever it is true, then after finitely many looks, whatever these have shown, you have a proof of it. Nothing is asked for the case that it is false. Then you may go on looking for ever.

:::try which
Which of these claims are confirmable?

1. $x$ is greater than $0$.
2. $x$ is at least $0$.
3. $x$ is not a whole number.
4. $x$ is a fraction.
5. $x$ is not a fraction.
+++ A hint
Let the claim be true for $x$. Is it also true for all numbers that are very near to $x$? After a look, you cannot tell them from $x$.
+++ Ours
The first and the third are. If $x > 0$, then after some look the error is so small that the whole stretch in which $x$ must lie is to the right of $0$. If $x$ is not whole, it has a positive distance from the nearest whole number, and one day the stretch fits in between.

The second is not. It is true for $x = 0$, but then each look leaves room for some numbers below $0$. The fourth and the fifth are not either. Each stretch, however short, contains fractions and numbers that are not fractions. So no look will ever decide between the two, for no $x$ whatever.
:::

The hint holds the whole secret. A look does not show a point. It shows a small stretch, and the claim is proved only when it is true for everything in the stretch.

:::law What finite looks can show
A claim about a number is confirmable exactly if the numbers for which it is true form an [open set](A:top.base.metric): with each number $x$ it holds for all numbers that are nearer to $x$ than some $r > 0$.
:::

*Proof.* Let it hold for all numbers nearer to $x$ than $r$. After a look with an error below $\frac r2$, all numbers that are still possible are nearer to $x$ than $r$. So the claim is proved. Conversely, let it be confirmable and true for $x$. Your friend may happen to show you, at each look, the number $x$ itself. After some look, say the $n$-th, you have a proof. But every $y$ with $|y - x| < \frac1{10^n}$ could have shown the very same numbers. So the claim is true for all these $y$ too. $\square$

One usually meets open sets as a definition, with rules that have to be believed. Here one can derive the rules.

:::try combine
Two claims $A$ and $B$ are confirmable. What about "$A$ and $B$", "$A$ or $B$", and "not $A$"? Now take infinitely many confirmable claims $A_1, A_2, A_3, \dots$ What about "at least one of them is true" and "all of them are true"?
+++ A hint
If all of $A_1, A_2, \dots$ are true, how long do you have to wait for the last proof?
+++ Ours
"$A$ and $B$" is confirmable: wait for the proof of $A$ and for that of $B$. "$A$ or $B$" is too: wait for the first of the two. This also works with infinitely many: if at least one is true, then one day *this one* is proved, and that is enough.

"All of them" can fail. "$x$ is nearer to $0$ than $\frac1n$" is confirmable for each $n$. All of these together say that $x = 0$. Each single proof comes after finitely many looks, but there need not be a day on which all have come.

"Not $A$" can fail too, for instance if $A$ says that $x \ne 0$.
:::

Any number of claims with *or*, but only finitely many with *and*. In the textbooks this is the strange lack of balance in the rules for open sets. *It is the difference between waiting for one proof and waiting for all.*

:::try precise
The looks were numbers with an error below $\frac1{10^n}$. Somebody else has a machine that shows whole stretches, with ends that are fractions, such that $x$ lies strictly between the ends. The stretches become as short as one likes, but nobody knows how quickly. Does this machine confirm other claims than ours?
+++ Ours
No. If a claim is true for everything nearer to $x$ than $r$, then a stretch that contains $x$ and is shorter than $r$ proves it. And if the claim is confirmable with the new machine, the proof comes with the finitely many stretches seen so far. Each of them contains $x$ strictly between its ends, and so does their common part. All numbers in it could have shown the same, so the claim holds for them.

The two machines differ in everything that has to do with the *size* of an error and with the speed of the looks. They agree about what can be known in the end.
:::

So here is a first meaning of our question. Somebody takes away the scale and the numbers, and leaves only a list: these claims can be confirmed, those cannot. How much of the line is still in the list?

:::answer 0
A first answer, however rough. **What is left of distance when only the open sets are kept?** Could two quite different distances give the same list?
:::

# The ball on the ridge
@ Can one build a gate that always decides?

Two valleys lie side by side, with a ridge between them. A ball is laid down somewhere near the top and let go. It rolls into the left valley or into the right one.

:::piece ridge
:::

*Put the ball nearer and nearer to the top.* It still comes down, but it takes its time. Engineers build things of this kind on purpose. Two signals reach a computer at almost the same moment, and a small circuit has to say which one was first. Let the time between the two be $x$, positive or negative. The circuit has to fall to one side or to the other, like the ball.

Nobody has ever built such a circuit that is sure to have decided after one second. One can prove that nobody will, as long as nature makes no jumps.

:::law No clean cut
Let a claim about the numbers from $a$ to $b$ be confirmable, and let its contrary be confirmable too. Then it is true for all numbers from $a$ to $b$, or for none of them.
:::

*Proof.* Suppose that it is true for one number and false for another one. Halve the stretch between these two and look at the middle. Whatever holds there, one of the two halves has again an end where the claim is true and an end where it is false. Go on with this half, and so on. The halves shrink to one number $c$, and $c$ lies in all of them. If the claim is true for $c$, then it is true for all numbers that are near enough to $c$, so for both ends of a very short half. If it is false for $c$, it is false for both ends. Either way this is a contradiction. $\square$

One says that the stretch is *connected*. In the language of looks: on a line no property can be found out both when it is there and when it is missing, except for those that are always there or never.

:::try gate
The place of the ball after $T$ seconds is a continuous function of the place $x$ where it was laid. If $x = -1$ it is in the left valley by then, and if $x = 1$ it is in the right valley. Show that for some $x$ between them the ball is in neither valley after $T$ seconds, however large $T$ is. Let the valleys begin below a height, so that "the ball is in the left valley" and "the ball is in the right valley" are confirmable claims about its place.
+++ A hint
If the place after $T$ seconds depends on $x$ continuously, then a confirmable claim about that place is a confirmable claim about $x$.
+++ Ours
Let $L$ be the set of all $x$ from $-1$ to $1$ for which the ball is in the left valley after $T$ seconds, and $R$ the same for the right one. If the ball is in the left valley, then a place near enough to its own is there as well. By continuity, a start near enough to $x$ leads to such a place. So $L$ is open, and $R$ is too.

Suppose that after $T$ seconds the ball were always in one of the two. Then "$x$ lies in $R$" would be the contrary of "$x$ lies in $L$", and both would be confirmable. So one of them would hold for all $x$ from $-1$ to $1$. But $-1$ lies in $L$ and $1$ lies in $R$.
:::

Leslie Lamport wrote this down in 1984 in [a paper that appeared in 2012](https://lamport.azurewebsites.net/pubs/buridan.pdf). He called it Buridan's principle, after the donkey that stands between two bales of hay and starves: a choice between separate things, made from a quantity that can change little by little, cannot be made within a fixed time. One of his examples is a driver at a railway crossing without a gate who has to choose whether to cross before the train. One can make the bad cases rare, but one cannot make them impossible.

:::try never
Let the valleys be such that a ball that is in one of them stays there. Show that there is a start from which the ball *never* comes down.
+++ A hint
Consider all starts from which the ball is in the left valley at *some* time.
+++ Ours
For each time $T$ the starts that have led to the left valley by then are an open set. "At some time" is an *or* over all $T$. So the starts that lead to the left valley at some time are an open set, and so are those that lead to the right. No start belongs to both, since the ball stays where it is. If each start belonged to one of them, we should have a clean cut. So there is a start that belongs to neither.

Note the two different arguments. For each fixed $T$ there are starts that are late. Taken alone, this does not yet say that one start is never decided. The second argument shows that one start at least is never decided.
:::

:::try wait
Near the top the distance of the ball from the top grows like $x\,e^{t}$, where $t$ is the time in seconds. Say that it has come down when this distance is $1$. Let $x$ be chosen at random between $-1$ and $1$, all places alike. What is the chance that the ball is still on the ridge after $T$ seconds? How long must one wait so that this happens only once in a million times? And once in a million million times?
+++ Ours
It is still on the ridge if $|x|\,e^T < 1$, so if $|x| < e^{-T}$. The chance is $e^{-T}$. For one in a million we need $T = \ln 10^6 \approx 13.8$ seconds. For one in a million million we need only twice as long, $27.6$ seconds.

Each further second divides the danger by the same number. This is why computers work, although the perfect gate does not exist. They wait a little before they read the answer, and a little longer if the danger is still too great.
:::

Is there really no way out? Here is one, and it is instructive.

:::try overlap
Somebody has to call each number $x$ from $0$ to $1$ *low* or *high*. To say low is allowed if $x < 0.52$, and to say high is allowed if $x > 0.48$. Describe a rule that is always finished after two looks. Why does this not contradict the law?
+++ A hint
Between $0.48$ and $0.52$ both answers are right.
+++ Ours
The second look shows a number $a$ with $|a - x| < \frac1{100}$. Say low if $a < 0.5$, and high otherwise. In the first case $x < 0.51$, in the other $x > 0.49$. Both answers are allowed.

It does not contradict the law, because the answer does not depend on $x$ alone. For $x = 0.5$ one person may see $0.495$ and say low, and another one sees $0.505$ and says high. Both have told the truth. "This person will say low" is not a claim about $x$.
:::

*One can always decide in time if on a whole stretch round the border both answers are allowed.* A gate that treats equal cases equally, and is always finished in time, does not exist on a line. The ball is such a gate: the same start always leads to the same valley. So it must sometimes be late.

And does it help to allow a third answer, "too close to call"? If equal cases must still get equal answers, it does not. Then there are three separate answers in place of two, and the law applies again, at the border between low and too close.

# A lamp that may come on
@ What can one see of a program while it runs?

Here is the smallest thing on which one can make finite looks. A lamp is off. It may come on one day, and then it stays on. Nobody tells you whether it will.

"The lamp comes on" is confirmable. "The lamp never comes on" is not. So there are two cases, *on* and *off*, and the claims that can be confirmed are these: the claim that is never true, the claim "on", and the claim that is always true. These are the open sets of a space with two points. No distance gives them: with a distance $d$ between the two points, all points nearer to *off* than $d$ would be *off* alone, and then "off" would be confirmable.

:::try lamp
Let $A$ be a claim about numbers. Connect it with a lamp: for a number $x$ with $A$ the lamp is to come on, for the others it stays off. When can this be done by somebody who only looks at $x$? Say it with open sets, and then with a continuous map.
+++ Ours
It can be done exactly if $A$ is confirmable: the lamp comes on when the proof has arrived. So the claims that can be confirmed are the same thing as the lamps that can be connected.

With open sets: the map from the numbers to the two points *on* and *off* is continuous exactly if the set that goes to *on* is open, since this is the only open set of the lamp besides the empty one and the whole. So an open set is the same as a continuous map to the lamp.
:::

:::read R:dev.top.sierpinski.restore.two-point-maps | How the maps to these two points bring back a whole space
:::

Programs are lamps of this kind. One starts a program and waits for its answer. If it comes, it has come. If not, it may still come.

Take a program into which one puts a whole number $0, 1, 2, \dots$ and which gives out such a number, or computes for ever. What it does is a list with gaps: for some numbers there is an answer, for others none. Call this list its *behaviour*.

:::piece box
:::

*Watch the four boxes.* Some claims about the behaviour will be confirmed if one waits. Others cannot be. The third box takes a number, halves it if it is even, and otherwise takes three times the number and one more. So it goes on, and it counts the steps until $1$ appears. Whether it answers for each number from $1$ on is a question that nobody has settled.

:::try watch
Which of these claims about a box can be confirmed by watching it?

1. For some number it gives this number itself.
2. It gives some answer twice, for two different numbers.
3. For the number $3$ it gives no answer.
4. It gives an answer for every even number.
5. It gives answers for ten numbers that follow each other.
+++ Ours
The first, the second and the fifth. In each of these cases finitely many answers are enough. But one does not know for which numbers they come. So one has to run the box for many numbers side by side: one second for $0$, then another second for $0$ and one for $1$, then one more for each of $0$, $1$, $2$, and so on. So each number gets as much time as it needs.

The third can stand as long as nothing speaks against it, but there is never a proof: the answer may still come. For the fourth one would have to see infinitely many answers.
:::

But must one only watch? A box can be opened. Inside is a program, and one can *read* it. A clever reader may see at once that it can never give the answer $0$. So reading should be worth more than watching.

For a single program it is. But now we ask for a *method*, that is, a program of our own. It is given the text of any program, and it shall come to an end exactly if the claim is true for the behaviour of this program. Then the following holds.

:::law Reading is no better than watching
Let a claim speak only about the behaviour of programs, and let there be a program $M$ that is given the text of any program and stops exactly if the claim is true for its behaviour. If the claim is true for some behaviour, then there are finitely many of its answers that suffice: the claim is true for the behaviour of every program that gives these answers too, whatever else it does.
:::

This is a theorem of Henry Gordon Rice and Norman Shapiro. So whatever a method can confirm about what programs do, a patient watcher could have confirmed as well. The proof uses one fact: [no program can find out for each program whether it stops](A:logic.diagonal.halting) when it is given its own text. We say for short that a text *stops* or does not stop.

:::try more
First half. The claim is true for the behaviour $f$, and $g$ is the behaviour of a program that gives all the answers of $f$ and perhaps more. Show that the claim is true for $g$.
+++ A hint
Let $e$ be the text of a program. Build a program $h_e$ that behaves like $f$ if $e$ does not stop, and like $g$ if it does. Then give it to $M$.
+++ Another hint
What $h_e$ gives must be right before one knows whether $e$ stops. Where do $f$ and $g$ agree?
+++ Ours
Suppose that the claim is false for $g$. The program $h_e$ gets a number $x$ and does two things side by side. It computes $f(x)$. And it runs $e$, and if $e$ stops, it computes $g(x)$. It gives out whatever arrives first. Where $f$ has an answer, $g$ has the same one, so it does not matter which arrives.

If $e$ does not stop, $h_e$ behaves like $f$, and the claim is true. If $e$ stops, it behaves like $g$, and the claim is false. So $M$, given the text of $h_e$, stops exactly if $e$ does *not* stop. Now run $M$ on $h_e$ and $e$ itself side by side. Exactly one of them stops, and then one knows whether $e$ stops. This would work for each $e$, and that is impossible.
:::

:::try part
Second half. The claim is true for the behaviour $f$. Show that it is true for some *finite part* of $f$, that is, for a program that gives finitely many of the answers of $f$ and otherwise none.
+++ A hint
Now $h_e$ is to behave like $f$ if $e$ does not stop, and like a finite part of $f$ if it does.
+++ Another hint
Given $x$, let $e$ run for $x$ steps.
+++ Ours
Suppose that it is false for all finite parts. Given $x$, the program $h_e$ runs $e$ for $x$ steps. If $e$ has not stopped by then, it computes $f(x)$. If $e$ has stopped, it computes for ever.

If $e$ does not stop, $h_e$ behaves like $f$. If $e$ stops after $s$ steps, $h_e$ gives answers only for numbers $x < s$, and they are those of $f$. That is a finite part. So again $M$ stops for $h_e$ exactly if $e$ does not stop, and this is impossible as before.

Both halves together are the law: the finite part is true, and by the first half each behaviour that contains it is true as well.
:::

:::try rice
Now let a method *always* come to an end and say yes or no, rightly, about a claim on the behaviour. Show that the claim is true for all programs or for none. Where have you seen this sentence?
+++ A hint
Consider the program that never gives any answer.
+++ Ours
Both the claim and its contrary can be confirmed. One of them is true for the box that never answers anything. By the first half, this one is true for each behaviour that contains its answers. It has none. So it is true for all.

[This is Rice's theorem](A:logic.diagonal.rice): about the behaviour of programs nothing can be decided, except for what holds for all or for none. And it is the law of the clean cut once more. The behaviours form a space that cannot be cut into two open parts, even for a simpler reason than the line. Each open part that contains the silent box contains all.
:::

One lamp was enough to carry a theorem about geometry into the world of programs. The words *near* and *far* have no meaning there. The words *can be confirmed* have.

:::answer 1
Answer again. **What is left of distance when only the open sets are kept?** What have the line and the programs in common?
:::

# The same dust
@ When do two worlds have the same open sets?

If one keeps only the open sets, then two worlds must count as the same if one can rename the points of one as points of the other, each used once, such that the confirmable claims of one become the confirmable claims of the other. Such a renaming is called a *homeomorphism*.

:::try stretch
Show that the whole line and the stretch of all numbers strictly between $-1$ and $1$ are the same in this sense. What has become of "$x$ and $y$ are at distance $5$"?
+++ A hint
You need a continuous increasing function from one to the other, with a continuous inverse.
+++ Ours
Take $y = \frac{x}{1 + |x|}$, with the inverse $x = \frac{y}{1 - |y|}$. Both are continuous, so open sets go to open sets in both directions.

The distance $5$ means nothing any more. Even "the world goes on without an end" means nothing: the line is endless, and the stretch has the length $2$.
:::

This is still harmless. One has stretched a rubber band, and the order of the points has stayed. Much more can happen.

Here are three worlds. In the first live the fractions, on their line, with the usual distance. In the second live the *pairs* of fractions, in the plane. In the third live the whole numbers, with a distance of a strange kind: two different numbers $a$ and $b$ are at the distance $\frac1n$, where $n$ is the greatest number such that $a - b$ can be divided by $1 \cdot 2 \cdot 3 \cdots n$. So two numbers are near to each other if their difference can be divided by very much.

:::try progressions
Show that the third world has a distance that deserves the name: the way from $a$ to $c$ is never longer than the way over $b$. What do you learn about a number by finitely many looks there? Is there a number with no other ones near to it?
+++ A hint
If $a - b$ and $b - c$ can be divided by $1 \cdot 2 \cdots n$, what about $a - c$?
+++ Ours
Let $n$ be the smaller of the two numbers that belong to $a - b$ and to $b - c$. Then both differences can be divided by $1 \cdot 2 \cdots n$, and so can their sum $a - c$. So the distance from $a$ to $c$ is at most $\frac1n$, the *longer* of the two other ones. That is even more than was asked. (If two of the three numbers are equal there is nothing to show.)

A look tells you the remainder of the number on division by $1 \cdot 2 \cdots n$, for some $n$. So one learns on which day of the week the number falls, whether it is even, what its last thousand digits are, but never how large it is.

No number is alone. As near to $a$ as you like lies $a + 1 \cdot 2 \cdots n$.
:::

A line, a plane, and a world in which $0$ and $1 \cdot 2 \cdots 100$ are close neighbours. They look as different as can be. In 1920 Wacław Sierpiński found that *to finite looks they are all the same*.

:::law Only one dust
Let a world have infinitely many points that can be numbered $x_1, x_2, x_3, \dots$ Let it have a distance, and let there be no lonely point: as near as one likes to each point there are others. Any two such worlds have the same open sets, after a suitable renaming of the points.
:::

:::piece twins
:::

*Go through the fractions on the line, and watch the partner in the plane.* How are the partners found? Each point gets an address, and the address says everything that finite looks can say.

Begin with the point number $1$, which is called the *head*. Around it lay smaller and smaller balls, such that each region around the head contains all of them from some number on. What lies outside the first ball is the first ring, what lies in the first ball and outside the second one is the next ring, and so on. So the rest of the world falls into rings. Each ring that is not empty becomes a province: the first province, the second, the third, and so on.

:::try rings
Choose the radii of the balls in such a way that each ring can be told from the rest by finite looks: it is open, and all the rest is open as well. Why is this possible here and not on the full line? And why are infinitely many rings not empty?
+++ A hint
How many distances from the head occur?
+++ Ours
The points can be numbered, so the distances from the head can be numbered too. But no list contains all numbers of a stretch, however short. So between any two positive numbers there is a radius $r$ that no point has as its distance from the head. Then "nearer than $r$" and "farther than $r$" are contraries of each other, and both can be confirmed. So the ball can be cut off cleanly, and so can each ring between two such balls. On the full line each radius occurs as a distance, and there is no clean cut at all.

There are points other than the head in each ball, as the head is not lonely. Each of them lies outside some smaller ball. So infinitely many rings contain points.
:::

Now go on. In each province the head is *the point with the smallest number* in it. The rest of the province falls into provinces of its own, again in such a way that they shrink to the head. This works as before, because a province has no lonely points: it is open, and as near as one likes to each of its points there are others. So one gets provinces of provinces, without end.

:::try address
Show that each point is the head of the whole world or of some province, after finitely many steps. So each point has an address, such as $3, 1, 4$: in the third province, there in the first, there in the fourth, and there it is the head. Which addresses occur?
+++ A hint
As long as the point number $k$ is not the head, what do you know about the number of the head?
+++ Ours
Follow the point with the number $k$ into the provinces. If it is not the head of a province in which it lies, then the head has a smaller number than $k$. The heads on the way are all different, for a head does not belong to any of the smaller provinces. There are only $k - 1$ smaller numbers. So after at most $k - 1$ provinces the point is the head itself.

All finite lists of positive whole numbers occur, each exactly once. For each province has a first, a second, a third province and so on, and each has one head. The head of the whole world has the empty address.
:::

The addresses are the same for the line, the plane and the strange whole numbers. So we have a renaming. (In the picture the provinces are stretches and rectangles in place of rings. All that matters is that they can be cut off cleanly and shrink to the head.) It remains to see that the open sets can be read from the addresses alone.

:::try nearby
Let the point $p$ have the address $w$. Show: a set that contains $p$ also contains all points that are near enough to $p$, exactly if it contains all points whose addresses begin with $w, n$, for all $n$ from some number on.
+++ A hint
The provinces $w,1$ and $w,2$ and so on shrink to $p$. And what about the points outside the province $w$?
+++ Ours
Let the set contain a ball around $p$. The provinces of $p$ shrink to $p$, so from some number on they all lie in this ball.

Let it contain $p$ and all provinces $w, n$ with $n > N$. The province $w$ is open. Take away from it the provinces $w, 1$ up to $w, N$. Their contraries are open, so an open set remains. It consists of $p$ and of the provinces $w, n$ with $n > N$. So it contains a ball around $p$, and it lies in our set.
:::

So "open" can be said without the distance, in terms of addresses only, and in the same way in all three worlds. The law is proved. [The library has it with another proof](A:top.characterisations.rationals), which begins with the dust of Cantor.

Consider what has been lost. The line of the fractions has one direction and the plane has two, and nobody can find this out with finite looks at fractions. The full line and the full plane can be told apart: take out one point, and the line falls into two open parts, while the plane does not. But in the dust everything can be cut anyway.

# Can the holes be filled?
@ Is a world whole, or does it only need a better ruler?

The fractions have holes. The numbers $1, \ 1.4, \ 1.41, \ 1.414, \dots$ come nearer and nearer to each other, and among the fractions there is nothing to which they come. A world with a distance is called *complete* if this does not happen: whenever the points of a sequence come as near to each other as one likes, from some place on, there is a point to which they tend.

But who says that the fault lies with the fractions? It may lie with the ruler.

:::try rim
The stretch of all numbers strictly between $-1$ and $1$ is not complete: $0.9, \ 0.99, \ 0.999, \dots$ runs out at the rim. Find another distance on the same stretch that has the same open sets and is complete.
+++ A hint
You have seen that the stretch is the same as the whole line.
+++ Ours
Let the distance of two points be that of their partners on the whole line: $|x - y|$, where the points are $\frac x{1 + |x|}$ and $\frac y{1 + |y|}$. The open sets are the same, and the line is complete. With the new ruler $0.9, 0.99, 0.999, \dots$ lie at $9, 99, 999, \dots$ They no longer come near to each other. The rim is still missing, but now it is infinitely far away.
:::

So *complete* is not a word about the open sets. It is a word about the ruler. The right question is this one: is there *some* ruler for these open sets with which the world is complete?

:::piece ruler
:::

*Take out the point $0$, and turn the knob.* The new ruler adds to the usual distance something that grows beyond all bounds near the hole. The hole is not filled. It is moved away.

:::try hole
Take the line without the number $0$. Let the new distance be $|x - y| + \left|\frac1x - \frac1y\right|$. Show that it has the same open sets and that it is complete. Now take out two points.
+++ A hint
If the $x_n$ come near to each other in the new distance, what do the numbers $\frac1{x_n}$ do?
+++ Ours
*The same open sets.* If points tend to $x \neq 0$ in the usual sense, then $\frac1{x_n}$ tends to $\frac1x$, so the new distance tends to $0$ too. Conversely, the usual distance is never greater than the new one. So the two distances have the same sequences with the same limits, and so the same open sets.

*Complete.* Let the $x_n$ come as near to each other as one likes in the new distance. Then this holds for the $x_n$ and for the numbers $\frac1{x_n}$ in the usual distance. So the $\frac1{x_n}$ stay below some bound, and the $x_n$ stay away from $0$. They have a limit on the full line, this limit is not $0$, and they tend to it in the new distance as well.

For two holes $p$ and $q$ add one such piece for each: $\left|\frac1{x-p} - \frac1{y-p}\right|$ and $\left|\frac1{x-q} - \frac1{y-q}\right|$.
:::

And now be bold. Take out *all fractions*. What remains is full of holes, in each stretch infinitely many.

:::law The irrational numbers can be made whole
The irrational numbers have a distance that gives the usual open sets and is complete.
:::

*Proof.* Number the fractions: $q_1, q_2, q_3, \dots$ For each $n$ let $s_n(x, y) = \left|\frac1{x - q_n} - \frac1{y - q_n}\right|$, but if this is more than $1$, take $1$ in its place. The new distance is
$$|x - y| + \tfrac12 s_1(x, y) + \tfrac14 s_2(x, y) + \tfrac18 s_3(x, y) + \dots$$
This is a distance. For each $s_n$ the way over a third point is never shorter: that is clear before the cut at $1$, and if one of two parts is cut to $1$, their sum is at least $1$. If points tend to an irrational $x$ in the usual sense, each $s_n$ tends to $0$. Since the far members of the sum are together as small as one likes, the new distance tends to $0$ too. And it is at least the usual distance. So the open sets are the same. If points $x_k$ come near to each other in the new distance, they do so in the usual one, and they have a limit $x$ on the line. For each $n$ the numbers $s_n(x_k, x_l)$ become small as well. So the $\frac1{x_k - q_n}$ stay below a bound, and $x$ is not $q_n$. So $x$ is irrational, and it is the limit in the new distance too. $\square$

No hole can be reached any more. The points of a sequence that runs to a hole do not come near to each other, whichever hole it is. And each hole has less weight in the sum than the one before, so that all of them fit in. Surely one can do the same for the fractions, and move away the irrational numbers?

:::try broken
Where does the proof break down for the fractions?
+++ Ours
One would have to take out the irrational numbers, and they cannot be numbered. There is no $s_1, s_2, s_3, \dots$ that takes care of all of them.

That is not yet a proof that it is impossible. Perhaps another idea would work.
:::

:::law The fractions cannot be made whole
No distance that gives the fractions their usual open sets is complete.
:::

:::try fractions
Prove it. Let $d$ be any distance with the usual open sets, and number the fractions $q_1, q_2, \dots$ Find points that come near to each other in $d$ and have no limit among the fractions.
+++ A hint
Run away from all fractions, one after the other.
+++ Another hint
Choose balls in the sense of $d$, each in the one before. The $n$-th shall keep away from $q_n$ and be smaller than $\frac1n$.
+++ Ours
Choose a fraction $p_1 \ne q_1$ and around it a ball in the sense of $d$ with a radius $r_1 \le 1$ that is less than $d(p_1, q_1)$. So $q_1$ is not in it, not even at the rim.

If the ball around $p_n$ with the radius $r_n$ is chosen, it is open. In the usual sense no fraction is lonely, so the ball contains a fraction $p_{n+1}$ that is not $q_{n+1}$. Around it choose a ball with a radius $r_{n+1} \le \frac1{n+1}$ that is less than $d(p_{n+1}, q_{n+1})$, and also less than $r_n - d(p_n, p_{n+1})$. Then it lies in the ball before.

From the number $n$ on all $p_k$ lie in the $n$-th ball. So they come as near to each other as one likes. Suppose that they had a limit. It is a fraction, so it is $q_n$ for some $n$. But all $p_k$ with $k \ge n$ have a distance less than $r_n$ from $p_n$, and so the limit has at most the distance $r_n$. And $q_n$ is farther away than that. This is a contradiction.
:::

So here is something that the open sets know after all. Fractions and irrational numbers lie equally thick on the line, both have holes in each stretch, both can be cut everywhere. Yet *one of these dusts has only a bad ruler, and the other one has real holes*.

What is the difference, in terms of looks? "$x$ is irrational" means: $x \neq q_1$, and $x \neq q_2$, and $x \neq q_3$, and so on. Each of these claims is confirmable. So it is a list of confirmable claims, joined by *and*. Pavel Alexandrov proved that this is the whole truth: [a part of the line can be made complete with its own open sets](A:top.metrisation.polish) exactly if it is described by such a list.

:::try ever
"$x$ is a fraction" cannot be written as an endless list of confirmable claims joined by *and*. Derive this from what you have, and say in words what it means for someone who looks at $x$.
+++ A hint
Use Alexandrov's theorem, or the theorem that no endless sequence of closed sets without a stretch fills the line.
+++ Ours
If it could, then by Alexandrov's theorem the fractions would have a complete distance with their usual open sets. They have none.

For the looker: let somebody have infinitely many tests. Each of them comes to an end if $x$ passes it. Then the numbers that pass *all* tests cannot be exactly the fractions. For the irrational numbers there is such a series of tests: is $x$ different from $q_1$, is it different from $q_2$, and so on.
:::

:::answer 2
Answer a third time. **What is left of distance when only the open sets are kept?** Name something that is lost, and something that looked as if it were lost and is not.
:::

# An instrument that rounds down
@ Is there a distance behind every kind of looking?

So far there was always a distance somewhere, and we have asked what remains of it. Turn the question round. Somebody gives you a way of looking. Must there be a distance behind it?

Think of a display that cuts off. It shows $2.99$ for $2.999$, and $3.00$ for $3$. So it never shows too much. If it shows $3.00$, then the number is at least $3$, and it is less than $3.01$. Now imagine an instrument of this kind that can be set to any scale: for each number $a$ and each small $h > 0$ it can tell you, if this is so, that $a \le x < a + h$.

:::piece display
:::

*Let the points run to $3$ from the right and from the left.* From the right they come nearer and nearer. From the left they never arrive. However close $2.999\dots9$ is to $3$, the instrument sees at the first look that it is not yet there.

So the confirmable claims are now these: with each $x$ they hold for all numbers from $x$ up to some $x + h$ with $h > 0$. The numbers with these open sets are called the *Sorgenfrey line*, after Robert Sorgenfrey, who used it in 1947.

:::try cuts
Show that with this instrument both "$x \ge 3$" and "$x < 3$" are confirmable. So has the law of the clean cut become false? And have we found the gate that always decides?
+++ Ours
If $x \geq 3$, then all numbers from $x$ to $x + 1$ are at least $3$. If $x < 3$, then all numbers from $x$ up to $x + h$ are less than $3$, where $h = 3 - x$. So both are confirmable.

The law spoke of the usual looks. Its proof fails at the last step: if the claim is true for $c$, it need be true only for numbers a little to the *right* of $c$. With the new looks each stretch can be cut everywhere.

As for the gate, the instrument itself is the gate. It has to find out whether $x \ge 3$, for an $x$ that lies exactly at $3$ or just before it. If it is a thing that works continuously, it is as late as the ball on the ridge. We have only assumed that somebody has solved the problem for us.
:::

Is there a distance $d$ on the numbers, perhaps a very strange one, whose small balls give exactly these open sets? It would have to make $3$ and $3.01$ near neighbours and $2.99$ a stranger to $3$. That sounds impossible, since a distance is the same in both directions. But each of the two points may judge by a measure of its own: "near enough to be to the right of $3$" can be a much smaller distance than "near enough to be to the right of $2.99$". So it is not so easy.

:::law No distance rounds down
There is no distance on the numbers for which the open sets are those of the instrument that rounds down.
:::

:::try distance
Prove it. Suppose that $d$ is such a distance. For each $x$ there is a whole number $m$ such that all points nearer to $x$ than $\frac1m$ lie at $x$ or to the right of it. Use the fractions to give each number $x$ a name, and show that there are too few names.
+++ A hint
Near to $x$, in the sense of $d$, there is a fraction.
+++ Another hint
As a name take a pair: the number $m$, and a fraction $q$ with $d(x, q) < \frac1{2m}$. What if two numbers had the same name?
+++ Ours
The ball around $x$ with the radius $\frac1{2m}$ is open, so it contains all numbers from $x$ up to some $x + h$, and among them a fraction $q$. Give $x$ the name $(m, q)$.

Suppose that $x < y$ have the same name $(m, q)$. Then $d(x, y) \le d(x, q) + d(q, y) < \frac1{2m} + \frac1{2m} = \frac1m$. So $x$ is nearer to $y$ than $\frac1m$. By the choice of $m$ for $y$, the number $x$ lies at $y$ or to the right of it. But $x < y$.

So different numbers have different names. But the pairs of a whole number and a fraction can be numbered, and the real numbers cannot. This is a contradiction.
:::

It is worth seeing what was used. Near each point there is a fraction, so a list that can be numbered comes near to everything. With a distance, such a list always gives a list of open sets from which all open sets can be put together: the balls around the points of the list with the radii $1, \frac12, \frac13, \dots$ The instrument that rounds down has no such list: it would need for each number $x$ a set that contains $x$ and nothing to the left of it, and these sets are all different, as $x$ is the smallest number in its set. *It can be explored with a list of points, but not described with a list of claims.* With a distance the two would go together.

:::read R:dev.top.base.construct.countable-lists | What a numbered list of open sets is good for
:::

:::try decimal
The real display in the shop is more modest. It cuts off after a certain number of decimals, and one can only choose how many. So it tells you, for some finite decimal $a$ with $n$ places, that $a \le x < a + \frac1{10^n}$. Find a distance that gives exactly the open sets of this display.
+++ A hint
When do two numbers look the same for a long time?
+++ Ours
Let $x \neq y$ be two numbers. Let the distance be $1$ if their whole parts are different, where the whole part is the greatest whole number that is not above the number. Otherwise let it be $\frac1{10^n}$, where $n$ is the place of the first decimal in which they differ. (The decimals are those of what remains above the whole part, and never nines only from some place on.) If $x$ and $y$ agree up to the place $n$, and $y$ and $z$ too, then $x$ and $z$ do as well. So it is a distance. All points nearer to $x$ than $\frac1{10^n}$ are those that show the same as $x$ up to the place $n$. That is one look.

Here the display prefers the finite decimals. At $3$ it cuts sharply, and at $\frac13$ it behaves as the usual looks do. There are only as many sharp places as one can number, and a distance can cope with that. With a sharp cut at *every* number, while the numbers to the right still come as near as one likes, no distance can.
:::

So the world of looks is wider than the world of distances. Distances lead to open sets, and one cannot go back: from one list of confirmable claims there may be many ways back to a distance, and from another one there is none.

# Your turn
@ Can you use the looks by yourself?

Here are four problems. They need nothing new.

:::try jumps
**Where a function may be calm.** A function $f$ gives a number $f(x)$ for each number $x$. It may jump as it likes. Show that the points at which $f$ is continuous are described by an endless list of confirmable claims joined by *and*. So is there a function that is continuous at each fraction and at no other number? Find one that is continuous at each irrational number and at no other one.
+++ A hint
Say for each $n$: near $x$ the values of $f$ differ from each other by less than $\frac1n$.
+++ Another hint
For the last question let $f\left(\frac pq\right)$ depend on $q$.
+++ Ours
Let $A_n$ be the claim: there is an $r > 0$ such that any two values of $f$ at numbers nearer to $x$ than $r$ differ by less than $\frac1n$. If it is true for $x$, it is true for every $y$ nearer to $x$ than $r$, for a small ball around $y$ lies in the ball around $x$. So $A_n$ is confirmable. And $f$ is continuous at $x$ exactly if all $A_n$ are true for $x$.

"$x$ is a fraction" is not described by any such list. So no function is continuous exactly at the fractions.

The other way round it works. Let $f(x) = 0$ for irrational $x$, and $f\left(\frac pq\right) = \frac1q$ for a fraction in lowest terms with $q > 0$. At a fraction there is a jump, since irrational numbers with the value $0$ are as near as one likes. Near an irrational $x$ there are, within the distance $1$, only finitely many fractions with $q \le n$. Keep away from these, and all values are less than $\frac1n$. So $f$ is continuous at $x$. [Both halves stand in the library](A:ana.cont.continuous-at-irrationals).
:::

:::try referees
**As many answers as you like.** For the numbers from $0$ to $1$ there are finitely many or even infinitely many possible verdicts. Each verdict is allowed for the numbers of an open set, and for each number at least one is allowed. Show that there is a number $n$ such that after $n$ looks one can always name a verdict that is allowed. Then show that this can fail for the whole line.
+++ A hint
Suppose that for each $n$ there is a number $x_n$ for which $n$ looks may not be enough. Some of the $x_n$ crowd together.
+++ Ours
We claim that there is a $\delta > 0$ such that for each $x$ one verdict is allowed for all numbers (from $0$ to $1$) that are nearer to $x$ than $\delta$. Then take $n$ with $\frac2{10^n} \le \delta$. All numbers that are possible after the $n$-th look lie nearer to $x$ than $\frac2{10^n}$. So one verdict is allowed for all of them, and one can name it without knowing $x$.

Suppose that there is no such $\delta$. Then for each $n$ there is an $x_n$ for which $\delta = \frac1n$ fails. By halving the stretch again and again one finds a number $c$ such that each stretch around $c$ contains $x_n$ for infinitely many $n$. Some verdict is allowed for $c$, and then for all numbers nearer to $c$ than some $r$. Choose $n$ with $\frac1n < \frac r2$ and $|x_n - c| < \frac r2$. All numbers nearer to $x_n$ than $\frac1n$ are nearer to $c$ than $r$. So this verdict would do for $x_n$, a contradiction.

On the whole line let there be a verdict for each number $c$, allowed for the numbers strictly inside a stretch of the length $\frac1{1 + |c|}$ with its middle at $c$. So for each number at least one verdict is allowed. Let $n$ looks show the number $10^n$ each time. Then all numbers less than $\frac1{10^n}$ away from $10^n$ are possible, and they fill a stretch of the length $\frac2{10^n}$. A verdict allowed for all of them would have a $c$ above $10^n - 1$, and its stretch is shorter than $\frac1{10^n}$. So no verdict is safe, and this is so for every $n$.
:::

:::try inside
**Everything is in the dust.** A world has points that can be numbered, and a distance. It may have lonely points, or even only such. Show that it has the same open sets as some part of the fractions. Here the open sets of a part are what the open sets of the whole leave in it.
+++ A hint
Make a larger world without lonely points.
+++ Ours
Let $X$ be the world. Take all pairs $(x, q)$ of a point $x$ of $X$ and a fraction $q$, with the distance $d(x, x') + |q - q'|$. They can be numbered, and no pair is lonely, since $(x, q')$ is near to $(x, q)$ if $q'$ is near to $q$. If $X$ has at least one point, there are infinitely many pairs. So by the law of the one dust the pairs are the same as the fractions. The pairs $(x, 0)$ are a part of them, and this part has the distances of $X$. Its partners among the fractions are the part that we look for. If $X$ is empty, take the empty part.

So every table of distances between numbered points, however it was made, can be laid on a line so that what is confirmable stays confirmable. Only the distances themselves are lost.
:::

:::try below
**What is known only from below.** You measure a winding path with straight strings from stake to stake, and put in more and more stakes. At each time you know a number that the true value surely exceeds, and these numbers come as near to the true value as one likes, but nobody tells you how near they are. So the confirmable claims about the value $x$ are "$x > a$", for each number $a$, and besides them only the claim that is always true and the one that is never true. Which functions $f$ from numbers to numbers can be passed on, that is, for which $f$ is each confirmable claim about $f(x)$ a confirmable claim about $x$?
+++ A hint
Let $x < y$. Each claim that is confirmable and true for $x$ is true for $y$.
+++ Ours
Exactly those with two properties. They never fall: for $x < y$ we have $f(x) \le f(y)$. And what they reach at $x$ they have nearly reached before: if $f(x) > b$, then already $f(y) > b$ for some $y < x$.

Let $f$ be passed on. If $x < y$ and $f(x) > f(y)$, take $b = f(y)$. The claim "$f(x) > b$" would be true for $x$ and false for $y$, but each confirmable claim that is true for $x$ is true for all greater numbers. So $f$ never falls. And "$f(x) > b$" must be one of the claims "$x > a$" or always true or never true. In each of these cases, if it is true for $x$, then also for some smaller $y$.

Conversely, let $f$ have both properties. The set of all $x$ with $f(x) > b$ contains with each number all greater ones, and some smaller one as well. So it is empty, or the whole line, or it has a lower end $a$ that does not belong to it. Then it is the set of all $x > a$.

So one may double the value or round it up to a whole number. One may not change its sign, nor round it *down*. Rounded down, $x = 3$ gives $3$, but from below one will never know more than that $x$ exceeds $2.999\dots9$.
:::

## Still open

The dust of the fractions has a remarkable property. Take away any one point, or the half of it to the left of $0$: what remains is again the same dust. But keep only the whole numbers in it, and they are all lonely. So not every infinite part of the fractions is the same as the fractions.

Is there a world in which this always happens? It should have more points than one can number. For any two of its points there should be two open sets without common points, one around each. Not every set of points should be open. And *each* part with as many points as the whole should have the same open sets as the whole, after a renaming. Juris Steprāns asked this in Toronto, and such a world is called a [Toronto space](https://en.wikipedia.org/wiki/Toronto_space). It stands in a list of [open problems of topology from 1990](https://archive.org/details/openproblemsinto0000unse/page/15). It is known that there is none with the smallest uncountable number of points if [the continuum hypothesis](https://doi.org/10.1016/j.topol.2013.11.009) holds. In general we have not found an answer, neither a world of this kind nor a proof that there is none.

:::answer 3
**What is left of distance when only the open sets are kept?** Answer for the last time. What do the open sets know, what have they forgotten, and where was there never a distance?
:::

:::ours
**Our answer.** What is left is what one can find out by finitely many looks. An open set is a claim that has a proof after some look whenever it is true. So the rules for open sets need not be learned. Any number of claims may be joined by *or*, since one proof is enough, and only finitely many by *and*, since one cannot wait for infinitely many.

Much is forgotten. How far, how large, how quickly, all this is gone. The fractions on a line, the pairs of fractions in a plane and the whole numbers with their remainders become the same dust. Whether a world is complete cannot be said either, for it may depend on the ruler.

But not everything that one would think is forgotten. That a line cannot be cut cleanly is still there, and so no gate that treats equal cases equally can always decide in time. That the fractions have real holes, and the irrational numbers only a bad ruler, is still there too. One sees it by asking not whether this ruler is complete but whether any ruler is.

And the looks reach farther than the rulers. A lamp that may come on, a program that may answer, an instrument that rounds down: there one can say what can be confirmed, and no distance stands behind it.
:::

:::found
- Why any number of open sets have an open union, and only finitely many surely an open intersection
- That a gate with two outcomes that treats equal cases equally is not always finished in time, and why computers work all the same
- That whoever may read a program can confirm no more about its behaviour by a general method than one who only watches it
- That the fractions of the line and of the plane are the same dust, and how to find the partner of each point
- A ruler with which the irrational numbers are complete, and a proof that the fractions have none
- A way of looking at numbers behind which there is no distance
:::
