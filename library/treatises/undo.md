---
title: No way back
question: What is the best one can do when a step cannot be undone?
subject: Category theory
treatise: adjunction
needs: >-
  Sets, subsets and maps between sets, and what it means that a map can be undone.
---

A board of cells, with at least two rows, and some of the cells are painted. *Paint others, or wipe them out.*

[[house|This figure]] [[any|Another one]]

From a choice of columns one easily gets a figure: paint the chosen columns from top to bottom. This step loses nothing, for the columns can be read off again. But not every figure arises like that. A house does not consist of full columns. For such a figure there is no way back. So which columns belong to it?

There is no right answer. But there are two best ones.

[[over|Cover it]] [[under|Fit into it]]

One can cover the figure with as few full columns as possible. For this one needs every column in which *some* cell is painted. Or one can look for the most full columns that fit into the figure. Those are the columns in which *every* cell is painted.

So two of the most common words of our language are the two best ways back over a step that has no way back. What they have in common with round numbers, with the animals that lay eggs, with a rubber band, with words, and with the rule $(a+a')\cdot b=a\cdot b+a'\cdot b$, can be said in a few words. **A step that cannot be undone may have a best answer from above and a best answer from below. If it has one, the word "best" already says that there is only one, that it respects the order, and how it deals with "and" and "or".**

## One sentence
@ What does "best" mean?

Let $S$ be a set of columns, and write $S{\uparrow}$ for the figure that consists of the full columns $S$. For a figure $A$ let $\operatorname{some}(A)$ be the columns with some painted cell. When do the columns $S$ cover the figure? Exactly if all columns with a painted cell are among them:
$$\operatorname{some}(A)\subseteq S\iff A\subseteq S{\uparrow}.$$
And when do they fit into it? Exactly if they are among the wholly painted ones:
$$S\subseteq\operatorname{every}(A)\iff S{\uparrow}\subseteq A .$$

On the left one compares sets of columns, and on the right figures. Nothing in this depends on columns. So take any two worlds in which things can be compared, $p\le q$, with three rules: $p\le p$; if $p\le q$ and $q\le r$, then $p\le r$; and if $p\le q$ and $q\le p$, then $p=q$. Let $G$ be a step from the second world to the first that respects the order. *A best answer from above* is a way $F$ from the first world to the second such that for all $p$ and $q$
$$F(p)\le q\iff p\le G(q).$$
On the board $p$ is a figure and $q$ a set of columns, $\le$ is $\subseteq$, and $G$ paints full columns. Then $F$ is "some". *A question on this side is answered on that side.* From below it is the same with all signs turned round, $q\le F(p)\iff G(q)\le p$, and this is "every".

[[either|Red or blue]] [[common|Red and blue]] [[first|Paint in red]] [[second|Paint in blue]]

[[#laws]]Four things follow from this sentence.

- *There is only one best answer.* If $F'$ does the same, then $F'(p)\le q$ and $F(p)\le q$ hold for the same $q$. One of them is $q=F(p)$, so $F'(p)\le F(p)$. In the same way $F(p)\le F'(p)$.
- *It really is an answer.* Put $q=F(p)$ into the sentence. The left side is true, and so $p\le G(F(p))$. And if any $q$ has $p\le G(q)$, then $F(p)\le q$. So $F(p)$ is the least $q$ with $p\le G(q)$.
- *It respects the order.* If $p\le p'$, then $p\le p'\le G(F(p'))$, and so $F(p)\le F(p')$.
- *From above, "or" may be taken apart.* If there is a least thing above $p$ and $p'$, call it $p\vee p'$. For figures it is the two together. Now $F(p\vee p')\le q$ says that $p\vee p'\le G(q)$, that is, $p\le G(q)$ and $p'\le G(q)$. This says that $F(p)\le q$ and $F(p')\le q$. So $F(p\vee p')$ is the least thing above $F(p)$ and $F(p')$. {best}

So the columns in which some cell is red or blue are the columns with some red cell and those with some blue one. For "red and blue" it can go wrong. *Look at the picture:* a column may have a red cell and a blue cell, and none that is both. From below everything is turned round. "Every" may be taken apart at "and", but not at "or".

[[#ruler]]To round a number is to give a best answer too. Take a real number $x$ and look for a whole one. From above there is $\lceil x\rceil$, the least whole number that is not below $x$, and from below $\lfloor x\rfloor$:
$$\begin{aligned}\lceil x\rceil\le n&\iff x\le n,\\n\le\lfloor x\rfloor&\iff n\le x .\end{aligned}$$
Here is a small gain. Whoever wants to know how many full years there are in $x$ months may first forget the days, that is, round $x$ down to full months. Is it still right after division by $12$? Let $m$ be a positive whole number. For all whole $n$
$$\begin{aligned}n\le\Bigl\lfloor\tfrac{\lfloor x\rfloor}m\Bigr\rfloor&\iff mn\le\lfloor x\rfloor\\&\iff mn\le x\iff n\le\Bigl\lfloor\tfrac xm\Bigr\rfloor .\end{aligned}$$
So both numbers have the same whole numbers below them, and they are equal. {round} The reason is general. There were two steps, from $n$ to $mn$ among the whole numbers, and from there to the real numbers. *Two steps in a row have as their best answer the two best answers in a row, the last step first.* For if $G_1$ comes first and then $G_2$, then $F_1(F_2(p))\le q$ says that $F_2(p)\le G_1(q)$, and this says that $p\le G_2(G_1(q))$.

## What they have in common
@ How does one get from things to a concept?

For whole numbers and for columns there were best answers. There is a large class of steps for which there always are, and each of them comes from a table.

[[none|Nobody]] [[all|All]] [[back|Take in all who have it too]]

Here are eight animals and six properties. *Choose some animals.* The duck and the frog have in common that they lay eggs and have a backbone. Now ask the other way round: who lays eggs and has a backbone? The duck, the frog, and besides them the penguin, the platypus and the salmon, although nobody had named them.

[[#galois]]For a set $A$ of animals let $A'$ be the properties that all of them have. For a set $B$ of properties let $B'$ be the animals that have all of them. Then
$$B\subseteq A'\iff A\subseteq B' ,$$
for both say the same: every animal in $A$ has every property in $B$. That is our sentence again. Only here more on one side means less on the other, for the more animals one takes, the less they have in common. So let us read the order of the sets of properties backwards, and let $B\le C$ mean that $B$ contains $C$. Now the sentence says $A'\le B\iff A\subseteq B'$. So $A\mapsto A'$ is the best answer from above to the step $B\mapsto B'$.

Everything we know holds here at once. The return brings back at least the ones that set out, $A\subseteq A''$. And what two groups $A_1$ and $A_2$ of animals have in common when they are together is what both the one and the other have in common, $(A_1\cup A_2)'=A_1'\cap A_2'$.

[[#thrice]]*Go, come back, and go again: the third way brings nothing new.* This too holds for all best answers from above. From $p\le G(F(p))$ follows $F(p)\le F(G(F(p)))$. The other way round, $G(q)\le G(q)$ gives $F(G(q))\le q$ for each $q$, and so also for $q=F(p)$. So
$$F(G(F(p)))=F(p).$$ {thrice}
In the table: whoever has taken in the penguin, the platypus and the salmon finds the same two properties in common as before, and no animal is added.

So the journeys lead to pairs of a set of animals and a set of properties that determine each other. In the table these are the full rectangles, with rows and columns in any order, that one cannot enlarge by a row or a column. There are $16$ of them here, if one also counts all eight animals, which have nothing in common, and all six properties, which nobody has. That is a good meaning of the word *concept*. The logic of Port-Royal, a French textbook of 1662, already distinguishes what a concept contains, its properties, and what falls under it. If a concept contains all that another one contains, and something besides, then less falls under it.

## A rubber band
@ Why does it go round a thing, but not into it?

The table may be infinite. Now its rows are the points of a plane, and its columns are the half-planes. (A half-plane is all that lies on one side of a line, and the line belongs to it.) A mark says that the point lies in the half-plane. *Put in some pins.*

[[pins|Other pins]]

[[#hull]]Make the same journey as with the animals. Go from the pins to all half-planes that contain all of them, and from these back to all points that lie in every one. For finitely many pins that are not all on one line, this gives the polygon that a rubber band makes round them. For the polygon is what the half-planes along its sides have in common, and each of these contains all pins. So nothing else can come back. And a half-plane that contains two points contains all that lies between them. The corners of the polygon are pins. So if the half-plane contains all pins, it contains the sides of the polygon, and then also the inside, for each point there lies between two points of the sides. {hull}

We say that a figure *has no dent* if with any two points it contains all that lies between them. The usual word is *convex*. A half-plane has no dent, and what several figures without dents have in common has none either. And of the half-planes we have used only this. So every figure without a dent that contains the pins contains the polygon. The rubber band finds the least one.

[[#inner]]And from the other side? Take a figure with the shape of an L, and look for the largest figure without a dent inside it. There is the upright bar, over the whole height, and it cannot be enlarged: from a new point beside it, the line to the far end of the bar would leave the figure at the corner of the L. There is the lying bar, over the whole width, and it cannot be enlarged either, for the same reason. Neither of them contains the other. *So there is no best answer.*

What is the difference? Let there be a board, and on it certain *allowed* figures.

**Each figure is contained in a least allowed one exactly if the common part of allowed figures is always allowed**, of however many. (The whole board counts as the common part of no figures.)

*Proof.* If common parts are allowed, take the common part of all allowed figures that contain the given one. It contains it, it is allowed, and it is the least. The other way round, let $r$ be the common part of some allowed figures, and let $F(r)$ be the least allowed figure that contains $r$. Each of the given figures is allowed and contains $r$. So it contains $F(r)$. Then $F(r)$ also lies in their common part $r$, and so $r=F(r)$ is allowed. $\square$ {allowed}

For the largest allowed figure inside, one needs in the same way that allowed figures can always be put together. (No figures put together give the empty one, so this has to be allowed too.) Figures without dents can be intersected, but not put together. Therefore the one answer exists and the other does not. And so it is for every step $G$ that respects the order and [starts in an order in which all common parts exist](/atom/cat.adjunction.posets). It has a best answer from above exactly if it keeps all common parts.

## Letters
@ What if there are many ways from one thing to another?

So far there was a way from $p$ to $q$ or there was none, $p\le q$ or not. Between sets there are many maps. What becomes of the sentence?

Let us take a step that forgets something. We call $M$ a *monoid* if its elements can be chained: $x$ and $y$ give an element $xy$, with $(xy)z=x(yz)$, and there is an element $1$ with $1x=x=x1$. The numbers with addition are one, and $1$ is the zero there. The motions of the plane that mirror nothing, made of steps and turns, are one too. To chain them is to carry out one after another, each as seen from the place to which the last has led.

Now forget how one chains, and keep only the set $U(M)$ of the elements. There is no way back. Even two elements can be chained in different ways, so that chaining $x$ with itself gives $1$, or so that it gives $x$ again. But what is the best that one can make of a mere set?

[[square|A square]] [[stairs|Stairs]] [[clear|The empty word]]

[[#free]]Words. Take the set $S$ as an alphabet, and let $W(S)$ be all finite words in these letters, the empty word among them. To chain is to write one after the other, and the empty word is the $1$. Nothing holds here that need not hold.

In the picture there are three letters, and each stands for a motion. *Press some.* As soon as one knows what the letters mean, one knows what every word means. That is a general law. If each letter $s$ is given a value $f(s)$ in a monoid $M$, there is exactly one way to give values to all words so that chains go to chains and the empty word goes to $1$:
$$s_1s_2\cdots s_n\;\mapsto\;f(s_1)f(s_2)\cdots f(s_n).$$
A map between monoids that respects chains and the $1$ is called a *homomorphism*. So we have
$$\begin{gathered}\text{homomorphisms }W(S)\to M\\\updownarrow\\\text{maps }S\to U(M).\end{gathered}$$ {words}

This is the old sentence. On the left is $W(S)$, on the right $U(M)$, and in place of "exactly if" there stands a matching of the ways on the one side with those on the other. If one goes on from $M$ to another monoid, or comes to $S$ from another alphabet, the matching goes along with it: if a homomorphism is followed by another one $h$, its partner is followed by $h$ too. When all this holds, one says that $W$ is *left adjoint* to $U$, and $U$ *right adjoint* to $W$. A best answer from above is a left adjoint, and one from below is a right adjoint.

[[#unit]]And what has become of $p\le G(F(p))$? Put $M=W(S)$, and on the left the way that does nothing. Its partner on the right is a map from $S$ to the words. It sends each letter to the word that consists of this letter alone.

If each letter has as its value the number one, in the numbers with addition, the value of a word is its length. If the letters are motions, the value is a motion, and one reads it off from where one ends and which way one looks, because nothing is mirrored. The drawing shows how one came there. The words are the same each time.

## There and back
@ What does a round trip leave behind?

Whoever set out from a figure and came back could gain something, but only once. The second trip brought nothing new. How is it with words?

From a set $X$ one goes to the monoid $W(X)$ and forgets how one chains there. What is left is the set of words in $X$. Each element of $X$ is in it, as a word with one letter. A second round trip gives words of words, and those are new. But they can be brought back: *one leaves out the inner brackets.*

[[sum|Add]] [[top|The largest]] [[mean|The mean]] [[words|Other words]]

[[#value]]Now suppose that somebody has a set $X$ and a rule that gives every word in $X$ a value in $X$. In the picture $X$ consists of numbers. When does the rule deserve the name? Two things should hold. A word with one letter $x$ has the value $x$. And a word of words can be evaluated in two ways, first inside and then the results, or without the inner brackets all at once. *Both ways should give the same.*

For sums it is so, and for the largest number too, if the numbers are not negative and the empty word has the value $0$. For the mean it is not so. The empty word has none, and the mean of means need not be the mean: the words $2,4$ and $9$ and $1,5,3$ have the means $3,9,3$, and the mean of these is $5$, but all six numbers together have the mean $4$.

*These two demands say exactly that $X$ is a monoid.*

*Proof.* In a monoid let the value of a word be the chain of its letters. Then both demands hold, because brackets do not matter, and an empty inner word gives $1$, which changes nothing. The other way round, let a rule be given, and call $xy$ the value of the word with the two letters $x,y$, and $1$ the value of the empty word. The word of words $[\,[x,y],[z]\,]$ gives in the first way $(xy)z$, and in the second the value of $[x,y,z]$. The word $[\,[x],[y,z]\,]$ gives $x(yz)$ in the first way, and in the second again the value of $[x,y,z]$. So $(xy)z=x(yz)$. From $[\,[\,],[x]\,]$ and $[\,[x],[\,]\,]$ one gets $1x=x=x1$ in the same way. And the rule is none other than the chain, for the word $[\,[x_1,\dots,x_{n-1}],[x_n]\,]$ shows that the value of a word is that of its beginning, chained with the last letter. $\square$ {algebra}

So one can find the monoids again by looking only at the round trip. Do the same for figures. There the round trip leads from $p$ to $R(p)=G(F(p))$, and a way from $R(p)$ back to $p$ exists only if $R(p)\le p$. As $p\le R(p)$ always holds, this says that $p=R(p)$. Those are the concepts of the table. And take as the step the one from the figures without a dent to all figures, which only forgets that there is no dent. Its best answer from above is the least figure without a dent round a given one, and $p=R(p)$ holds for the figures without a dent.

**A concept, a figure without a dent and a monoid have one thing in common: they can take back their own round trip.** The first two do it because nothing new has come, and the third because it can chain. Other round trips have other things that can take them back. If one goes from $X$ to all its *subsets* in place of words, one finds [the orders in which any elements whatever have a least upper bound](/atom/cat.monads.power-sets).

## Two hands
@ How does one get rid of a second variable?

Forgetting is not the only step of this kind. Let $B$ be a fixed set. To each set $C$ belongs the set of all maps from $B$ to $C$. We write $C^B$ for it. What is its best answer?

[[paint|Paint anew]]

A board with the columns $A$ and the rows $B$, and each cell has a colour from $C$. *Press a cell.* This is a map of two variables, from the pairs $A\times B$ to $C$.

[[#apart]]Or take hold of the columns. Each of them is a strip with a colour for each row, so it is a map from $B$ to $C$. The board is a list of such strips, a map from $A$ to $C^B$. Nothing has changed but the grip:
$$\text{maps }A\times B\to C\;\longleftrightarrow\;\text{maps }A\to C^B .$$ {curry}
If one changes the colours by a map, or lets the columns come from another set, both sides change in the same way. So $A\mapsto A\times B$ is left adjoint to $C\mapsto C^B$. For finite sets one can count both sides, and there is an old rule for powers: $c^{ab}=(c^b)^a$.

With maps of sets one can always do this: a function of two things is a function of the first, which gives a function of the second. A programming language can do it if functions may be values there, and if one can make from a function of two things a new one by holding the first. And the board at the very beginning was one of these. With the two colours *painted* and *not painted*, $C^B$ is the set of all subsets of $B$, and a figure is a list of such subsets, one for each column.

## What has to be kept
@ Why may one multiply out?

"Some" may be taken apart at "or". That was because "some" is a best answer from above. If there are many ways, the same proof still works.

The *sum* $X+X'$ of two sets consists of both, laid side by side, so that nothing falls together. There are two maps into it, $i$ from $X$ and $i'$ from $X'$, which put each part in its place. A map $h$ out of the sum is a map out of $X$ and one out of $X'$: to each pair of such maps belongs exactly one $h$ for which $h$ after $i$ is the first and $h$ after $i'$ the second. In other worlds we call a thing $X+X'$, together with two ways $i$ and $i'$ into it, a sum if it has this property. Such a thing does not always exist, but [up to a relabelling there is at most one](R:dev.cat.universal.initial.write-it-once). Now let $F$ be left adjoint to $G$, and let there be a sum $X+X'$. The ways from $F(X+X')$ to any $Y$ are matched with the ways $X+X'\to G(Y)$, those with the pairs of ways $X\to G(Y)$, $X'\to G(Y)$, and those with the pairs $F(X)\to Y$, $F(X')\to Y$. All these matchings go along if one goes on from $Y$. So take $F(X+X')$ itself for $Y$, and the way that does nothing. To it belong two ways, from $F(X)$ and from $F(X')$ into $F(X+X')$, and each other pair arises from these two by exactly one way out of $F(X+X')$. This is the property that the sum of $F(X)$ and $F(X')$ should have.

And the two ways are the right ones. The partner of the way that does nothing is a way $\eta$ from $X+X'$ to $G(F(X+X'))$, and the first of the pair is the partner of $\eta$ after $i$. But that is what the step $F$ makes of the way $i$: like $W$, it carries ways along, and $F(i)$ is the way that belongs to $\eta$ after $i$. So the two ways are $F(i)$ and $F(i')$. **Whatever has a right adjoint keeps the sums that there are.** {sums}

[[#cut]]We have just seen that $A\mapsto A\times B$ has one. So
$$(A+A')\times B\;\cong\;A\times B+A'\times B .$$
*Press a column in the picture.* Whoever counts the cells has $(a+a')\cdot b=a\cdot b+a'\cdot b$. For numbers one learns it as a child, and one sees it at once in a rectangle. But the proof has used nothing about rectangles, only that there are the sets $C^B$ of maps.

If one turns all arrows round, the proof shows that right adjoints keep *products*. The product $X\times X'$ is a thing with two ways out of it, to $X$ and to $X'$. If one goes on with these two, each way into it gives a pair of ways, to $X$ and to $X'$, and each pair arises exactly once. So $(C\times C')^B\cong C^B\times C'^B$, which counts as $(cc')^b=c^bc'^b$.

One can also learn from it that something does *not* exist. Is there for the step from $A$ to $A+B$ a counterpart like $C^B$? If $B$ is not empty, then no. The sum of no sets at all is the empty set. Out of it there is exactly one map to every set, and it is the only such set, since any other has two maps to a set with two elements. The proof for two parts also holds for none. So a step with a right adjoint has to send the empty set to the empty set. But $\varnothing+B$ is $B$.

[[#other]]In the same way one sees that forgetting $U$ has a best answer on one side only. In the world of monoids the part of the empty set is played by the monoid that consists of $1$ alone: to every monoid there is exactly one homomorphism out of it. If $U$ had a right adjoint, $U$ would have to turn it into the empty set. But it has one element. The words are a left adjoint, and a right adjoint does not exist. (Which steps have a left adjoint is not so easily said as for the figures on a board. To keep the products and their like is necessary. If all of these exist in the world where the step starts, [a second condition, on size, makes it enough](/atom/cat.adjunction.freyd).)

[[#again]]At the end the first board once more. Let the columns be the possible $x$ and the cells above them the pairs $x,y$. The painted cells are those pairs of which something is true, $A(x,y)$. To paint full columns is to read a statement $S(x)$ as one on $x$ and $y$ in which $y$ does not occur. This step looks as if nothing happened in it. Its best answers are *for some $y$* and *for every $y$*.

So the two words need no explanation by examples, if one knows how to go on with them. Let $S$ not speak of $y$. Then $S(x)$ follows from $A(x,y)$ exactly if it follows from the statement that $A(x,y)$ holds for some $y$. And $A(x,y)$ follows from $S(x)$ exactly if the statement that $A(x,y)$ holds for every $y$ does. These are the rules by which one proves with these words. They are our one sentence, read twice, and it admits only one answer from each side.

Daniel Kan described adjoint pairs in general in 1958. He had met them in topology. William Lawvere wrote in 1969 that "some" and "every" are such pairs.

::inquiries
