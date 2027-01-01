---
id: dev.set.match.next-fraction.no-fraction-twice
title: What fits into a list?
status: draft
commission: the reading "what-fits-into-list" of the inquiry "sizes" in docs/proposals/levels
mathematics: dev.set.match.next-fraction.no-fraction-twice/mathematics.yaml
raised: 2027-01-01
mathematics-changed: yes
assumes: []
---

Take the number $1$, and repeat one step for ever. From $x$ go to
$$\frac1{2\lfloor x\rfloor+1-x},$$
where $\lfloor x\rfloor$ is the largest integer that is not greater than $x$. From $1$ you come to $\frac1{2+1-1}=\frac12$, from $\frac12$ to $\frac1{0+1-\frac12}=2$, from $2$ to $\frac1{4+1-2}=\frac13$. Always [calculate with fractions][^calculator]. The walk begins with
$$\begin{gathered}1,\ \frac12,\ 2,\ \frac13,\ \frac32,\ \frac23,\ 3,\ \frac14,\\[6pt]\frac43,\ \frac35,\ \frac52,\ \frac25,\ \frac53,\ \frac34,\ 4,\ \dots\end{gathered}$$

[^calculator]: *Not with decimals.* Most computers calculate with $53$ binary digits and round after each step (this is called *double precision*). Then the seventh number comes out as $2.9999999999999987$. Its whole part is $2$ and not $3$, and so the eighth is about $0.49999999999999967$ and not $\frac14$.

:::write guess line | For ever and ever
If you go on for ever, will every positive fraction come? Will one of them come twice? Write down what you believe.
:::

You cannot wait and see. After a million steps even $\frac1{21}$ has not come, and that proves nothing. Whoever wants to know has to say something about steps that nobody will ever make.

## A place for everybody

Let us forget the strange rule for a moment and try to make such a list ourselves. First come the whole numbers $1, 2, 3, \dots$, then the halves, then the thirds, and so on. No fraction has been forgotten.

:::pause
At which place does $\frac12$ stand in this list?
+++
At none. Infinitely many numbers stand before it, so its turn never comes. In a list everybody has a place with a *finite* number: the first, the seventh, the millionth. It is not enough to say who comes after whom.
:::

[Ordering the fractions by size](/read/dev.set.numbers.unique.three-books) is no help either. No fraction has a next larger one, since halfway between two fractions there is always another.

But one can write the fractions into a table, with $\frac pq$ in column $p$ and row $q$. Every row is endless, so we must not try to finish a row. We walk through the table [along the diagonals][^table]. On the first diagonal stands $\frac11$, on the second stand $\frac12$ and $\frac21$, and in general those $\frac pq$ stand together for which $p+q$ is the same. *Each diagonal is finite.* So everybody's turn comes after finitely many steps.

[^table]: ![table]
  Row by row one would never leave the first row. Along the diagonals one comes to every place.

The walk meets $\frac12$ and later $\frac24$, which is the same number. This does no harm. Strike out whatever has occurred before, and the places are still finite, and none becomes larger.

:::atom set.size.same-size | Countable sets
Two sets have the *same size* if there is a [bijection](/read/dev.set.maps.composite.the-way-back) from one to the other. A set is *countable* if it is finite or has the same size as $\mathbb N=\lbrace 0,1,2,\dots\rbrace$. Two facts make this handy. Every subset of a countable set is countable: go through the list and leave out what does not belong to it. And a non-empty set $X$ is countable as soon as there is a surjective map $\mathbb N\to X$, that is, a list in which every element of $X$ occurs, perhaps more than once. (Leave out the repetitions.)
:::

So the positive fractions fit into one list. Is our question settled? Only half of it. The rule of the opening needs no table and strikes out nothing, and it finds each number from the one before. Does it, too, come to every fraction?

::drills places

## Walking back

Look once more at the walk of the opening. From time to time it meets a whole number. Cut it behind each of these:
$$\begin{gathered}1\;\big|\;\tfrac12,\,2\;\big|\;\tfrac13,\,\tfrac32,\,\tfrac23,\,3\;\big|\\[4pt]\tfrac14,\,\tfrac43,\,\tfrac35,\,\tfrac52,\,\tfrac25,\,\tfrac53,\,\tfrac34,\,4\;\big|\;\dots\end{gathered}$$
The pieces have $1$, $2$, $4$ and $8$ numbers. So let us give each number of one piece *two children* in the next piece. The first number gets the first two, the second number gets the two after them, and so on.

:::pause
Which are the children of $\frac23$, and which are those of $\frac32$? How could one find them without the walk?
+++
In its piece $\frac23$ is the third number, so its children are the fifth and the sixth of the next piece, $\frac25$ and $\frac53$. The children of $\frac32$ are $\frac35$ and $\frac52$. Each time the sum of the two numbers, here $5$, takes the place of one of them. The first child keeps the numerator, and the second keeps the denominator.
:::

So far this is something that we have seen in fifteen numbers. But now we can build without the walk. Write $\frac11$ at the top, and give every fraction $\frac ab$ two children, on the left $\frac a{a+b}$ and on the right $\frac{a+b}b$.

:::figure tree
The first four rows, numbered from left to right. Along the thread one reads the walk of the opening.
:::

Now there are two questions. Does this tree contain every fraction exactly once? And does the rule really read its rows, all of them and not only the first four?

For the first question one would like to look at the whole tree, and it has no end. So let us not begin at the top. *Take any fraction and walk back.* Take $\frac{22}7$. If it stands in the tree, whose child is it? A left child $\frac a{a+b}$ is smaller than $1$, and a right child $\frac{a+b}b$ is larger. So $\frac{22}7$ can only be a right child, and its parent can only be $\frac{22-7}7=\frac{15}7$. Going on like this, one comes to
$$\frac{22}7,\ \frac{15}7,\ \frac87,\ \frac17,\ \frac16,\ \frac15,\ \frac14,\ \frac13,\ \frac12,\ \frac11 .$$
This is a way down from the top, read backwards. So $\frac{22}7$ does stand in the tree.

It works for every fraction. Let $\frac ab$ be in lowest terms and different from $\frac11$. Subtract the smaller of the two numbers [from the larger one][^euclid]. They stay positive and have no common divisor except $1$, and their sum becomes smaller. That cannot go on for ever. It stops only when the two numbers are equal, and without a common divisor they are then both $1$. So we have arrived at the top.

[^euclid]: This is Euclid's algorithm, one subtraction at a time. A [division with remainder](/read/dev.nt.division.linear-equation.reached-from-two) does in one go as many of these steps as it can. If it leaves the remainder $0$, one has to stop one subtraction earlier, where the two numbers are equal. No subtraction changes the common divisors of the two numbers. So at the end both are equal to the greatest common divisor of the first two.

And nobody stands in the tree twice. The way back never forks: the fraction itself says whether it is a left or a right child, and which fraction is its parent. If the same fraction stood at two places, then their parents, too, would be one and the same fraction. And they would stand at two places, because the two children of one parent are different: one is smaller than $1$, and the other is larger. Going on, we should find $\frac11$ at two places. But only at the top is the sum of the two numbers $2$. For a child it is always larger.

All fractions in the tree are in lowest terms. At the top this is so. A common divisor of the two numbers of a child, $a$ and $a+b$ or $a+b$ and $b$, divides both $a$ and $b$. So if the parent is in lowest terms, its children are too.

:::pause
What happens if one walks back from $\frac{10}4$?
+++
One comes to $\frac64$, $\frac24$, $\frac22$, and there it ends, with two equal numbers that are not $1$. They are the greatest common divisor of $10$ and $4$. No child has equal numbers, so $\frac{10}4$ *in this form* does not stand in the tree.
:::

:::atom set.size.calkin-wilf | The tree of Calkin and Wilf
The tree that begins with $\frac11$, and in which $\frac ab$ has the children $\frac a{a+b}$ and $\frac{a+b}b$, contains every positive fraction exactly once, written in lowest terms.
:::

Look at what this proof did. The tree is endless and nobody has seen all of it. But each single fraction is only finitely many steps from the top, and it can tell us the way itself.

## The thread

Now the rule. Let $s(x)$ be the number to which it leads from $x$. The children of a number $x$ are $\frac x{1+x}$ and $1+x$. Let us see what $s$ does with children.

*From a left child.* It lies between $0$ and $1$, so its whole part is $0$, and
$$s\Bigl(\frac x{1+x}\Bigr)=\frac1{1-\frac x{1+x}}=1+x .$$
This is the right child of the same parent.

*From a right child.* The whole part of $1+x$ is $\lfloor x\rfloor+1$. So
$$\begin{aligned}s(1+x)&=\frac1{2\lfloor x\rfloor+2-x}\\[4pt]&=\frac1{1+\frac1{s(x)}}=\frac{s(x)}{1+s(x)} ,\end{aligned}$$
because $\frac1{s(x)}=2\lfloor x\rfloor+1-x$. This is the left child of $s(x)$.

So if the rule leads from each parent to its right neighbour, it does the same [for the children][^next]. One row hands it down to the next.

[^next]: ![next]
  If $s$ leads from $x$ to $y$, it leads from the left child of $x$ to the right one, and from there to the left child of $y$.

*At the end of a row.* The row number $k$ begins with $\frac1k$, for one has always gone left, and ends with $k$, for one has always gone right. And $s(k)=\frac1{2k+1-k}=\frac1{k+1}$ is where the next row begins.

:::atom set.match.next-fraction | One rule that walks through all fractions
Let $x_1=1$ and $x_{n+1}=\frac1{2\lfloor x_n\rfloor+1-x_n}$. This walk reads the tree row by row, each row from left to right. So it comes to every positive fraction exactly once.
:::

:::recall guess
Every fraction comes, and none comes twice. If you doubted the second half, that was reasonable: the walk jumps up and down, and nothing in the formula seems to forbid that it returns.
:::

(The tree is named after Neil Calkin and Herbert Wilf, who wrote about it [in 2000](https://doi.org/10.1080/00029890.2000.12005205). Others had described it before. The rule was found by Moshe Newman.)

:::pause
Read only the denominators of the walk, one after the other. Then read only the numerators. What do you notice?
+++
The denominators are $1,2,1,3,2,3,1,4,\dots$, and the numerators are $1,1,2,1,3,2,3,1,4,\dots$ *Each denominator is the next numerator.* The rule says so itself. With $m=\lfloor\frac ab\rfloor$ it leads
$$\text{from }\ \frac ab\ \text{ to }\ \frac b{(2m+1)\,b-a} .$$
This is in lowest terms if $\frac ab$ is, since a common divisor of $b$ and $(2m+1)b-a$ divides $a$ as well.
:::

So behind all the fractions there is one single row of whole numbers,
$$1,1,2,1,3,2,3,1,4,3,5,2,5,3,4,1,5,\dots,$$
and the walk reads in it each number together with its right neighbour. Every fraction comes exactly once. This now says: *take any two positive integers without a common divisor except $1$, in any order, and there is exactly one place in this row where they stand side by side in this order.* The row is called *Stern's diatomic sequence*, after Moritz Stern, who found this in 1858. Its numbers also count something, and nobody would guess this from the walk. One of the problems at the end asks what it is.

## The way is a name

How can one know that $\frac{22}7$ comes at place $519$? We have not walked there. Read its way from the top: six times to the left, then three times to the right. Write $0$ for left and $1$ for right, and it becomes the word $000000111$. Every fraction has such a word, and every word leads to one fraction.

Now number the places row by row, and look at the children first. The number $5$ has the children $10$ and $11$, and the number $6$ has $12$ and $13$. It is always so: the children of $n$ are $2n$ and $2n+1$. Here is why. In the row number $k$ stand $2^{k-1}$ fractions, and before this row there are $2^{k-1}-1$. So the row has the numbers from $2^{k-1}$ to $2^k-1$. If $n=2^{k-1}+j$ is one of them, then $j$ fractions stand to the left of it, and their $2j$ children stand to the left of its own. So its children have the numbers $2^k+2j=2n$ and $2n+1$. *In base two, a step to the left puts a $0$ behind the number and a step to the right puts a $1$.* At the top stands $1$. So the place of $\frac{22}7$ is a $1$ followed by its word: $1000000111$ in base two, and this is $512+7=519$.

Try a fraction of your own. Then look for the one that comes last, among all those with numerator and denominator up to $40$.

::live set-size/own-fraction

The word of $\frac1{21}$ consists of twenty zeros. So its place is $2^{20}=1\,048\,576$, and a million steps were not quite enough. And the last one of your fractions is $40$. On the way back, each subtraction makes the larger of the two numbers smaller, since both new numbers are smaller than the old larger one. From at most $40$ down to $1$ this takes at most $39$ steps. So no word among your fractions is longer than $39$. The word of $40$ consists of $39$ ones, and no other word with at most $39$ signs has so large a number. It comes at place $2^{40}-1$. At one step in each second this takes more than thirty thousand years.

:::pause
What in this calculation speaks of fractions?
+++
Nothing. It numbers the *words*. Put a $1$ in front of a finite word in $0$ and $1$ and read the result in base two. Then every word gets one of the numbers $1,2,3,\dots$, and every number belongs to exactly one word, because base two has only one way to write a number that begins with $1$. The empty word gets the number $1$.
:::

So all the finite words in two letters fit into one list, and with them everything that can be *named* by such words. [Longer alphabets][^alphabet] change nothing.

[^alphabet]: *Spell the letters.* With five signs $0$ and $1$ one can spell $2^5=32$ different letters. A word of $n$ letters becomes a word of $5n$ signs, and cutting it into blocks of five gives the letters back.

:::atom set.match.names | Whoever has names fits into a list
Take any finite alphabet with at least two letters. The set of all finite words in it is countably infinite. And a set is countable if and only if its elements can be given such words as names, different elements different names.
:::

::live set-size/own-text

*So every book has its number already, also the one that nobody has written yet.* Many numbers belong to no text at all. In base two, the number of signs after the first $1$ must be divisible by five. But this does no harm.

And this is the quickest way to see that a set is countable. One need not walk through anything. It is enough to say how one would *write down* an element with the signs of one finite alphabet, which is the same for all elements.

- A finite sequence of natural numbers: write its members one after the other, with commas.
- A finite set of natural numbers: write its members in their natural order.
- A polynomial with integers as coefficients: write it as usual, $3x^2-x+7$.
- A text in any language, a computer program, a proof: they are words already.

Nor does it do harm that a thing could be written in several ways. Agree on one of them.

But every name is a *finite* word. An endless row of zeros and ones, a real number with all its digits: these are not names. [Do such things fit into a list](/read/dev.set.match.missing-set.never-on-the-list), if one is clever enough?

::drills names

## A list of lists

One more way to make lists occurs again and again. Suppose that there are countably many sets $X_0,X_1,X_2,\dots$, and that each of them is countable. Do all their elements together fit into one list?

Write a list of $X_0$ as the first row of a table, a list of $X_1$ as the second row, and so on. Now walk along the diagonals, as we did with the fractions. (If one of the sets is finite, its row has gaps; pass over them.)

:::atom set.size.countable-union | Countably many countable sets
The union of countably many countable sets is countable.
:::

:::pause
"Write a list of $X_0$, a list of $X_1$, and so on." Is this harmless?
+++
Each $X_m$ *has* a list, and if $X_m$ is empty, it is the empty list. But most sets have many lists, and we need one for each $m$. These may be [infinitely many choices](/read/dev.set.maps.choice.hats-in-a-line). If no rule makes them, one uses the axiom of choice, here for a sequence of sets. This is no pedantry. Without the axiom one cannot even prove that the line of all real numbers is *not* a union of countably many countable sets, if the other axioms are free of contradictions. We quote this.

For the fractions there was a rule. The list of the row $q$ is $\frac1q,\frac2q,\frac3q,\dots$ If somebody gives you the lists themselves and not only the promise that there are some, nothing has to be chosen.
:::

::drills unions

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a list everybody has a place with a finite number. "First all of these, then all of those" is no list if the first ones have no end.
- To show that a set is countable, give its elements finite words as names, all in one fixed finite alphabet, and different elements different names.
- Repetitions do no harm. One can strike them out.
- To see that an endless list is complete, start with any one element and let it find its way back to the beginning.
- With countably many countable sets, ask who writes the lists.
:::

## Problems

:::write memory proof | From memory
Prove that every positive fraction in lowest terms stands exactly once in the tree that begins with $\frac11$ and in which $\frac ab$ has the children $\frac a{a+b}$ and $\frac{a+b}b$.
+++ hint
What does $\frac ab$ itself say about its parent? And what becomes smaller on the way back?
+++
Use induction on $a+b$. A child has a sum of at least $3$, so $\frac11$ stands only at the top. Let $\frac ab$ be in lowest terms with $a+b>2$. Then $a\ne b$.

Let $a<b$. Right children are larger than $1$, so $\frac ab$ can only be a left child, and only of $\frac a{b-a}$. This fraction is in lowest terms, since a common divisor of $a$ and $b-a$ divides $b$. Its sum is $b<a+b$. So it stands exactly once in the tree, and its left child $\frac ab$ does too.

If $a>b$, then $\frac ab$ can only be a right child, and only of $\frac{a-b}b$, and the argument is the same with the sum $a$.
:::

:::write before proof | One step back
The walk of the opening comes to the fraction $y\ne1$. From which number did it come? Find a formula like the one for the next number, and test it with $y=\frac35$.
+++ hint
If $y=\frac1{2\lfloor x\rfloor+1-x}$, write $x=m+r$ with an integer $m$ and $0\le r<1$. Between which integers does $\frac1y$ lie?
+++
Write $x=m+r$ as in the hint. Then $\frac1y=2m+1-(m+r)=m+1-r$, and this number is larger than $m$ and at most $m+1$. So $m+1=\lceil\frac1y\rceil$ is the smallest integer that is not smaller than $\frac1y$, and $r=\lceil\frac1y\rceil-\frac1y$. Therefore
$$x=m+r=2\Bigl\lceil\frac1y\Bigr\rceil-1-\frac1y .$$
For $y=\frac35$ we have $\frac1y=\frac53$, so $x=4-1-\frac53=\frac43$. This is right. For $y=1$ the formula gives $0$, and indeed nothing comes before $1$.

*The same rule in a mirror.* If $\frac1y$ is not an integer, then $\lceil\frac1y\rceil=\lfloor\frac1y\rfloor+1$, and the formula says that $x$ is $1$ divided by the number that comes after $\frac1y$. The tree shows why. The top is its own reciprocal. And if two parents are reciprocal to each other, say $\frac ab$ and $\frac ba$, then the left child $\frac a{a+b}$ of the one is reciprocal to the right child $\frac{a+b}a$ of the other, and the same holds with left and right exchanged. So, row after row, $\frac1y$ stands as far from the right end as $y$ from the left end. Inside a row, a step back from $y$ is therefore a step forward from $\frac1y$, seen in the mirror. Only at the beginning of a row is $\frac1y$ an integer, and there the step back leads into the row before.
:::

:::write coins proof | What the row counts
There are coins of the values $1,2,4,8,16,\dots$, and you have *two* of each. Let $b(n)$ be the number of ways to pay the amount $n$ exactly. The amount $0$ is paid in one way, with no coin at all, so $b(0)=1$. The amount $4$ can be paid in three ways, as $4$, $2+2$ and $2+1+1$, so $b(4)=3$.

Find $b(1),\dots,b(8)$. Then prove that the number at place $n$ of the walk is $\dfrac{b(n-1)}{b(n)}$.
+++ hint
How many coins of the value $1$ can you use if the amount is odd? And if it is even? What is left to pay?
+++ hint
The children of the number at place $n$ stand at the places $2n$ and $2n+1$.
+++
The numbers $b(0),\dots,b(8)$ are $1,1,2,1,3,2,3,1,4$.

*An odd amount $2n+1$* needs exactly one coin of the value $1$. What is left is $2n$, to be paid with the coins $2,4,8,\dots$, and this is the same as to pay $n$ with $1,2,4,\dots$ So $b(2n+1)=b(n)$.

*An even amount $2n$ with $n\ge1$* needs none of these coins or both. So $2n$ or $2n-2$ is left for the larger coins, and $b(2n)=b(n)+b(n-1)$.

Now look at the fractions $y_n=\frac{b(n-1)}{b(n)}$. At the top stands $y_1=\frac11$. Suppose that the place $n$ of the tree holds $y_n=\frac ab$, with $a=b(n-1)$ and $b=b(n)$. Then
$$\begin{aligned}y_{2n}&=\frac{b(2n-1)}{b(2n)}=\frac a{a+b},\\[4pt]y_{2n+1}&=\frac{b(2n)}{b(2n+1)}=\frac{a+b}b,\end{aligned}$$
because $2n-1=2(n-1)+1$. These are the two children, and they stand at the places $2n$ and $2n+1$. So $y_n$ stands at place $n$ for every $n$, and the walk reads the places in their order.
:::

For the question about circles you may use that the positive real numbers do not fit into a list. [The next step](/read/dev.set.match.missing-set.never-on-the-list) proves it.

::problem x.set.size.figure-eights
