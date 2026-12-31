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
$$1,\ \frac12,\ 2,\ \frac13,\ \frac32,\ \frac23,\ 3,\ \frac14,\ \frac43,\ \frac35,\ \frac52,\ \frac25,\ \frac53,\ \frac34,\ 4,\ \dots$$

[^calculator]: *Not with decimals.* A computer that keeps about $16$ digits finds a number a hair below $3$ in the seventh place. Its whole part is $2$ and not $3$, and so the next number comes out as $0.4999\dots$ and not as $\frac14$. The walk is lost after seven steps.

:::write guess line | For ever and ever
If you go on for ever, will every positive fraction come? Will one of them come twice? Write down what you believe.
:::

You cannot wait and see. After a million steps nearly every fraction is still missing, and that proves nothing. Whoever wants to know has to say something about steps that nobody will ever make.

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

The walk meets $\frac12$ and later $\frac24$, which is the same number. This does no harm. Strike out whatever has occurred before, and the places are still finite, only smaller.

:::atom set.size.same-size | Countable sets
Two sets have the *same size* if there is a [bijection](/read/dev.set.maps.composite.the-way-back) from one to the other. A set is *countable* if it is finite or has the same size as $\mathbb N=\lbrace 0,1,2,\dots\rbrace$. Every subset of a countable set is countable. A non-empty set $X$ is countable as soon as there is a surjective map $\mathbb N\to X$, that is, a list in which every element of $X$ occurs, perhaps more than once.
:::

So the positive fractions fit into one list. Is our question settled? Only half of it. The rule of the opening needs no table and strikes out nothing, and it finds each number from the one before. Does it, too, come to every fraction?

::drills places

## Walking back

The rule becomes clear when one sees where its numbers stand. Write $\frac11$ at the top, and give every fraction $\frac ab$ two children, on the left $\frac a{a+b}$ and on the right $\frac{a+b}b$. So one child keeps the numerator, the other keeps the denominator, and the sum takes the place that is left.

:::figure tree
The first four rows, numbered from left to right. Read them along the thread, and compare with the walk of the opening.
:::

Now there are two questions. Does this tree contain every fraction exactly once? And does the rule really read its rows, in all of them?

For the first question one would like to look at the whole tree, and it has no end. So let us not begin at the top. *Take any fraction and walk back.* Take $\frac{22}7$. If it stands in the tree, whose child is it? A left child $\frac a{a+b}$ is smaller than $1$, and a right child $\frac{a+b}b$ is larger. So $\frac{22}7$ can only be a right child, and its parent can only be $\frac{22-7}7=\frac{15}7$. Going on like this, one comes to
$$\frac{22}7,\ \frac{15}7,\ \frac87,\ \frac17,\ \frac16,\ \frac15,\ \frac14,\ \frac13,\ \frac12,\ \frac11 .$$
This is a way down from the top, read backwards. So $\frac{22}7$ does stand in the tree.

It works for every fraction. Let $\frac ab$ be in lowest terms and different from $\frac11$. Subtract the smaller of the two numbers [from the larger one][^euclid]. They stay positive and have no common divisor except $1$, and their sum becomes smaller. That cannot go on for ever. It stops only when the two numbers are equal, and without a common divisor they are then both $1$. So we have arrived at the top.

[^euclid]: This is Euclid's algorithm, one subtraction at a time. A [division with remainder](/read/dev.nt.division.linear-equation.reached-from-two) does several of these steps at once.

And nobody stands in the tree twice. The way back never forks: the fraction itself says whether it is a left or a right child, and which fraction is its parent. If the same fraction stood at two places, then the two parents, too, would be the same fraction at two places. Going on, we should find $\frac11$ at two places. But only at the top is the sum of the two numbers $2$. For a child it is always larger.

:::pause
What happens if one walks back from $\frac{10}4$?
+++
One comes to $\frac64$, $\frac24$, $\frac22$, and there it ends, with two equal numbers that are not $1$. They are the greatest common divisor of $10$ and $4$. No child has equal numbers, so $\frac{10}4$ *in this form* does not stand in the tree. All fractions in the tree are in lowest terms, because a common divisor of $a$ and $a+b$ divides $b$ as well.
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
$$s(1+x)=\frac1{2\lfloor x\rfloor+2-x}=\frac1{1+\frac1{s(x)}}=\frac{s(x)}{1+s(x)} ,$$
because $\frac1{s(x)}=2\lfloor x\rfloor+1-x$. This is the left child of $s(x)$.

So if the rule leads from each parent to its right neighbour, it does the same [for the children][^next]. One row hands it down to the next.

[^next]: ![next]
  If $s$ leads from $x$ to $y$, it leads from the left child of $x$ to the right one, and from there to the left child of $y$.

*At the end of a row.* The row number $k$ begins with $\frac1k$ and ends with $k$. And $s(k)=\frac1{2k+1-k}=\frac1{k+1}$ is where the next row begins.

:::atom set.match.next-fraction | One rule that walks through all fractions
Let $x_1=1$ and $x_{n+1}=\frac1{2\lfloor x_n\rfloor+1-x_n}$. This walk reads the tree row by row, each row from left to right. So it comes to every positive fraction exactly once.
:::

:::recall guess
Every fraction comes, and none comes twice. If you doubted the second half, that was reasonable: the walk jumps up and down, and nothing in the formula seems to forbid that it returns.
:::

(The tree is due to Neil Calkin and Herbert Wilf, who published it [in 2000](https://doi.org/10.1080/00029890.2000.12005205), and the rule to Moshe Newman.)

::live set-size/own-fraction

## The way is a name

How can one know that $\frac{22}7$ comes at place $519$? Nobody has walked there. Read its way from the top: six times to the left, then three times to the right. Write $0$ for left and $1$ for right, and it becomes the word $000000111$. Every fraction has such a word, and every word leads to one fraction.

Now number the places row by row. In the row number $k$ stand $2^{k-1}$ fractions, and before this row there are $2^{k-1}-1$. So the row has the numbers from $2^{k-1}$ to $2^k-1$. If $n=2^{k-1}+j$ is one of them, then $j$ fractions stand to the left of it, and their $2j$ children stand to the left of its own. So its children have the numbers $2^k+2j=2n$ and $2n+1$. *In base two, a step to the left puts a $0$ behind the number and a step to the right puts a $1$.* At the top stands $1$. So the place of $\frac{22}7$ is a $1$ followed by its word: $1000000111$ in base two, and this is $512+7=519$.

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

This is the quickest way to see that a set is countable. One need not walk through anything. It is enough to say how one would *write down* an element.

- A finite sequence of natural numbers: write its members one after the other, with commas.
- A finite set of natural numbers: write its members in their natural order.
- A polynomial with integers as coefficients: write it as usual, $3x^2-x+7$.
- A text in any language, a computer program, a proof: they are words already.

It does no harm that most words are nobody's name, nor that a thing could be written in several ways. Agree on one of them.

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
Each $X_m$ *has* a list. It has a great many, and we need one of them for each $m$. These are [infinitely many choices](/read/dev.set.maps.choice.hats-in-a-line), and if no rule makes them, one needs the axiom of choice, here for a sequence of sets. This is no pedantry. Without the axiom one cannot even prove that the line of all real numbers is *not* a union of countably many countable sets. We quote this.

For the fractions there was a rule. The list of the row $q$ is $\frac1q,\frac2q,\frac3q,\dots$ If somebody gives you the lists themselves and not only the promise that there are some, nothing has to be chosen.
:::

::drills unions

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- In a list everybody has a place with a finite number. "First all of these, then all of those" is no list if the first ones have no end.
- To show that a set is countable, say how its elements can be written down with finitely many signs.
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

*The same rule in a mirror.* If $\frac1y$ is not an integer, then $\lceil\frac1y\rceil=\lfloor\frac1y\rfloor+1$, and the formula says that $x$ is $1$ divided by the number that comes after $\frac1y$. The tree shows why. In every row $\frac1y$ stands as far from the right end as $y$ from the left end. So a step back from $y$ is a step forward from $\frac1y$, seen in the mirror.
:::

::problem x.set.size.figure-eights
