---
id: guide.a-question-of-your-own
title: A question of your own
purpose: From playing with numbers to a conjecture, a proof, a definition and a new question
status: draft
---
The number 9 is $4+5$, and it is also $2+3+4$. The number 15 is $7+8$, and $4+5+6$, and $1+2+3+4+5$. With 8 it does not go at all.

Nobody has asked you anything yet. That is how most mathematics begins: with something one can play with, and without a question. This page takes an hour or an evening, with paper. What you find is yours, and whether somebody found it before does not matter today.

## Play

Call some whole numbers in a row, each one more than the last and all of them at least 1, a *run*. The numbers we want to make are positive too, on this whole page. Press a number to see the runs of two or more numbers that add up to it.

::live runs step=1 upto=20 fixed=1

:::write seen short | What you notice
Write down three things you notice. Put in at least one that you do not trust.
:::

## Say something that could be false

“There seems to be a pattern” cannot be false, so nothing can be learnt from it. “No multiple of 4 is the sum of a run” can be, and 12 shows that it is: $3+4+5$. A good conjecture forbids something. The more it forbids, the more it is worth, if it survives.

:::write guess line | Your conjecture
Which positive whole numbers are not the sum of a run of two or more? Say it so that a single number could prove you wrong.
:::

Only now look further.

::live runs step=1 upto=100 fixed=1

:::write after short | What became of it
Did your conjecture survive? If a number broke it, mend it, and say which number that was. If it survived, say what you would still like to know before you believe it.
:::

## Why?

A hundred cases are no reason. Look at a run again, and ask what its sum has to do with how long it is.

:::write why proof | The reason
Prove your conjecture, or as much of it as you can. Half of it is a result.
+++ hint
Take a run with an odd number of terms. It has one in the middle. What is the sum, in terms of that one?
+++ hint
In a run with an even number of terms, add the first and the last, then the second and the last but one. What is the same each time, and is it even or odd?
+++ hint
For the other direction, let the number be $d\cdot e$ with $d$ odd and greater than 1. Write $d$ numbers in a row with $e$ in the middle. What if some of them are not positive?
+++
**A positive whole number is the sum of a run of two or more exactly when it has an odd divisor greater than 1.** So the numbers left out are 1, 2, 4, 8, 16, …, the powers of 2.

*A run gives an odd divisor.* If the run has an odd number $k$ of terms, the terms on either side balance around the middle one, and the sum is $k$ times the middle. So $k$ is an odd divisor, and it is at least 3. If the number of terms is even, pair the first with the last, the second with the last but one, and so on. Every pair has the same sum, first plus last. An even number of steps of 1 would leave the first and the last both even or both odd, but here the number of steps, one less than the number of terms, is odd. So first plus last is odd, and it is at least 3. The sum of the run is a multiple of it.

*An odd divisor gives a run.* Let $n=d\cdot e$ be positive, with $d$ odd and greater than 1. The $d$ whole numbers in a row with $e$ in the middle add up to $d\cdot e=n$. If all are positive, this is the run. If not, the row begins with $-s$ for some $s\ge0$, and the numbers from $-s$ to $s$ add up to 0. Take them away. What remains is a row of positive numbers with the sum $n$. It has $d-(2s+1)$ terms, which is an even number, and it is not empty, since its sum $n$ is not 0. So it has at least two.
:::

## A word is a choice

Count how many runs of two or more there are for 9, for 15, for 16, for 45. Should a number alone, like $9=9$, count as a run too? Nobody can answer that for you by looking it up.

:::write define short | Your definition
Would you let a single number count as a run? Say what speaks for your choice. It may help to compare the number of runs with the number of odd divisors.
+++ hint
The odd divisors of 9 are 1, 3 and 9. Those of 15 are 1, 3, 5 and 15. Those of 16: only 1.
+++
If a single number counts, 9 has three runs, 15 has four and 16 has one. And then there is a theorem without an exception: **for every positive whole number $n$, the number of runs with the sum $n$ is the number of odd divisors of $n$.** Without the single number it is one less, for every such $n$, and the powers of 2 look like a special case, which they are not.

That is a reason to choose, and it is the usual kind. A definition is not true or false. It is good if what one wants to say with it becomes simple.

*Why it is true.* A run of $k$ terms that begins with $m$ has the sum $n$ exactly when $k\cdot(2m+k-1)=2n$. One of the two factors is even and the other is odd, and $k$ is the smaller. The other way round, let $d$ be an odd divisor of $n$ and write $2n=d\cdot\frac{2n}{d}$. One factor is odd and the other even. Take the smaller for $k$, and $2m+k-1$ is the larger, which gives a whole number $m\ge1$. Different odd divisors give different pairs of factors, since each pair has only one odd member. So there are as many runs as odd divisors.
:::

## Now change something

A theorem is also a place to stand and look around. Everything in the question was a decision, and each can be taken otherwise. The numbers could go up by 2, or by 3. They could be allowed to be 0 or negative. One could ask how long the longest run is, and not whether there is one. One could multiply.

Change one thing. Not three, or you will not know what did it.

::live runs step=2 upto=40

:::write question line | Your question
One sentence with a question mark, to which you do not know the answer.
:::

:::write own proof | What you found
Examples, a conjecture, what broke it, a proof or a piece of one, and what you would ask next. Come back to it on another day.
:::

:::pause
Only when you have finished, if you took steps of two: which positive whole numbers are not the sum of two or more positive whole numbers, each 2 more than the last?
+++
The number 1 and the primes. A row of $k$ numbers that begins with $m$ and goes up by 2 has the sum $k\cdot(m+k-1)$. With at least two terms both factors are at least 2, so the sum is not a prime, and it is not 1. The other way round, if $n=a\cdot b$ with $2\le a\le b$, take $a$ terms and begin with $b-a+1$.

So one could have met the primes without ever speaking of division. With steps of three the answer is less tidy. How much of it can you say?
:::

## Looking back

You began with a toy. Somewhere on the way you said something that could be false, looked for what would break it, found a reason, chose what a word should mean, and asked something new. The order is rarely so neat. One goes back from the proof to the definition, and from a failed proof to a better question.

This page is a trial. For exercises like these we have found no study that measured whether they teach one to create mathematics. If it gave you something, or nothing, tell us with the line *Report a mistake* below. That helps to decide whether there should be more.
