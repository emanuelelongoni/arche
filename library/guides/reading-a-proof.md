---
id: guide.reading-a-proof
title: How to read a proof
purpose: Two questions to ask at every line, tried on three short proofs
status: draft
---
Here is a statement about whole numbers, and an argument for it.

> **A number that can be divided by 4 and by 6 can be divided by 24.**
>
> *Line 1.* Take a number that can be divided by 4 and by 6.
>
> *Line 2.* It contains the factor 4, and it contains the factor 6.
>
> *Line 3.* So it contains the factor 4 · 6 = 24.

:::pause no
Do you accept it?
+++
Try 12. It can be divided by 4 and by 6, and not by 24. The first two lines are true. The third says “so”, and nothing in the lines above gives it the right to. The factor 2 is in 4 and in 6, and it was counted twice.

If you said yes, you are in good company. Each line is short, the words are familiar, and the last one looks like what one expects.
:::

Nothing in the third line looks strange. That is why reading harder does not help, and asking does.

## One line at a time

This statement is true, and its proof ends with a line of the same kind.

> **The product of three consecutive whole numbers can always be divided by 6.**
>
> *Line 1.* Take three whole numbers in a row, $n$, $n+1$ and $n+2$.
>
> *Line 2.* One of $n$ and $n+1$ is even, so the product can be divided by 2.
>
> *Line 3.* One of the three can be divided by 3, so the product can be divided by 3.
>
> *Line 4.* So the product can be divided by 6.

:::write why-six short | Why line 4 may do this
From “by 4 and by 6” one may not conclude “by 24”. Why may one conclude “by 6” from “by 2 and by 3”?
+++ hint
What do 4 and 6 have in common that 2 and 3 have not?
+++ hint
The product is 3 times some number $k$. Can $k$ be odd?
+++
By line 3 the product is $3k$ for some whole number $k$. By line 2 it is even. If $k$ were odd, $3k$ would be odd too. So $k$ is even, $k=2m$, and the product is $6m$.

What made it work is that the only positive common factor of 2 and 3 is 1. Whenever two numbers are like that and both divide a number, their product divides it. The numbers 4 and 6 are not like that.
:::

You stopped at a line and found its reason, which the page had left out. That is the whole skill. At every line, before you go on, put two questions to it.

**Where does it come from?** From the line before, from an earlier one, from what was assumed, from a definition, or from a fact known before. Name it. “From lines 2 and 3, because the only positive common factor of 2 and 3 is 1” is an answer.

**What is it for?** It may be the goal itself, or a later step may need it, or it only helps to see something. When you first meet a line you often cannot say which. Then leave a mark and go on, and when you find the place, come back.

If a question has no answer, you have not failed. You have found the place where the proof has something to teach you, or the place where it is wrong.

## What feels like it and is not

Three readers say something about line 3, “One of the three can be divided by 3”.

- *“So among the three there is a multiple of 3.”* This says the line again in other words.
- *“Yes, that is clear.”* This says how the reader feels.
- *“Counting up, every third number is a multiple of 3, so three in a row cannot miss it.”* This gives a reason, and the reason was not in the line.

Only the third reader has given a reason, one that can be checked. The first two may understand just as much, but nothing they said shows it, to us or to themselves.

:::pause no
Of line 2 somebody says: “Right, $n$ or $n+1$ is an even number, so the product can be halved.” Is that a reason?
+++
It is the line again. “Even” and “can be halved” are two words for one thing. A reason would be: even and odd numbers alternate, so of two neighbours one is even, and a multiple of an even number is even.
:::

:::pause yes
Of line 1 somebody says: “The numbers are not said to be positive. Does the rest still hold if $n$ is $-1$, and one of the three is 0?” Does this help to understand the proof?
+++
Yes, although it is a question. It asks what was assumed and tries the lines on a strange case. The answer is that they hold: with $n=-1$ the product is $-1\cdot0\cdot1=0$, and 0 can be divided by 6.
:::

## Now you

Write a few words under each line, as you would in the margin. Then open the answer and compare. What counts is whether you gave a reason, not whether it is ours.

> **However many primes you have written on a list, some prime is missing.**

:::write line-1 short | Line 1
*Let $p_1,\dots,p_r$ be the primes on the list, and let $N=p_1p_2\cdots p_r+1$.*

Where does $N$ come from, and what is it for?
+++
It follows from nothing. It is a choice. If you already see what it is for, say it, and check it against the lines below. If not, leave a mark: *why this number, and why the 1?*
:::

:::write line-2 short | Line 2
*Some prime $q$ divides $N$.*

Where does this come from?
+++
From a fact known before: every whole number greater than 1 can be divided by some prime. So one has to check that $N$ is greater than 1, and it is, because the product is at least 1.

The line does not say that $N$ is itself a prime. It need not be: $2\cdot3\cdot5\cdot7\cdot11\cdot13+1=30031=59\cdot509$.
:::

:::write line-3 short | Line 3
*Divided by any prime on the list, $N$ leaves the remainder 1.*

Where does this come from?
+++
From line 1. Each $p_i$ divides the product $p_1p_2\cdots p_r$, and $N$ is one more than that. Every prime is greater than 1, so 1 can be a remainder.
:::

:::write line-4 short | Line 4
*So $q$ is not on the list.*

Which lines does “so” stand for? And what was the number of line 1 for?
+++
Lines 2 and 3. Dividing $N$ by $q$ leaves nothing, and dividing it by a prime on the list leaves 1, so $q$ is none of those.

Now line 1 has its answer. The number was built so that every prime on the list fails to divide it, and all in the same way. The product takes care of all of them at once, and the 1 spoils it.
:::

## After the last line

One can follow every line and still not know what happened. So ask three things of the whole.

1. What is the idea, in one sentence without symbols?
2. Where was each assumption used? If one was never used, either the statement is true without it, or you have missed something.
3. What would break if something were changed? In the proof you just read, take $-1$ in place of $+1$, and see which lines have to be looked at again.

:::pause
Did you try the third?
+++
Lines 2 and 3. With $N=p_1\cdots p_r-1$ the remainder in line 3 need no longer be 1. Divided by a prime $p_i$ on the list, $N$ leaves $p_i-1$, since it is one less than a multiple of $p_i$. That is 1 for $p_i=2$, and it is never 0, so still no prime on the list divides $N$, and this is all that line 4 needs.

Line 2 rests on $N$ being greater than 1, and that can fail. If the list is 2 alone, then $N=1$, no prime divides it, and the proof breaks. If the list is empty, then $N=0$. Every prime divides 0, so line 2 is true there, but for another reason. In every other case the product is at least 3, so $N$ is greater than 1 and the proof works.
:::

:::write whole proof | Without looking
Go away from this page for a while, an hour or a day. Then write the proof here from the idea alone. Do not try to remember the lines. Ask what each has to do.
+++
Let $p_1,\dots,p_r$ be any primes, and let $N=p_1\cdots p_r+1$. Then $N>1$, so some prime $q$ divides it. If $q$ were one of the $p_i$, it would divide $p_1\cdots p_r$ as well as $N$, and so their difference, which is 1. No prime divides 1. So $q$ is none of the $p_i$.

Perhaps yours speaks of remainders, as above, and not of the difference. It is the same reason.
:::

## Does it help?

Training of this kind, in explaining the lines of a proof to oneself, has been tested, which is rare. This page has not. In 2014 Mark Hodds, Lara Alcock and Matthew Inglis reported three experiments with mathematics students in Loughborough. In the first, students who had spent about twenty minutes on such training then read a new proof and understood it much better than students who had spent the time in another way. In the third, in ordinary lectures, the gain was smaller. The trained group did better over the two tests taken together, and in the second, with another proof some twenty days later, it still scored higher on average.

All three experiments come from one group. They measured how well a proof was understood, not whether the students then wrote better proofs of their own. Their [paper](https://mjinglis.github.io/files/JRME_SelfExpl_Paper.pdf) and the [booklet](https://www.lboro.ac.uk/media/media/schoolanddepartments/mathematics-education-centre/downloads/research/SE-booklet.pdf) they used can be read by anybody.

It is slow at first. A proof of ten lines may take half an hour, and that is no sign that you are bad at it. Take the two questions with you: *where does it come from, and what is it for?*
