title: The crossing
question: Can a list be complete?
design: one-argument
needs: how to follow a proof; whole numbers and decimals; an idea of what a program is, but no programming
colour: #6a1fb0
form: chapters

# Always seven
@ How can one know a digit that one has not seen?

Fill a square with digits, five rows and five columns, as you like. Go down the diagonal from the top left to the bottom right. Under each column write the last digit of $2x + 3$, where $x$ is the digit that the diagonal has in this column. That gives a new row under the square.

Now change the square until the new row is also one of the rows *in* the square.

:::piece square
:::

It takes a while, because the new row moves when you touch the diagonal. But it can be done, and in many ways. When you have managed it, do not show your square to anybody. Say only that it is done. Your row crosses the diagonal in one cell, and in this cell there is a $7$.

:::try seven
Why is it always $7$? Then try it with $9 - x$ in place of $2x + 3$. What goes wrong?
+++ A hint
Look at one single cell, the one where your row meets the diagonal. What stands under it?
+++ Ours
Say that the third row agrees with the new row, and let $x$ be the digit where the third row crosses the diagonal. That is in the third column. Under this column stands the last digit of $2x + 3$, because $x$ is on the diagonal. But there also stands $x$, because the third row agrees with the new one. So $x$ is the last digit of $2x + 3$, and $x + 3$ ends in $0$. The only such digit is $7$.

With $9 - x$ one would need a digit with $x = 9 - x$, so $2x = 9$. There is none. *So nobody can do it*, however large the square is and however long one tries.
:::

The other twenty-four cells have nothing to do with it. Only the crossing counts.

## One line

The square may have five rows or five thousand, or endlessly many. In place of digits there may be anything at all. We need only that the rows and the columns have the same names, so that there is a diagonal.

:::law The crossing
Let $T$ and $K$ be sets. Let a table have a row and a column for each $t$ in $T$, with the entry $r(a, b)$ from $K$ in the row $a$ and the column $b$. Let $j$ be a map from $K$ to $K$. The *changed diagonal* is the row $d$ with
$$d(b) = j(r(b, b)) \quad \text{for all } b .$$
1. If $d$ is a row of the table, then $j$ leaves the entry where this row crosses the diagonal as it is.
2. If there is no entry in $K$ that $j$ leaves as it is, then $d$ is not a row of the table.
:::

*Proof.* Let $d$ be the row $a$. Then $r(a, b) = j(r(b, b))$ for all $b$, and for $b = a$ this says $r(a, a) = j(r(a, a))$. That is the first part, and the second says the same thing. $\square$

There is hardly a shorter proof in mathematics. Read in one direction, it finds something that is *missing*. Read in the other, it finds something that *stays as it is*. With $9 - x$ a row was missing. With $2x + 3$ a digit was found that nobody had shown.

:::try digits
Somebody uses the last digit of $ax + b$, with two digits $a$ and $b$ of their choice. For which $a$ and $b$ can you name the digit at the crossing? For which is there no such square at all?
+++ A hint
The digit $x$ at the crossing satisfies $x = ax + b$ up to a multiple of $10$. So $(a - 1)x + b$ ends in $0$.
+++ Another hint
When $x$ runs through $0, 1, \dots, 9$, does $(a-1)x$ end in ten different digits? For $a - 1 = 3$ it does. For $a - 1 = 2$ it ends only in even digits.
+++ Ours
You can name the digit if exactly one $x$ fits. That is so if the numbers $(a-1)x$ end in ten different digits, which happens when $a - 1$ is $-1$, $1$, $3$ or $7$. So $a$ is $0$, $2$, $4$ or $8$, and $b$ is anything.

For $a = 1$ the change is $x + b$. Every digit fits if $b = 0$, and otherwise none does. For $a = 3, 5, 7, 9$ the number $a - 1$ is even, and no digit fits if $b$ is odd. For $a = 6$ the number $5x$ ends in $0$ or $5$, so no digit fits unless $b$ is $0$ or $5$. In these cases there is no square.

In the remaining cases several digits fit, and one cannot say which of them it is. If some digit $s$ fits, there is always a square: write $s$ in every cell.
:::

:::try enough
The second part of the law says when the new row must be missing. Does the converse hold? If $j$ leaves some entry as it is, must the new row be in the table?
+++ Ours
No. Take the square in which every digit is $0$, and let $j$ leave the $2$ as it is and turn every other digit into $3$. The new row is $33333$, and it is not in the square. That $j$ leaves something alone only removes the reason why the row must be missing. Whether it is there has to be seen in another way.
:::

## What a full list would need

A square is a small thing. But a table is a *list of rows*, and people make lists in order to have everything of some kind in one place: all words, all species, all prime numbers. Suppose that somebody has made a list on which there is *every* row that can be formed with entries from $K$. Then the changed diagonal is on it too, whatever $j$ is. So every map from $K$ to $K$ would have to leave something as it is.

As soon as $K$ has two different elements $c$ and $c'$, some map does not: send $c$ to $c'$, and everything else to $c$. So a table that has a row for each name can never contain all rows.

Is that the end of the matter? It would be, if all rows were what one wants. Mostly one wants less: all fractions, all programs, everything that is true. Then it is not clear at all whether the changed diagonal is one of the things that were promised.

:::answer 0
A first answer, however rough. **Can a list be complete?**
:::

# Endless rows
@ Is every number on some list?

Let the list be endless. It has a first entry, a second one, a third one, and so on, and it is complete if each thing of the kind comes at *some* place, even if it is a late one.

Such lists can do more than one expects. The fractions between $0$ and $1$ lie so close together that between any two there is another one, and yet they can be listed, by the size of the denominator:
$$\tfrac12,\ \tfrac13,\ \tfrac23,\ \tfrac14,\ \tfrac34,\ \tfrac15,\ \tfrac25,\ \tfrac35,\ \tfrac45,\ \tfrac16,\ \dots$$

One can go much further. Take an alphabet with finitely many signs: letters, digits, the space, whatever a keyboard has. There are finitely many texts with one sign, finitely many with two signs, and so on. List them by their length, and those of the same length by the alphabet. *On this list is every text*: every book, every letter, every proof, every program, also those that nobody has written yet. If something can be written down, it has a number.

Can there be anything that is on no list?

:::piece rows
:::

*Choose a list, and look at the row underneath.* It is made from the diagonal, with $0$ and $1$ exchanged. Is it anywhere on the list? If you miss it there, put it on.

:::law Cantor's theorem for rows
However one lists endless rows of $0$ and $1$, some endless row of $0$ and $1$ is not on the list.
:::

*Proof.* Name the rows and the columns $1, 2, 3, \dots$ and let $j$ exchange $0$ and $1$. It leaves neither of them as it is. So the changed diagonal is not on the list. It differs from the first row at the first place, from the second row at the second place, and so on. $\square$

:::try top
A row is missing, very well. So put it on the list, at the top, and move the others down by one. Why does that not help? And what if one does it again and again, and in the end puts *all* the rows found in this way on one list?
+++ Ours
With the new row at the top it is another list, with another diagonal. The theorem speaks about every list, so also about this one, and another row is missing.

Let $d_1$ be missing from the list $L$, let $d_2$ be missing from the list with $d_1$ on top, and so on. All of them together can again be written on one list: first $d_1$, then the first row of $L$, then $d_2$, then the second row of $L$, and so on. It is a list. So a row is missing from it.

The missing row is not a mistake that somebody has made and that could be repaired. It is made from the list itself, whatever the list is.
:::

Georg Cantor published this argument in 1891, with the letters $m$ and $w$ in place of $0$ and $1$.

## Decimals

Now for numbers. A number between $0$ and $1$ is an endless row of digits, but with a small trap: $0.5000\dots$ and $0.4999\dots$ are different rows and the same number. This happens only to rows that end in zeros or in nines, without end. So let us stay away from these digits. *Under a $1$ on the diagonal write $2$, and under every other digit write $1$.* The new number has only the digits $1$ and $2$, so it can be written in one way only. If it were on the list, it would have to stand there as this very row, and it does not. So *no list contains all numbers between $0$ and $1$*.

:::read R:dev.set.numbers.reals.three-dots | What is missing between the fractions, and how is it added?
Why $0.999\dots$ is $1$, and what a number with endless digits is in the first place.
:::

:::try fractions
Something seems to be wrong here. Go down the diagonal of the list of all *fractions*, written as decimals, and change it by this rule. The new number is not on the list. So the fractions cannot be listed. But we have listed them! Where is the mistake?
+++ A hint
Which sentence of this argument is true, and which one does not follow from it?
+++ Ours
The new number is not on the list. That is correct. But it does not follow that the list has a gap, because the list promised only *fractions*. What follows is that the new number is no fraction. Its digits never become periodic.

So the argument does not prove something false. It proves something else that is true, and useful: here is a number that is not a fraction, and one can calculate as many of its digits as one wants.
:::

Keep this in mind. There are always *two* questions about the changed diagonal. Is it on the list? The crossing answers that. And is it a thing of the kind that the list was to contain? The crossing says nothing about that, and the whole work may lie there.

## Numbers that solve no equation

The number $\sqrt2$ is not a fraction, but it solves an equation, $x^2 - 2 = 0$. Let us call a number *algebraic* if it solves an equation
$$a_n x^n + \dots + a_1 x + a_0 = 0$$
with whole numbers $a_0, \dots, a_n$ that are not all $0$. Are there numbers that are not algebraic? One suspects it of $\pi$, but that is hard to prove.

:::try algebraic
Show that there is a number between $0$ and $1$ that solves no such equation, and that one could calculate its digits.
+++ A hint
Can one list the equations? How many solutions has each of them?
+++ Ours
An equation of this kind is a text with finitely many signs, so the equations can be listed. Each has finitely many solutions, at most $n$. Go through the equations one after the other, and write down for each its solutions between $0$ and $1$ in order of size. That is a list of all algebraic numbers between $0$ and $1$. The changed diagonal, with the digits $1$ and $2$, is not on it. So it is not algebraic.

For a single equation, one can calculate how many solutions there are and as many digits of them as one wants. So for the $n$th digit of the new number one has to do a finite amount of work.
:::

Cantor published this conclusion in 1874, long before his diagonal. He used intervals that become smaller and smaller. Joseph Liouville had found such numbers before him, by another way. Here one obtains them without knowing anything about them. Nearly every number is of this kind, in the sense that the others fit on a list.

## Sets that nobody has

In the proof the names of the rows were $1, 2, 3, \dots$, but the crossing does not ask for that. Let $A$ be any set, and let each $a$ in $A$ be given a subset $S_a$ of $A$. For example, let $A$ be the people of a town, and let $S_a$ be the set of those whom $a$ knows by name. Is every set of people $S_a$ for some $a$?

:::law Cantor's theorem for sets
Let a subset $S_a$ of $A$ be given for every $a$ in $A$. Then some subset of $A$ is none of the $S_a$, namely the set of all $b$ in $A$ that do not belong to $S_b$.
:::

*Proof.* In the row $a$ and the column $b$ write "yes" if $b$ belongs to $S_a$, and otherwise "no". Let $j$ exchange "yes" and "no". The changed diagonal says "yes" at $b$ exactly if $b$ does not belong to $S_b$, and it is not a row. $\square$

So a set never has as many elements as subsets, not even the empty set, which has one subset and no element. Above every infinity there is a larger one.

:::try russell
Now let the elements of $A$ be sets themselves. Take for $S_a$ those elements of $A$ that belong to $a$. What does the theorem say? Can there be a set $A$ that contains all sets?
+++ Ours
The missing set is $R$, the set of all $b$ in $A$ that are not elements of themselves. It is none of the sets of the form $S_a$. If $R$ were an element of $A$, then $S_R$ would be the set of those elements of $A$ that belong to $R$, and that is $R$ itself. So $R$ is *not in $A$*.

So for every set $A$ there is a set that is not an element of $A$, and *no set contains all sets*. One can also see it directly. If $R$ were in $A$, then $R$ would belong to $R$ exactly if it did not.
:::

Bertrand Russell came upon this in about 1901, when he examined Cantor's proof. What would happen, he asked, if one applied it to the set of everything? In June 1902 he wrote about it to Gottlob Frege, whose logic allowed one to form a set for each property. One had taken it for granted that a list, or a set, can be as large as one likes to imagine.

## Overtaking

The changed diagonal avoids every row, but only just. It differs from the tenth row at the tenth place, and perhaps nowhere else. Sometimes one wants more.

:::try overtake
Let $f_1, f_2, f_3, \dots$ be a list of functions, each of which gives a whole number for each of $1, 2, 3, \dots$ They may grow as fast as you like, for example $n^2$, $2^n$, $n^n$, and so on. Find a function $g$ that is larger than *each* of them, at all places from some place on.
+++ A hint
The diagonal $f_n(n) + 1$ takes care of the $n$th function at the $n$th place only. At the place $n$, which functions can you take care of at once?
+++ Ours
Let $g(n)$ be the largest of the finitely many numbers $f_1(n), f_2(n), \dots, f_n(n)$, plus $1$. Then $g(n) > f_k(n)$ for all $n \ge k$. The diagonal has become a staircase. At the place $n$ it looks at the first $n$ rows and not only at the row $n$.

So there is no list of functions such that each function is overtaken by one that is on the list. Whatever scale of speeds one writes down, something is faster than the whole scale.
:::

Paul du Bois-Reymond made a theory of such orders of growth. A paper of his from 1875 already contains an argument of the diagonal kind.

:::answer 1
Some things can be listed: fractions, texts, equations and their solutions. Others cannot. **Can a list be complete?** What would you say now, and what does it depend on?
:::

# All programs
@ What if the missing row can be written down?

All texts are on one list, and the endless rows of $0$ and $1$ are on none. So there are rows that no text describes. In fact nearly all of them are like that.

Perhaps we were asking for too much. Let us ask only for what somebody could *do*. Take the functions that a program can calculate. A program is a text, so it seems that here at last is a list on which nothing is missing.

Choose a programming language. A program takes a number from $0, 1, 2, \dots$, works on it, and answers with such a number. List all programs, the shortest first:
$$p_0,\ p_1,\ p_2,\ p_3,\ \dots$$
We write $p_e(x)$ for the answer of the program with the number $e$ when it is given $x$. From the number one can find the text, and from the text the number. Two things about this list will be used again and again.

- **One program can run them all.** It is given two numbers $e$ and $x$, finds the text with the number $e$, and does what it says with $x$. Such a program is called an interpreter.
- **A number can be built in.** If a program $q$ takes two numbers, then from $a$ one can calculate the text of a program that takes one number $y$ and answers $q(a, y)$. One writes $a$ into the text of $q$.

:::try paradox
Let $d(n) = p_n(n) + 1$. To calculate it, find the program with the number $n$, let it work on $n$, and add $1$. So $d$ is calculated by a program. All programs are on the list, so this one has a number, say $v$. Then
$$d(v) = p_v(v) + 1 = d(v) + 1 .$$
No number is equal to itself plus $1$. *But the list really is complete.* What is wrong?
+++ A hint
Follow the program by hand. What does the program $v$ do first, if it is given the number $v$?
+++ Another hint
One is added. To what?
+++ Ours
The program $v$ is given $v$. It begins by running the program $v$ on $v$. That one begins by running the program $v$ on $v$. And so on. It never comes to the adding. *It gives no answer.*

So nothing is wrong with the list. What was wrong is the silent assumption that each program answers in the end. The crossing told the truth here as well. The changed diagonal is a row, so the entry at the crossing must be something that is not changed when one adds $1$. No number is like that. But if one waits for ever for a number in order to add $1$ to it, one also waits for ever. *No answer, plus one, is no answer.*
:::

We have not put the silence into the programs. It was forced on us. Whoever wants every program on one list, and a program that can run them all, has to accept that some of them never come to an end.

:::law Complete, or always answering
1. The list of all programs contains every function that a program calculates, and it contains programs that give no answer to some numbers.
2. Let a program print an endless list of programs, *each of which answers every number*. Then there is another program that answers every number, and that does not calculate the same function as any program on the list.
:::

*Proof.* The first part has just been shown. For the second, let $q_0, q_1, q_2, \dots$ be the programs on the list. To calculate $q_n(n) + 1$, wait until the $n$th program is printed, run it on $n$, and add $1$. It always answers, since $q_n$ does. And it differs from $q_n$ at $n$. $\square$

So one can have a complete list or a list without silence, and not both. Alan Turing saw this in 1936, in the paper in which he invented his machines. They print endless rows of $0$ and $1$. Suppose, he said, that some machine picks out those that never get stuck, and calculates the diagonal of their rows. He followed it to the place where it meets its own number, and there it is stuck itself.

## Waiting

Here are eight programs, each of which is given the numbers from $0$ to $7$. *Move the clock.* A cell remains empty as long as the program is still at work.

:::piece clock
:::

:::try cells
Press on some of the empty cells, and read what the program is doing there. Which will certainly remain empty? How do you know? Is there a cell about which you cannot say anything?
+++ Ours
Program $4$ looks for a number whose square is $5$, and it will never find one. Program $1$ goes down from $5$ in steps of $2$ and misses $0$. Program $2$ halves $0$ for ever. Program $5$, given $4$, looks for a square of the form $4x^2 + 1$. But $4x^2$ is a square itself, and two squares above $0$ never differ by $1$. In all these cases a small proof tells us that there will be no answer. The clock alone would never have told us. A cell that is empty after a million steps may be filled after a million and one.

Program $6$ looks for an odd number that is the sum of its smaller divisors. Nobody knows whether there is such a number. So nobody knows whether this row will remain empty for ever.
:::

*Waiting confirms an answer. It never confirms silence.* So the question arises whether there is a better way than waiting: a program that looks at another one and says in advance whether it will come to an end.

:::try silent
Suppose that there is a program that is given $e$, always answers, and says correctly whether $p_e(e)$ gives an answer or not. Use it to mend the changed diagonal so that it always answers. What follows?
+++ A hint
The function $p_n(n) + 1$ was not to blame. It only had to wait. What would you write where waiting is in vain?
+++ Ours
Let $d(n) = p_n(n) + 1$ if we are told that $p_n(n)$ gives an answer, and let $d(n) = 0$ if we are told that it does not. This $d$ is calculated by a program, say $p_v$, and it answers every number. In particular $p_v(v)$ gives an answer. So $d(v) = p_v(v) + 1 = d(v) + 1$, and this time these are numbers. That is impossible. So there is no such program.
:::

:::law The halting problem
There is no program that answers every number $e$ and says correctly whether $p_e(e)$ gives an answer.
:::

:::try gaps
Perhaps that was still too much. Do not ask *which* cells are empty. Ask only for a program that fills them somehow. It always answers, and it gives $p_n(n) + 1$ whenever $p_n(n)$ is a number. Where $p_n(n)$ is silent, it may say what it likes, and it need not tell us that it has made something up. Is there such a program? And what if only the answers $0$ and $1$ matter: it always answers $0$ or $1$, and *if* $p_n(n)$ is $0$, it says $1$, and if $p_n(n)$ is $1$, it says $0$?
+++ Ours
Neither exists. Let $F$ be a program of the first kind. It has a number $v$, and it answers $v$. So $p_v(v)$ is a number, and then $F(v) = p_v(v) + 1 = F(v) + 1$.

The second is no better. If $F = p_v$ always answers $0$ or $1$, then $p_v(v)$ is $0$ or $1$, and $F(v)$ is the other one. But $F(v)$ is $p_v(v)$.

So the gaps are not a flaw of a hasty programmer that somebody else could smooth over.
:::

This last remark looks like a trifle. It will settle a question about proofs.

## How long must one wait?

One would like to say: if a short program has not answered after a year, it never will. Let $W(n)$ be the largest number of steps that one of the programs $p_0, \dots, p_n$ makes on its own number before it answers. Those that never answer are not counted. So whoever knows $W(n)$, or any larger number, knows when to stop waiting.

:::try bound
Show that no program that always answers calculates a number $b(n) \ge W(n)$ for every $n$. Then show more. For every function $b$ that such a program calculates, $W(n) > b(n)$ holds not once but for infinitely many $n$.
+++ A hint
What could one decide if one knew such a $b$? For the second part, a function can be changed at finitely many places.
+++ Ours
If $b(n) \ge W(n)$ for all $n$, run $p_n$ on $n$ for $b(n)$ steps. If it has not answered by then, it never will. So we could decide for each $n$ whether $p_n(n)$ gives an answer. No program can do that.

If $W(n) > b(n)$ held only for finitely many $n$, let $c$ be the largest of these $W(n)$. The function $b(n) + c$ is calculated by a program too, and it is at least $W(n)$ for all $n$. This is impossible by the first part.
:::

So $W$ is not overtaken by anything that a program can calculate. Whatever bound somebody programs, $W$ is ahead of it again and again. No computer will ever tell us in general when to stop waiting.

One can see how it begins. Turing's machines are programs that are so small that one can hold them in one's hand. An endless tape is full of zeros. The machine stands on one cell and is in one of a few *states* A, B, C … A table says for each state and each sign what to write, whether to go right or left, and which state comes next, or whether to stop.

:::piece beaver
:::

*Try to build a machine with two states that works for a while and then stops.* The best that is possible with one, two, three and four states is $1$, $6$, $21$ and $107$ steps. For five states it is $47176870$. That was settled only in the last few years, by a group of people who worked together on the internet. They had to prove of every other machine with five states that it stops earlier or never. For six states nobody knows the answer.

# Its own text
@ Can a program know itself?

Write down an instruction, in ordinary words, such that whoever follows it writes down exactly this instruction. "Write down this sentence" does not count. To follow it one has to look at the sheet to see which sentence is meant. It should work over the telephone.

It seems impossible. The instruction would have to contain the text that is to be written, that is, itself, and something more.

:::piece twice
:::

A small machine reads programs of this form: some commands, and then a text in quotation marks. It takes the text and carries out the commands on it, the *last* command first. **loud** turns all letters into capitals. **backwards** writes the text from the end to the beginning. **count** gives the number of signs, with spaces and quotation marks. **twice** writes the text two times, and the second time in quotation marks.

:::try itself
Find a program that prints itself. Then find one that prints itself in capitals, one that prints itself backwards, and one that prints the number of its own signs.
+++ A hint
**twice "loud"** prints *loud "loud"*. That is a program again. Which text must one double so that the result is the program one began with?
+++ Another hint
For the second one: what must the machine have in front of it at the moment when **loud** begins to work?
+++ Ours
**twice "twice"** prints *twice "twice"*.

**loud twice "loud twice"** works like this. First **twice** makes *loud twice "loud twice"*, and this is the whole program. Then **loud** turns it into capitals. In the same way **backwards twice "backwards twice"** prints itself backwards, and **count twice "count twice"** prints $25$, which is right.

It works for every command. If *j* is any command, then **j twice "j twice"** does to its own text what *j* does.
:::

In ordinary words: *Write the following twice, the second time in quotation marks: "Write the following twice, the second time in quotation marks:"* That can be said over the telephone.

How has the difficulty disappeared? The program does not contain itself. It contains *half* of itself, and it uses this half two times: once as an order that is carried out, and once as material that is copied.

John von Neumann saw this in the 1940s, when he asked how a machine could build a machine of its own kind. It would have to carry a description of itself, and the description would have to be used in two ways, once read and once copied without being read. This was before James Watson and Francis Crick found the structure of DNA. A living cell does the same with it. It reads it in order to build, and it copies it in order to pass it on.

## The crossing again

You have met this argument before. Make a table whose rows and columns are named by commands, or strings of commands. In the row *a* and the column *b* write the program *a "b"*. On the diagonal there are the programs *b "b"*, and that is what **twice** makes from *b*. Change the diagonal by some command *j*. The entry for *b* is now what *j* makes of *b "b"*, and this is what the program **j twice "b"** prints. So the changed diagonal *is* a row, the row of **j twice**. Now go to the crossing, to the column with the same name. There stands **j twice "j twice"**.

This time the row is not missing. So the crossing must hold something that agrees with its own change, and it does. The program at the crossing prints what *j* makes of this very program.

:::law Every program may know its own number
1. Let $f$ be a function that a program calculates and that has a value for every number. Then there is a number $e$ such that the programs $p_e$ and $p_{f(e)}$ do the same: they give the same answers and are silent on the same numbers.
2. Let $q$ be a program that takes two numbers. Then there is a number $e$ with $p_e(y) = q(e, y)$ for all $y$, where both sides may also be silent.
:::

*Proof.* Make a table of programs. In the row $a$ and the column $b$ stands the program that is told to do the following with a number $y$: *first calculate $p_a(b)$. If an answer $w$ comes, do with $y$ what the program $p_w$ does.* Its number $r(a, b)$ can be calculated from $a$ and $b$, because numbers can be built in, and it exists even if $p_a(b)$ is silent.

The changed diagonal is the function $f(r(b, b))$. It can be calculated and always has a value. So it is $p_v$ for some $v$. Now go to the crossing, and let $e = r(v, v)$. The program $p_e$ first calculates $p_v(v)$, and this is $f(r(v, v)) = f(e)$. Then it does what $p_{f(e)}$ does. That is the first part.

For the second part let $f(a)$ be the number of the program that answers $y$ with $q(a, y)$. If $p_e$ and $p_{f(e)}$ do the same, then $p_e(y) = q(e, y)$. $\square$

Stephen Kleene proved this in 1938. The second part is what one uses in practice. It says that the first line of a program may be "let $e$ be my own number", in every language, even if its inventor has not provided for it. The first part is stranger.

:::try neighbours
In the list of all programs there are infinitely many places where two neighbours $p_e$ and $p_{e+1}$ do the same. Prove it. Nobody has arranged the list with this in mind. The texts were ordered by length and alphabet only.
+++ A hint
For one such place, choose the right $f$.
+++ Another hint
If there were only finitely many, change $f$ at these places and spoil them.
+++ Ours
With $f(e) = e + 1$ the law gives an $e$ such that $p_e$ and $p_{e+1}$ do the same.

Suppose that there are only finitely many such places $e_1, \dots, e_k$. Choose a program $p_c$ that does something that none of $p_{e_1}, \dots, p_{e_k}$ does. (There are infinitely many functions that programs calculate, so this is possible.) Let $f(e_i) = c$ for these places, and $f(e) = e + 1$ for all others. By the law there is an $e$ for which $p_e$ and $p_{f(e)}$ do the same. It is none of the $e_i$, by the choice of $c$. So $f(e) = e + 1$, and we have found another place.
:::

## Do the opposite

Whoever knows what is said about them can do the opposite. A program can too.

:::try rice
Somebody sells a program that reads other programs. For each $e$ it says "good" or "bad", it always answers, and the verdict depends only on *what $p_e$ does*, not on how the text is written. So two programs that do the same get the same verdict. For example, "good" might mean that $p_e$ answers $0$ with $0$, or that it always answers. Show that the seller calls all programs good, or all bad.
+++ A hint
Suppose that $p_a$ is called good and $p_b$ is called bad. Write a program that asks for the verdict about itself.
+++ Ours
Consider the program: *Let $e$ be my own number. Ask for the verdict about $e$. If it is "good", do what $p_b$ does. If it is "bad", do what $p_a$ does.*

If the verdict is "good", this program does the same as $p_b$, which is bad, so the verdict should be "bad". If it is "bad", the program does the same as $p_a$, and the verdict should be "good". So there cannot be a good program and a bad one.
:::

:::law Rice's theorem
Let a property of programs depend only on what they do, and let some programs have it and others not. Then no program that always answers can tell from $e$ whether $p_e$ has the property.
:::

One can find out whether a text has fewer than a hundred signs or contains a certain word. One cannot find out in this way whether the program does what is written in its description. In a single case one may very well succeed, with an idea or a proof. There is no procedure for all cases.

:::answer 2
You have seen a list that is complete, and the price of it. And the same line that finds what is missing has now found something that is there. **Can a list be complete?** What happens on a list that is?
:::

# What is never printed
@ Is there a list of everything that is true?

Here is a printer. It prints sentences, and the sentences speak about nothing but the printer. There are two words, **printed** and **unprinted**. The sentence **unprinted "hello"** says that the printer does not print the text *hello*. And **twice** does what it did before: **printed twice "hello"** says that the printer prints the text *hello "hello"*.

You decide what the printer prints. *Let it print every true sentence on the sheet, and no false one.*

:::piece printer
:::

:::try printer
You will always have one false sentence that is printed, or one true sentence that is not. Which sentence is to blame, and why? Then look at the last line. It seems to say the same as the sentence that causes the trouble. Why can one print it without harm?
+++ A hint
Which text does **unprinted twice "unprinted twice"** speak about? Carry out the command.
+++ Ours
The sentence **unprinted twice "unprinted twice"** speaks about the text that **twice** makes of *unprinted twice*, and that is this sentence itself. It says: *I am not printed.* If it is printed, it is false. If it is not printed, it is true. So a printer that never prints anything false leaves out this true sentence.

The last line says of *that* sentence that it is not printed. This is another text. A printer may well print it, and then it says something true. So the truth can be told, but not by this one sentence. This does not save the printer. It cannot print *every* true sentence.
:::

This printer is adapted from a puzzle by Raymond Smullyan. It is a toy, and somebody might say that its sentences are silly, for they speak only of themselves. So let us take sentences about something that people do want to know.

## A tester

Say that the number $e$ is *silent* if $p_e(e)$ gives no answer. We know that waiting never confirms this. But there may be a program that prints sentences of the form "$e$ is silent", one after another, for some numbers $e$ about which it has found out the truth in a clever way. Nobody asks it to print all of them. It is only to print nothing false.

:::law The blind spot
Let a program print sentences, and let each sentence of the form "$e$ is silent" that it prints be true. Then one can calculate from it a number $e$ that is silent, and for which it never prints "$e$ is silent".
:::

:::try blind
Prove it. Which program $p_e$ will you write?
+++ A hint
It should do the opposite of what is printed about it.
+++ Another hint
Let it watch the printer. When should it stop and answer?
+++ Ours
*Let $e$ be my own number. Start the printer and read what it prints, sentence after sentence. As soon as "$e$ is silent" appears, answer $0$.* That is the program, whatever number it is given.

Suppose that the sentence "$e$ is silent" is printed at some time. Then $p_e$ sees it and answers, also when it is given $e$. So the printed sentence is false, against the assumption. So it is never printed. Then $p_e$ waits for ever, and gives no answer. So $e$ is silent.
:::

So here is something true that the tester does not say. We have not found it by being cleverer than the tester. We have used one thing: that we were told it prints nothing false.

:::try repair
Then add the missing sentence. Let the new tester print it first, and after that everything that the old one prints. Is it complete now?
+++ Ours
It prints nothing false, and it is a program, so the law holds for it as well. From it one calculates another number $e'$ that is silent and about which it does not say so. It is the row that one puts on top of the list, once more.
:::

## The great printers

There is one kind of printer that mathematicians have been building for more than two thousand years. One writes down some axioms, says which steps are allowed in a proof, and calls a sentence proved if it is the last line of a proof. Then a proof is a finite text, and one can check line by line whether it is one. A machine can do this too, provided that it can recognise the axioms.

:::read R:dev.logic.sentences.rules.every-number-is-zero | What is a proof?
Here is what the steps of a proof are, and why one can check them without understanding what they are about.
:::

So take the list of *all texts*, the shortest first. Go through it, test each text, and whenever it is a proof, print its last line. In this way a program prints everything that follows from the axioms. *A theory is a printer.* It leaves out nothing that can be proved. The question is only whether it leaves out something that is true.

Can a theory of whole numbers speak about programs at all? A program at work is a row of signs that changes step by step, and one can number the rows of signs. Then "after $t$ steps $p_e(x)$ has given no answer" becomes a statement about whole numbers, and "$e$ is silent" says that it is true for all $t$. *On trust:* addition, multiplication, "and", "not" and "for all" are enough to write these sentences down. Kurt Gödel found this in 1931. Since Yuri Matiyasevich in 1970 added the last piece to the work of others, one knows that they can take the simplest form one could wish for: a certain equation between polynomials has no solution in whole numbers.

So the law of the blind spot speaks about every theory of numbers whose axioms a machine can recognise and that proves nothing false. Some true sentence about whole numbers is not proved. New axioms do not end it, as we have just seen.

:::law No list of truths
No program prints all true sentences about whole numbers and no false one.
:::

## What if the theory is not to be trusted?

We have used that the theory proves nothing false. How does one know that? It is a strong assumption. One would like to manage with less: only that the theory *does not contradict itself*, so that it never proves both a sentence and its opposite. We need something in return, but it is modest. If a run of a program has come to its end, one can write down all its steps. This is a finite calculation, and a theory that can add and multiply can check it. So let us assume that *the theory proves of each finished run how it ended, and that it did not end otherwise.*

:::try consistent
Let $T$ be such a theory, and let $e$ be the number that watches $T$ as above. Show that $T$ does not prove "$e$ is silent", and that $e$ is silent.
+++ Ours
Suppose that $T$ proves "$e$ is silent". Then $p_e$ finds this proof one day, and answers $0$ when it is given $e$. That is a finished run. So $T$ proves that $p_e(e)$ has an answer, that is, "$e$ is not silent". So $T$ contradicts itself, which we have excluded.

So "$e$ is silent" is not proved. Then $p_e$ never finds what it is waiting for, and $e$ is silent.
:::

:::law Gödel's theorem
Let the axioms of $T$ be recognisable by a program, let $T$ not contradict itself, and let $T$ prove of each finished run how it ended, and that it did not end otherwise. Then there is a number $e$ that is silent, and $T$ does not prove that it is.
:::

:::try cases
A theory that can calculate can also follow a run for a given number of steps. So for this $e$ it proves "after $1$ step there is no answer", and "after $2$ steps there is no answer", and so on for each single number of steps. All these proofs together show that $e$ is silent. So the theory proves it after all. What do you say to this?
+++ A hint
How long is the proof?
+++ Ours
Each of these sentences is a finite calculation with a true result, and the theory proves it. But infinitely many proofs are not one proof. A proof is a finite text. For a proof of the whole one needs one thought that settles all cases at once, and the theory does not have it.

It can become stranger still. Add the *false* sentence "$e$ is not silent" to $T$ as an axiom. This does not lead to a contradiction, because otherwise $T$ would have proved the opposite, "$e$ is silent". So there is a theory that asserts that $p_e(e)$ answers at some time, and that proves for each number that it is not at this time, and that never contradicts itself.
:::

A theory that contradicts nothing may thus still say something false. So perhaps some theory of this kind *decides* everything. It would prove each sentence or its opposite, some of them wrongly, but without ever contradicting itself. Even that is impossible.

:::try open
Let $T$ be as in the law. Show that there is a sentence $A$ such that $T$ proves neither $A$ nor its opposite.
+++ A hint
For each $n$ look at the sentence $A_n$ that says that the answer of $p_n(n)$ is $0$. Suppose that $T$ decides all of these. What could one calculate?
+++ Another hint
Remember the program that fills the gaps with $0$ and $1$.
+++ Ours
Suppose that $T$ proves $A_n$ or its opposite for every $n$. Let $F(n)$ be calculated in this way: go through all proofs of $T$ until one of them proves $A_n$ or the opposite of $A_n$. In the first case answer $1$, and in the second answer $0$. This always comes to an end. And only one of the two cases occurs, because $T$ does not contradict itself.

If $p_n(n)$ is $0$, then this is a finished run, $T$ proves $A_n$, and $F(n) = 1$. If $p_n(n)$ is $1$, then $T$ proves that the answer is not $0$, and $F(n) = 0$. So $F$ is a program that always answers $0$ or $1$ and that turns $0$ and $1$ round on the diagonal. We have seen that there is none.
:::

:::law Every such theory leaves a question open
Let $T$ be as in Gödel's theorem. Then there is a sentence $A$ such that $T$ proves neither $A$ nor its opposite.
:::

Barkley Rosser proved this in 1936. The proof here goes through the gaps that no program can fill. The changed diagonal has become a question to which a whole theory has no answer.

# Trust
@ Can a list vouch for itself?

Three sentences. "Proof" always means a proof in one and the same theory $T$, one that is strong enough to calculate, and that proves nothing false.

1. *I have no proof.*
2. *I have a proof.*
3. *I have no proof with fewer than a billion signs.*

That there are such sentences is the merit of **twice**. To write a text two times, the second time in quotation marks, is a simple calculation with signs. A theory that can calculate can do it, and prove that it has done it correctly. So for each property $B$ of texts that one can express in the theory there is a sentence $G$ for which $T$ proves
$$G \leftrightarrow B(G) .$$
Here $B(G)$ says that the text of $G$ has the property $B$. The sentence is made like **B twice "B twice"**. It stands once more at the crossing. There, two sentences count as the same if $T$ proves that each follows from the other.

:::try guess
Which of the three are true, and which have a proof? Two of them can be solved with what we know.
+++ A hint
In each case ask first what would follow if the sentence were false.
+++ Another hint
There are only finitely many texts with fewer than a billion signs.
+++ Ours
*The first.* If it had a proof, it would be false, and $T$ proves nothing false. So it has no proof. And that is what it says. *It is true, and it has no proof.*

*The third.* If it had a proof with fewer than a billion signs, it would be false. So it has none, and it is true. But now one can go through all texts with fewer than a billion signs, one after the other, and see of each that it is not a proof of the sentence. That is a finite calculation, and written down it is a proof. *It is true, and it has a proof, but only very long ones.* We have convinced ourselves in a few lines, because we used that $T$ proves nothing false.

*The second.* If it has a proof, it is true. If it has none, it is false. Both would fit together. One cannot see from this which is the case.
:::

Leon Henkin asked about the second sentence in 1952. It looks harmless, and it took three years until Martin Löb answered. The way to his answer leads through a joke.

## The moon is made of cheese

*If this sentence is true, then the moon is made of cheese.*

:::try curry
Prove with this sentence that the moon is made of cheese. Which step should one not have been allowed to take?
+++ A hint
How does one prove that $B$ follows from $A$? One assumes $A$ and derives $B$.
+++ Ours
Call the sentence $G$. Assume that $G$ is true. Then what it says holds: if $G$ is true, the moon is made of cheese. As $G$ is true by assumption, the moon is made of cheese. So we have shown, *without* any assumption: if $G$ is true, then the moon is made of cheese. But that is $G$. So $G$ is true. So the moon is made of cheese.

There is nothing wrong with the logic. Nothing is wrong with a sentence that speaks about itself either, as **twice** shows. What must be wrong is the word "true". We have used that a sentence and the claim that it is true may always be exchanged. *There cannot be such a word* in a language that can calculate with its own texts.
:::

:::law No word for truth
Let $T$ contain the usual logic and calculate with its own texts, as above. Suppose that $T$ can express a property $W$ of texts such that $T$ proves $A \leftrightarrow W(A)$ for every sentence $A$. Then $T$ proves every sentence.
:::

This is a form of a theorem of Alfred Tarski. Let $T$ consist of all true sentences about whole numbers. Then it follows that no formula about whole numbers describes the set of the true ones among them. It is not only that no program prints this set. The language cannot even define it.

"Has a proof" can be expressed, however. So put it in the place of "is true". We write $\Box A$ for the sentence that says that $A$ has a proof in $T$. What do we lose? If there is a proof of $A$, then one can check it, so $\Box A$ is proved as well. But from $\Box A$ one may not simply go back to $A$ within the theory. Here are the laws that remain. $T$ *proves* $A$ is written $\vdash A$.

1. If $\vdash A$, then $\vdash \Box A$.
2. $\vdash \Box(A \to B) \to (\Box A \to \Box B)$. Two proofs can be joined.
3. $\vdash \Box A \to \Box \Box A$. The theory knows the first law.

*On trust:* the usual theory of whole numbers, with induction, has all three, and so has every theory that adds to it axioms that a program can recognise. The third is the hard one. The theory has to prove in general that it can follow each of its own calculations.

:::law Löb's theorem
Let the three laws hold for $T$, and let $T$ contain the usual logic and calculate with its own texts as above. If $T$ proves $\Box A \to A$, then $T$ proves $A$.
:::

:::try loeb
Repeat the joke with "has a proof" in the place of "is true". So let $G$ be a sentence with $\vdash G \leftrightarrow (\Box G \to A)$. Assume $\vdash \Box A \to A$, and prove $A$.
+++ A hint
In the joke one assumes that $G$ is true, and gets $A$. So first derive $\Box G \to \Box A$ here. You will need all three laws.
+++ Another hint
From $\vdash G \to (\Box G \to A)$ the first two laws give $\vdash \Box G \to (\Box\Box G \to \Box A)$. How do you get rid of $\Box\Box G$?
+++ Ours
From $G$ follows $\Box G \to A$, and this is proved. By the first law it is proved that it has a proof, and with the second law, used twice, one gets
$$\vdash \Box G \to (\Box\Box G \to \Box A) .$$
By the third law $\vdash \Box G \to \Box\Box G$. Both together give $\vdash \Box G \to \Box A$. Now comes the assumption $\vdash \Box A \to A$. It gives $\vdash \Box G \to A$.

But that is $G$. So $\vdash G$. By the first law $\vdash \Box G$. And with $\vdash \Box G \to A$ we have $\vdash A$.
:::

Compare the two proofs line by line. In the joke the step from "true" to the thing itself was free of charge, and so one could prove everything. Here one has to pay for it. The step from $\Box A$ to $A$ must be proved beforehand, and one gets only this one $A$.

Now the sentence of Henkin. It says of itself "I have a proof", so $\vdash H \leftrightarrow \Box H$. In particular $\vdash \Box H \to H$. By Löb's theorem $T$ proves $H$. *So it is true, and it has a proof.*

## What a theory cannot say of itself

One would like a theory to give a guarantee: *what I prove is true.* That would be all the sentences $\Box A \to A$. Löb's theorem says what such a guarantee is worth. The theory can give it for those $A$ that it has proved anyway, and for no others.

:::try second
Take for $A$ the sentence $0 = 1$. What does Löb's theorem say then?
+++ A hint
Here $\Box A \to A$ says that if $0 = 1$ has a proof, then $0 = 1$. For a theory that refutes $0 = 1$ this is the same as saying that $0 = 1$ has no proof.
+++ Ours
*If $T$ proves that no contradiction can be proved in $T$, then $T$ proves a contradiction.* So a theory of this kind that is free of contradiction cannot prove that it is.
:::

:::law Gödel's second theorem
Let $T$ be as in Löb's theorem, and let it refute $0 = 1$. If $T$ does not contradict itself, then $T$ does not prove that it does not contradict itself.
:::

That need not make anybody doubt the theory. Even if it did give the guarantee, what would it be worth? Those who lie also say that they are honest. The guarantee has to come from outside, from a stronger theory or from insight, and there the same question can be asked again.

## Two programs meet

Whether one can trust somebody is a question for two. Two players choose at the same time whether to cooperate or to refuse. If both cooperate, both do well. If both refuse, both do badly. But whoever refuses while the other one cooperates does best of all, and the other one worst. So it seems wise to refuse, and then both do badly.

Now let the players be programs, and let each of them know the *text* of the other one before it decides. Let them use proofs in a theory $T$ that proves nothing false and has the three laws. Here are four players.

- **Kind** always cooperates.
- **Hard** always refuses.
- **Fair** cooperates if there is a proof that the other one will cooperate with it. Otherwise it refuses.
- **Lenient** refuses if there is a proof that the other one will refuse. Otherwise it cooperates.

(One has to grant Fair and Lenient something that no program has. They are told whether there is a proof. A program that searches for one would search for ever if there is none.)

*What will happen? Decide for yourself before you let them meet.*

:::piece meet
:::

:::try fair
Two players of the kind Fair meet. Each waits, as it were, for a proof about the other. One would think that they go round in a circle, and both ways of behaving seem to be possible. What do they do?
+++ A hint
Let $A$ be the sentence "both cooperate". What does $T$ know about $\Box A$?
+++ Ours
Suppose that $A$ has a proof. Then there is also a proof that the first cooperates, and one that the second cooperates. So each of them finds what it needs, and both cooperate. This little argument can be carried out in $T$. So $T$ proves $\Box A \to A$. By Löb's theorem $T$ proves $A$. *They cooperate.*

They have made no agreement, and they need not have the same text. It is enough that each can read the other.
:::

:::try lenient
Lenient gives the other one the benefit of the doubt. That sounds kinder than Fair. What do two of this kind do to each other? And what happens when Fair meets Lenient?
+++ A hint
Try the sentence "both refuse". For the second question remember that a theory cannot prove of anything that it has *no* proof. Why not?
+++ Another hint
If $T$ contradicted itself, it would prove everything. So "$X$ has no proof" implies that $T$ does not contradict itself.
+++ Ours
Let $A$ be "both refuse". If $A$ has a proof, then each finds a proof that the other one refuses, and refuses. So $T$ proves $\Box A \to A$, and by Löb's theorem $A$. *Two lenient players refuse.*

When Fair meets Lenient, a proof that Lenient cooperates would be a proof that something has no proof, namely that Fair refuses. But if a theory proves of any sentence that it has no proof, it proves that it does not contradict itself, because from a contradiction everything follows. By Gödel's second theorem $T$ does not prove this. So Fair finds no proof, and *refuses*.

And Lenient? A proof that Fair refuses would again be a proof that something has no proof, namely that Lenient cooperates. There is none. So Lenient *cooperates*, and is left with the worst result. It is kind, but it cannot prove it.
:::

Mihaly Barasz, Paul Christiano and others described such players in 2014. Two programs that can read each other may trust each other without a promise, by a theorem that began with a sentence that praises itself.

# When the crossing is silent
@ What does the diagonal not tell?

The argument is so short that one is tempted to use it everywhere. Not everything that looks like a diagonal proves something.

:::try false
Here are three arguments. Which of them are wrong, and at which step?

1. *Whole numbers.* Write each whole number with endlessly many zeros in front, and list them: $\dots 0001$, $\dots 0002$, $\dots 0003$ and so on. Change the last digit of the first, the last but one of the second, and so on. The new number is not on the list. So the whole numbers cannot be listed.
2. *Decimals.* On the diagonal write $4$ under a $5$, $8$ under a $9$, and $9$ under every other digit. The new number is not on the list. So no list contains all numbers between $0$ and $1$.
3. *Programs that always answer.* Suppose that they were listed, $q_0, q_1, q_2, \dots$ Then $q_n(n) + 1$ always has a value and belongs to none of them. So the programs that always answer cannot be listed.
+++ A hint
In each case ask two things. Is the new row really not on the list? And is it a thing of the kind that was to be listed?
+++ Ours
All three are wrong as they stand.

*The first.* The new row is not on the list. But it has endlessly many digits other than $0$, and so it is no whole number at all.

*The second.* The new *row* is not on the list, but the new *number* may be. If the list begins with $0.5000\dots$ and all the other digits on the diagonal are neither $5$ nor $9$, the rule gives $0.4999\dots$, and that is the first number again. The conclusion is true, but one has to stay away from $0$ and $9$.

*The third.* The programs that always answer *can* be listed. They are texts. One goes through all texts and leaves out the wrong ones. The new function always has a value, but it is not calculated by any program, because nobody can calculate which texts are to be left out. What is true is what we have proved: no *program* prints this list.
:::

So there is the question whether it is of the kind, and the question what counts as the same. In the decimals two rows counted as the same number. In the list of programs two texts counted as the same if they do the same. Among the sentences it was enough that each can be proved from the other. In every case one has to check that the change $j$ respects this.

## A dial, and a bar

Up to now the entries have been yes and no, digits, or numbers. Let them be positions of a pointer on a *dial*. The rows and columns are named by points of some space, for example by the points of a line or of a surface, and the entry $r(a, b)$ changes without jumps when $a$ and $b$ move. Does the table contain every way to turn the pointer without jumps?

:::try dial
Find a row that changes without jumps and is not in the table. Then replace the dial by a *bar*, so that the entries are numbers from $0$ to $1$. Why does your argument break down now, whatever change you try?
+++ A hint
On the dial there is a change without jumps that leaves no position as it is. On the bar, draw the graph of the change, and also the line $y = x$.
+++ Ours
Turn the pointer on the diagonal by half a circle: $d(b)$ is the position opposite to $r(b, b)$. It changes without jumps, and by the crossing it is not a row. So there is always something missing.

On the bar let $j$ be a map without jumps from the numbers between $0$ and $1$ to themselves. The function $j(x) - x$ is at least $0$ for $x = 0$, and at most $0$ for $x = 1$. As it does not jump, it is $0$ somewhere. *Every* such $j$ leaves some number as it is. So there is no change without jumps that could be used. The crossing is silent.
:::

Does the bar then have a complete table? One would like to say: the obstacle is gone, so there is one. *On trust:* there is none. Rupert McCallum showed that no space can name in this way all functions without jumps from itself to the bar, if one uses the natural notion of when two functions are near each other. The crossing said nothing, and the answer was no all the same. Its silence is not a yes.

## Lists that are complete

But there are also theories that leave no question open. Take the sentences about *all real numbers* that one can form with addition, multiplication, "smaller than", "and", "not" and "for all". *On trust:* Alfred Tarski gave axioms that a program can recognise, and that prove each such sentence or its opposite, always correctly. So there is a complete list of these truths, and for each sentence one can find out by a procedure whether it is true.

How is that possible, when the real numbers contain the whole numbers?

:::try tarski
With this theory one can speak about $\sqrt2$, about ellipses and about systems of equations. Why does the argument that led to the blind spot not work here? What must be impossible to say in this language?
+++ A hint
What did a theory have to be able to speak about?
+++ Ours
One had to be able to write "$e$ is silent". If one could express in this language "$x$ is a whole number", one could write every sentence about whole numbers in it, by speaking only of those real numbers that are whole. Then the list would contain a complete list of the truths about whole numbers. There is none. So *no formula of this language says that $x$ is a whole number*.

The theory is complete because it cannot count. It knows much about curves, and it cannot say "and so on".
:::

So the crossing does not say that everything is out of reach. A language that is poor enough can be mastered completely. As soon as it can speak about its own texts, whether its inventor wanted it to or not, the diagonal can be written down, and then the list has a gap.

# Your turn
@ Can you find the table?

What are the rows, what are the columns, and what is changed? In each of these problems something is on a list, or knows itself.

## Four problems

:::try hypergame
**A second thing that is missing.** Let a subset $S_a$ of $A$ be given for every $a$ in $A$. A *walk* begins at some $a$, goes to an element of $S_a$, from there to an element of that one's set, and so on. It ends if it comes to an element whose set is empty. Call $a$ *safe* if every walk from $a$ comes to an end. Show that the set $E$ of all safe elements is none of the $S_a$. Is it the same set as Cantor's?
+++ A hint
Suppose that $E = S_a$. Is $a$ safe?
+++ Ours
Suppose that $E = S_a$. A walk from $a$ goes first to an element of $E$, if it goes anywhere, and from there every walk comes to an end. So $a$ is safe, that is, $a$ belongs to $E = S_a$. So from $a$ one may go to $a$, and again to $a$, and so on for ever. So $a$ is not safe, a contradiction.

Cantor's set contains all $b$ that do not belong to $S_b$. A safe $b$ does not belong to $S_b$, for otherwise one could stay there for ever. So $E$ is contained in Cantor's set. But it may be smaller. Let $A = \{1, 2\}$, $S_1 = \{2\}$ and $S_2 = \{1\}$. Then neither $1$ nor $2$ belongs to its own set, and Cantor's set is $\{1, 2\}$. But one can walk to and fro for ever, so $E$ is empty.

William Zwicker found this with a game. In *Hypergame* the first player chooses any game that is certain to come to an end, and then the two play that game. Is Hypergame certain to come to an end? If it is, one may choose Hypergame, and in it Hypergame again, and so on for ever.
:::

:::try unbeatable
**Rock, paper, scissors.** Two programs play against each other. Each is given the number of the other one, and answers with $0$, $1$ or $2$ for rock, paper and scissors. Show that for every program that always answers there is another one that always answers and that beats it. Then find a program that beats *every* program that always answers. Why do the two not contradict each other?
+++ A hint
You know the text of your opponent. What will they do against you? For that you have to know who you are.
+++ Another hint
And what does the second program do when it meets itself?
+++ Ours
Let $P$ always answer. Consider the program: *Let $e$ be my own number. Calculate what $P$ plays against $e$, and play what beats it.* It always answers, whomever it meets, because $P$ answers $e$. Against $P$ it wins.

For the second question let $U$ do the following when it is given $b$: *Let $e$ be my own number. Calculate $p_b(e)$, and play what beats it.* If $p_b$ always answers, $U$ gets the move of the opponent and beats it.

The first result does not apply to $U$, because $U$ does not always answer. When it meets itself, it wants to know what it will do, and for this it wants to know what it will do, and so on. At the crossing it is silent. By the first result it could not be otherwise. A program that beats all those that always answer cannot be one of them.
:::

:::try berry
**The first thing that cannot be named.** Let a *description* of a finite row of $0$ and $1$ be the text of a program that answers $0$ with this row. (We let the answers be such rows here.) Let the alphabet have $s \ge 2$ signs. First show that for each $n$, fewer than $s^n$ rows have a description with fewer than $n$ signs. Now let $T$ be a theory whose axioms a program recognises, and which proves nothing false. Show that there is an $n$ such that $T$ does not prove of a single row that it has no description with fewer than $n$ signs. And yet this is true of all rows except finitely many.
+++ A hint
For the second part consider "the first row of which $T$ proves that it has no description with fewer than $n$ signs". What have you just done?
+++ Another hint
Write a program that finds this row. How does the length of its text grow with $n$?
+++ Ours
There are $1 + s + \dots + s^{n-1}$ texts with fewer than $n$ signs, and this is less than $s^n$. Each describes at most one row.

Let $B_n$ be the program: *Go through all proofs of $T$ until one proves of some row that it has no description with fewer than $n$ signs. Answer with this row.* The text of $B_n$ is the same for all $n$, except that the number $n$ stands in it. If $c$ is the length of the rest, then $B_n$ has $c$ signs and the digits of $n$, and for all large $n$ this is less than $n$. For such an $n$ suppose that $T$ proves the sentence for some row. Then $B_n$ finds a row of this kind and answers with it. So this row has a description with fewer than $n$ signs, namely $B_n$. So $T$ has proved something false.

Take an alphabet with two signs, and toss a coin a million times. The result almost certainly has no description that is much shorter than itself. But if $n$ is large enough for $T$, then $T$ proves of no row at all that it needs $n$ signs or more. The truths that are not proved are not rare here. They are nearly all.

The thought goes back to a sentence that Bertrand Russell owed to the librarian G. G. Berry: "the least number that cannot be named in fewer than so many words" has just been named. Gregory Chaitin made a theorem of it.
:::

:::try total
**Certain to answer.** Let $T$ be a theory whose axioms a program recognises, and which proves nothing false. Show that there is a program that always answers, and of which $T$ does not prove that it always answers. Do not use a program that knows its own number.
+++ A hint
Which programs would you like to have on a list?
+++ Ours
Go through all proofs of $T$, and list all those programs of which $T$ proves that they always answer. (After each proof that has been checked, print also some simple program that always answers, so that the list goes on in any case.) As $T$ proves nothing false, all of them do always answer. So we have a program that prints an endless list of programs that always answer. Now take the diagonal and add $1$. The new program always answers, and it does not do the same as any program on the list. So it is not on the list, and $T$ does not prove of it that it always answers.

That is a second proof of Gödel's theorem, for theories that prove nothing false. And one learns something more about the true sentence that is missing. With the staircase in place of the diagonal, one gets a program that always answers, and whose values grow faster than those of every program of which $T$ can prove this.
:::

## Still open

How small can something be that nobody can settle? Go back to the machines with their few states. For five states every machine has been understood. *On trust:* there is a machine with $745$ states that never stops, unless the usual axioms of set theory contradict themselves, and so these axioms, if they do not contradict themselves, do not prove that it never stops. Somewhere between $5$ and $745$ begins what our axioms cannot decide. Nobody knows where.

And with six states there is a machine that people call Antihydra. It does nothing but this. Begin with $8$. In each step multiply by $\frac32$, and if the result is not a whole number, round it down:
$$8 \to 12 \to 18 \to 27 \to 40 \to 60 \to 90 \to 135 \to 202 \to \dots$$
The machine stops when there have been more than twice as many odd numbers as even ones. If the numbers are as mixed as they look, this will almost certainly never happen. Nobody has proved it. It may be that the proof is hard. It may also be that there is none, and then we may never find out that this is the reason.

:::answer 3
**Can a list be complete?** Answer for the last time. Say what a list pays for being complete, and how one sees that something is missing.
:::

:::ours
**Our answer.** Yes, if the things on it cannot do too much. One goes down the diagonal and changes every entry by a rule. Either the result is not on the list, and then the list is not a complete list of *all* rows. Or it is on the list, and then the rule must leave some entry as it is.

So a list on which one can write down its own changed diagonal has to pay for being complete. The list of all programs is complete, and it pays with programs that never answer. In return it has programs that know their own text. A list of truths cannot pay in this way, because a sentence about whole numbers is either true or false. So no program prints them all, and whatever theory one chooses, it leaves a question open. It cannot even vouch for itself, except where it need not.

One line does all this. The work is in finding out whether the changed diagonal is a thing of the kind that was promised, and what counts as the same. Where every change leaves something as it is, the line says nothing. Where a language is too poor to speak about its own texts, a complete list may exist.
:::

:::found
- The crossing, and its two directions
- Fractions, texts and solutions of equations can be listed, and numbers and sets cannot
- Numbers that solve no equation, and functions that overtake a whole list
- Why some programs never answer, why nobody can tell which, and why the gaps cannot be filled
- Programs that know their own number, and what no program can find out about programs
- Gödel's theorem, for theories that only do not contradict themselves, and an open question for each of them
- Why there is no word for truth, and what a theory can say of its own proofs
- Two programs that trust each other because of a theorem
- Where the argument is silent
:::
