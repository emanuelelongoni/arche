title: A small sheet of paper
question: What can be recognised with a finite memory?
design: finite-memory
needs: binary numbers, remainders, Fermat's little theorem, induction, proof by contradiction
colour: #006a6a
form: chapters

# A voice that may stop
@ What must one write down?

Somebody reads a number to you over the telephone, in binary, one digit after the other. It may have a million digits. You never know which one is the last. When the voice stops, you must say at once whether the number is divisible by $3$. You have a pencil, a rubber and a sheet of paper that is so small that only one sign fits on it.

:::piece voice
:::

*Hear a digit, then change your sign or leave it.* What a sign shall mean is for you to decide. When the voice stops, answer. Try the sheet first. The circles show one way to do it, and there you choose the digits yourself.

In the decimal system one looks at the end of a number in order to know whether it is divisible by $2$, $4$ or $5$. Perhaps the last few digits are enough here too?

:::try lastdigits
Suppose that you remember the last ten digits and nothing else. Show that you will sometimes be wrong. Why does it not help to remember the last thousand?
+++ A hint
Find two numbers that end alike and have different remainders on division by $3$.
+++ Ours
Take ten noughts, and a $1$ followed by ten noughts. The last ten digits are the same. The first number is $0$ and divisible by $3$, the second one is $2^{10}$ and is not. So one of the two answers is wrong. The same is true with a thousand noughts, since no power of $2$ is divisible by $3$.

So the first digit of a number with a million digits may decide everything, and yet nobody can keep a million digits.
:::

:::try remainder
Let $x$ be the number that has been read up to now. The voice says one more digit $a$, which is $0$ or $1$. What is the number now? What do you have to know of $x$?
+++ A hint
What does a nought at the end of a binary number do? And a one?
+++ Ours
The new number is $2x + a$. Its remainder on division by $3$ depends only on $a$ and on the remainder of $x$. For if $x = 3k + r$, then $2x + a = 3 \cdot 2k + (2r + a)$.

So one writes down the remainder $r$ and nothing else. From $0$ the digit $0$ leads to $0$ and the digit $1$ to $1$. From $1$ they lead to $2$ and to $0$, and from $2$ to $1$ and to $2$. Before the first digit the sheet shows $0$. At the end the answer is yes if it shows $0$.
:::

That is all one needs, for a number as long as one likes. Of everything that has been said, a single sign is left, and it can have three values.

:::law A machine
A *machine* has finitely many *notes*. One of them is the note at the beginning, and some of them mean *yes*. For each note and each letter it is fixed which note comes next. The machine *recognises* a set of words if, for every word, it ends on a yes exactly when the word belongs to the set.
:::

A word is any finite row of letters from a finite alphabet, also the empty one. Here the letters are $0$ and $1$. The empty row counts as the number $0$, and noughts in front do no harm.

:::try both
Now the voice reads a number, and you shall say whether it is divisible by $3$ *and* by $5$. A friend sits beside you. How do you do it together, and how many notes would one person need alone? What changes if one asks for "or" in place of "and"? What if somebody only wants to know whether it is *not* divisible by $3$?
+++ Ours
You note the remainder for $3$, the friend that for $5$. At the end both must say yes. One person alone can write both notes side by side on one sheet, and there are $3 \cdot 5 = 15$ pairs. For "or" the pairs are the same, and only the list of those that mean yes is a different one. For "not" one keeps the machine and exchanges the notes that mean yes with all others.

Nothing in this has to do with numbers. If two machines have $m$ and $n$ notes, then $mn$ pairs are enough for "and" and for "or", and for "not" no further note is needed.
:::

:::law Side by side
If two sets of words over the same alphabet can be recognised by machines, so can the words that are in both, the words that are in at least one, and the words that are not in the first one.
:::

So there is a machine for the numbers that are divisible by $1001$. Its notes are the remainders, and there are $1001$ of them. Would it work with fewer? And is there a machine for the prime numbers? For that one would have to know what a note *is*. We have said how to use it, but not what it must hold.

:::answer 0
Remainders fit on a small sheet, and the last digits are not enough. **What can be recognised with a finite memory?** Write down what you believe now, even if it is only an example of something for which no sheet is large enough.
:::

# What may still come
@ When does one remember too much?

The voice begins again, but this time with the units. After the units it reads the twos, then the fours, and so on. Now each digit has a weight. The weights $1, 2, 4, 8, \dots$ have the remainders $1, 2, 1, 2, \dots$ on division by $3$. So you note two things: the remainder $r$ of what has been added up, and the remainder $e$ of the next weight. That makes $3 \cdot 2 = 6$ notes, and each of them occurs.

:::piece futures
:::

*Choose two of the six notes.* Below stand all rows of at most three digits that may follow. A filled mark says that the number is then divisible by $3$. Are there two notes that need not be told apart?

:::try compare
Compare the note $r = 1$, $e = 1$ with the note $r = 2$, $e = 2$. What must the rest of the number be, so that the whole is divisible by $3$? How many notes are really needed?
+++ A hint
Let the digits that still come, read in the same way, have the value $v$. What do they add to the sum?
+++ Ours
The rest adds $e v$. In the first case $1 + v$ must be divisible by $3$, so $v$ has the remainder $2$. In the second case it is $2 + 2v = 2(1 + v)$, and again $v$ must have the remainder $2$. *The two notes hope for the same thing.* Whoever has forgotten which of them it was will never regret it.

In the same way $r = 1$, $e = 2$ goes together with $r = 2$, $e = 1$, where $v$ must have the remainder $1$. The two notes with $r = 0$ go together as well. So three notes are enough.
:::

There were two things in the note, and one of them was superfluous, though both were right. What counts is not what has happened. It is what may still happen.

:::law The future of a word
Let $L$ be a set of words. The *future* of a word $u$ is the set of all words $v$ for which $u$ followed by $v$ is in $L$.
:::

We write $uv$ for $u$ followed by $v$. The future of $u$ contains the empty word exactly if $u$ itself is in $L$.

:::try fewest
Show two things. First, a machine that recognises $L$ has at least as many notes as there are different futures. Second, if there are only finitely many futures, there is a machine with exactly so many notes.
+++ A hint
For the first one: two words lead to the same note. What do you know about their futures?
+++ Another hint
For the second one take the futures themselves as notes. What is the future of $ua$, if one knows that of $u$?
+++ Ours
*First.* If $u$ and $u'$ lead to the same note, then for every $v$ the words $uv$ and $u'v$ also lead to the same note. So both are in $L$ or neither is, and $u$ and $u'$ have the same future. So words with different futures need different notes.

*Second.* Let the notes be the futures. At the beginning the note is the future of the empty word, which is $L$ itself. If the note is the future of $u$ and the letter $a$ comes, the next note is the future of $ua$. This is determined by the old note: it consists of all $v$ for which $av$ is in the future of $u$. A note means yes if it contains the empty word. So after a word $u$ the machine shows the future of $u$, and says yes exactly if $u$ is in $L$.
:::

:::law The smallest machine
A set $L$ of words can be recognised by a machine exactly if all words together have only finitely many different futures. Then the number of futures is the smallest possible number of notes.
:::

John Myhill and Anil Nerode proved this in Chicago in 1957. It answers our question, in a way. It also turns it round: a memory is not a record of the past. *To remember is to have an opinion about the future.*

:::try odd
The voice reads from the largest digit on again. Let $m$ be an odd number. Show that the machine that notes the remainder on division by $m$ has no note too many. And how many notes does one need for divisibility by $4$?
+++ A hint
Two different remainders $r$ and $s$. Find digits after which one of the numbers is divisible by $m$ and the other one is not.
+++ Another hint
If $k$ digits with the value $t$ follow, $x$ becomes $2^k x + t$.
+++ Ours
Every remainder occurs. Let $r \ne s$ be two of them. Choose $k$ with $2^k \ge m$. Among the numbers $t = 0, 1, \dots, m - 1$ there is one for which $2^k r + t$ is divisible by $m$, and it can be written with $k$ digits. After these digits the first number is divisible by $m$. The second one has the same remainder as $2^k (s - r)$, and this is not divisible by $m$, for $m$ is odd and does not divide $s - r$. So the two remainders have different futures. For $1001$ one needs $1001$ notes.

For $4$ the remainders $1$ and $3$ have the same future. Now neither is divisible by $4$, and after one more digit $a$ both numbers have the remainder $2 + a$. So three notes are enough. Fewer are not: only the remainder $0$ means yes, and after a further $0$ the remainder $2$ becomes a yes, but $1$ does not.
:::

:::read R:dev.nt.division.linear-congruence.what-remainders-keep | What can one still do when only remainders are kept?
Why one may calculate with remainders as if they were numbers, and when one may divide.
:::

# A lucky machine
@ What does one gain by guessing?

The voice reads letters now, $a$ and $b$, and stops when it likes. *Was the third letter from the end an $a$?*

A lucky machine finds this easy. It waits. At some $a$ it says "this is the one", and then it counts two more letters. If the voice stops exactly then, it was right. It needs four notes: waiting, and "this was the last", "this was the last but one", "this was the third from the end".

:::piece lucky
:::

*Press letters.* All notes are filled on which the lucky machine could be now.

Such a machine may have several next notes for one letter, or none. It may also have several notes at the beginning. It *accepts* a word if there is *some* way through the notes, along the letters of the word, from a beginning to a yes. Nobody has to find this way, and no chance is meant. It is a word for "there is".

:::try honest
How many notes does an honest machine need for the third letter from the end? And for the tenth?
+++ A hint
Two words have ten letters each and are different. What could follow, so that the answers differ?
+++ Ours
It is enough to keep the last $k$ letters, for the $k$-th letter from the end. At the beginning one pretends that $k$ letters $b$ have been read. These are $2^k$ notes, so eight, and $1024$ for the tenth letter.

Fewer do not suffice. Let $u$ and $u'$ be two different words with $k$ letters. They differ at some place, say at the $i$-th. Let $i - 1$ further letters follow. Then this place has become the $k$-th from the end, and exactly one of the two words has an $a$ there. So all $2^k$ words with $k$ letters have different futures.
:::

Eleven notes with luck, and $1024$ without. Does luck perhaps reach something that honest work can never reach?

:::try subsets
A lucky machine has $n$ notes. Show that there is an honest one that recognises exactly the words which the lucky one accepts.
+++ A hint
In the piece you have seen it at work. What do the filled circles do when a letter comes?
+++ Ours
Follow *all* guesses at once. The honest machine writes down the set of all notes on which the lucky one could be now. If a letter comes, the next set consists of all notes to which an arrow with this letter leads from a note in the set. So the next set depends only on the old set and on the letter. At the beginning it is the set of the notes for the beginning. A set means yes if it contains a yes.

After a word this set contains exactly those notes to which some way along the word leads. So the honest machine says yes exactly if there is a way to a yes. A set of $n$ things has $2^n$ parts, so there are at most $2^n$ notes.
:::

:::law Luck is not needed
Whatever a lucky machine with $n$ notes accepts, an honest machine with at most $2^n$ notes recognises. There are sets for which $n$ lucky notes are enough and an honest machine needs at least $2^{n-1}$.
:::

Michael Rabin and Dana Scott introduced such machines in 1959 and proved that they reach nothing new. Luck makes the *description* short. That is a great help when one looks for a machine, for one may write down what one would like to guess and leave the honest work to the sets.

:::try exchange
For an honest machine "not" was easy: exchange the notes that mean yes with the others. Why does this fail for a lucky one? Give a small example.
+++ A hint
When does a lucky machine *not* accept a word?
+++ Ours
It does not accept if *all* ways end on a no. If one exchanges the notes, it accepts whenever *some* way ends on a former no. These are different things.

Let there be the single letter $a$ and two notes, $p$ at the beginning and $q$, which means yes. From $p$ the letter leads to $p$ or to $q$. The word $a$ is accepted. After the exchange $p$ means yes, and $a$ is still accepted. So first make the machine honest, and then exchange.
:::

## Backwards

:::try turn
A machine recognises a set $L$ of words. Show that there is also a machine for the words of $L$ *read backwards*.
+++ A hint
Draw the notes as circles and the steps as arrows. Then turn all arrows round.
+++ Ours
Turn all arrows round. The notes that meant yes are now the beginnings, and the old beginning is the only yes. This is a lucky machine, for several arrows with the same letter may leave a note now, or none. A word leads backwards along the arrows from an old yes to the old beginning exactly if, read the other way, it led from the beginning to this yes. Then make the machine honest.
:::

So a voice that begins with the units can never be the cause of failure. But something odd happens here. Do it with *any* honest machine from which the notes that no word reaches have been struck out: turn the arrows round, follow the sets, and keep only the sets that occur. Nobody has looked for notes with equal futures.

:::try twice
Show that the new machine nevertheless has *no note too many*. What do you get if you do the same thing once more?
+++ A hint
Its notes are sets $S$ of old notes. Let $q$ be an old note in $S$ and not in $S'$. Which word tells $S$ and $S'$ apart?
+++ Another hint
Some word $u$ leads the old machine from its beginning to $q$, and to no other note.
+++ Ours
Let $S \ne S'$ be two sets that occur, and let $q$ be in one of them and not in the other. The old machine reaches $q$ by some word $u$. As it is honest, $u$ leads from the beginning to $q$ and nowhere else. So after the arrows have been turned, $u$ read backwards leads to the old beginning from $q$, and from no other note. This is the only yes. So $u$ read backwards is in the future of the set that contains $q$ and not in that of the other one. All notes have different futures, and all are reached. This is the smallest machine for the words read backwards.

Now do it again. The new machine is honest and all its notes are reached. So one gets the smallest machine for the words read backwards twice, and that is $L$ itself.
:::

:::law Twice round
Turn round all arrows of a machine and make it honest, keeping only what is reached. Do this twice. The result is the smallest machine for the same words.
:::

Janusz Brzozowski published this in 1963. For the first round to do its part the machine at the beginning need not even be honest. The first round makes an honest one of it, and that is all the second round asks for.

:::answer 1
Different futures need different notes, and luck does not reach further than honest work. **What can be recognised with a finite memory?** Compare with your first answer.
:::

# A machine that proves theorems
@ Can one read all numbers at once?

There are coins of $3$ and of $7$. Which amounts can be paid exactly? $12 = 4 \cdot 3$, $13 = 3 + 3 + 7$, $14 = 7 + 7$. But $11$ cannot be paid. It seems that from $12$ on everything works. That is a statement about infinitely many numbers. A machine with a small sheet of paper shall prove it.

We begin with something simpler. Three numbers $x$, $y$, $z$ are written under each other, in binary, and the short ones are filled up with noughts in front. The voice reads them *column by column*, beginning with the units. So a letter is now a column of three digits, and there are eight letters.

:::try column
Find a machine that says yes exactly if $x + y = z$.
+++ A hint
Do it as at school. What do you say to yourself when you go on to the next column?
+++ Ours
One needs only the carry, $0$ or $1$. If the carry is $c$ and the column has the digits $a$, $b$ and $d$, the last digit of $a + b + c$ must be $d$. If it is not, everything is lost, and that is a third note, from which nothing leads away. If it is, the other digit of $a + b + c$ is the new carry. One begins with the carry $0$, and yes is the carry $0$.

Further noughts in front change nothing. They keep the carry $0$, and they do not make a yes of the carry $1$ either, for then $1$ would be missing in the sum.
:::

So a finite memory can check sums of any length. Now to the coins. An amount $n$ can be paid if *there are* numbers $x$ and $y$ with $3x + 7y = n$. And "there is" is what a lucky machine is good at.

:::try pay
The voice reads only $n$, with the units first. Find a lucky machine that accepts $n$ exactly if it can be paid.
+++ A hint
Guess the digits of $x$ and $y$, one after the other. How large can the carry become?
+++ Ours
In each step guess a digit $a$ of $x$ and a digit $b$ of $y$. If the carry is $c$, look at $s = 3a + 7b + c$. The last digit of $s$ must be the digit $d$ of $n$ that has just been read. If it is, $\frac{s - d}2$ is the new carry. If not, this guess has failed.

The carry begins with $0$. If it is at most $9$, $s$ is at most $3 + 7 + 9 = 19$, and the new carry is again at most $9$. So ten notes are enough. When $n$ has been read, all is well if the carry is $0$. More digits in $x$ or $y$ would not help, for $x$ and $y$ are not larger than $n$.
:::

:::piece pay
:::

*Enter the digits of an amount, the units first.* The filled circles are the carries that are possible for some $x$ and $y$.

Now make this machine honest. Its notes are sets of carries, and of the $1024$ sets only $16$ occur. After they have been sorted by their futures, nine are left. In the same way there is a machine for the numbers that are at least $12$. Put the two side by side, and look whether some word leads to "at least $12$, and cannot be paid". One need not try infinitely many words. *One looks whether an arrow leads there.* No arrow does. So every amount from $12$ on can be paid, and that is a proof.

It works because the statement has been taken apart into small words: *and*, *or*, *not*, *there is*. For each of them we have something that can be done with machines.

:::try exists
A machine reads the columns of two numbers $x$ and $y$, units first, and says yes exactly for the pairs that have some property. Noughts in front never change its answer. Build a machine that reads only $x$ and says yes exactly if *there is* a suitable $y$. Watch out: $y$ may have more digits than $x$.
+++ A hint
Strike out the second row. What has been a column is now a digit and a guess.
+++ Another hint
When $x$ is finished, the machine may go on for itself, with noughts for $x$.
+++ Ours
Strike out the row of $y$. For each digit of $x$ there are now two arrows, one for each guess of the digit of $y$. This is a lucky machine.

If $y$ is longer than $x$, digits are missing at the end. So change the list of the notes that mean yes. A note shall now mean yes if from it one can reach an old yes by reading only noughts for $x$, as many as one likes or none, with any digits for $y$. This list can be found, as there are finitely many notes and arrows.

Now a number $x$ is accepted exactly if some $y$ fits, and noughts in front of $x$ again change nothing. At last make the machine honest, so that "not" can be applied to it later.
:::

:::law Sums can be decided
There is a method that finds out for *every* statement about the numbers $0, 1, 2, \dots$ whether it is true, if it is built from sums and equality, from "and", "or", "not", "there is a number" and "for all numbers", and from single given numbers.
:::

One builds a machine for each part of the statement, from the inside to the outside. Sums are the machine with the carry. "And", "or" and "not" are machines side by side and an exchange. "There is" strikes out a row. "For all $x$" means "there is no $x$ for which it is false". At the end no row is left, and the statement is true or false according to whether the note at the beginning means yes.

Mojżesz Presburger proved in 1929 that there is such a method, in another way. It can take very long. Each "there is" can make $2^n$ notes out of $n$, and the next "not" forces one to carry this out. It has been proved that in the worst case every method needs a number of steps that grows even faster than $2^n$ with the length of the statement. But this one always comes to an end.

And with products? "There are $x$ and $y$, both larger than $1$, with $x \cdot y = n$" speaks about primes. For statements with sums *and* products there is no such method, [not even for those that only say that an equation has a solution](A:logic.diagonal.mrdp). Alonzo Church was the first to prove that there is no method for all of them. So there must be a place where the small sheet fails, and it must lie somewhere near multiplication.

:::read R:dev.logic.sentences.quantifiers.always-awake | What changes if "every" and "some" change places?
At every moment somebody is awake. Is somebody awake at every moment?
:::

# What a word does
@ May one exchange a piece in the middle?

The words $1$ and $01$ stand for the same number. Somebody has dictated a long binary number, beginning with the largest digit. In the middle a $1$ is replaced by $01$.

:::try swap
Can this change the answer to the question whether the number is divisible by $3$?
+++ A hint
Try what stands in front of the piece.
+++ Ours
Yes. The word $11$ is $3$. If one replaces the second $1$ by $01$, it becomes $101$, and that is $5$. After the first digit the note is $1$ and not $0$, and from there the two pieces lead to different places.

From the beginning they lead to the same note. But a piece in the middle does not begin at the beginning.
:::

So for a piece it is not enough to know where it leads from the beginning. One has to know where it leads *from each note*. A word is a table: under each note stands the one to which it leads.

:::piece maps
:::

*Press digits.* The three threads show where the word leads from the notes $0$, $1$, $2$. How many different pictures are there?

:::try six
For divisibility by $3$, find all tables that occur. Why can two threads never meet here?
+++ A hint
What does the digit $0$ do with the three remainders, and what does the $1$ do?
+++ Ours
The digit $0$ sends $0, 1, 2$ to $0, 2, 1$. It exchanges two notes. The digit $1$ sends them to $1, 0, 2$, and exchanges two others. So each digit only puts the three notes in another order, and so does each word. Three things can be put in $6$ orders, and all of them occur: the empty word, $0$, $1$, $01$, $10$ and $010$.
:::

:::try same
Two words have the same table for some machine. Show that one may be exchanged for the other inside every word, and the machine gives the same answer. Then show the converse for the *smallest* machine: if two words may be exchanged everywhere, they have the same table.
+++ A hint
For the converse suppose that from some note $q$ the two words lead to different notes. How do you bring $q$ into play?
+++ Ours
Let $w$ and $w'$ have the same table. In the word $uwv$ the piece $u$ leads to some note $q$. From there $w$ and $w'$ lead to the same note, and $v$ goes on from it in the same way.

Conversely, let $w$ and $w'$ lead from $q$ to different notes. In the smallest machine every note is reached, so some word $u$ leads to $q$, and different notes have different futures. So there is a $v$ for which exactly one of $uwv$ and $uw'v$ is accepted.
:::

A machine with $n$ notes has at most $n^n$ tables, for under each of the $n$ notes there stand one of $n$. The table of $ww'$ can be calculated from those of $w$ and $w'$: look up the first, then the second. So a word of a million digits need not be read from left to right. Cut it into a thousand pieces and give them to a thousand people. Each finds the table of their own piece, without knowing what stands before it, and then one puts the thousand tables together.

:::law Finitely many tables
A set of words can be recognised by a machine exactly if all words can be sorted into finitely many kinds, so that words of the same kind may be exchanged inside every word without changing whether it belongs to the set.
:::

One direction we have seen. For the other one take $u$ and $u'$ of the same kind. Then $uv$ and $u'v$ always belong to the set together or not at all, so they have the same future, and there are only finitely many futures.

## Losing the way

With three remainders the threads never meet. In other machines they do, and that is sometimes welcome. Suppose that you no longer know on which note your machine is. Is there a word after which you know it again, *whatever it was*?

:::piece lost
:::

*The machine could be on any of the four notes.* The letter $a$ moves every note one place on. The letter $b$ moves only the last one, to the first. Bring all four together, with as few letters as you can.

:::try meet
Suppose that for any *two* notes of a machine there is a word that leads both to the same note. Show that there is a word that leads *all* notes to the same one. How long is it at most, if there are $n$ notes?
+++ A hint
Bring two together, then two of those that remain.
+++ Another hint
How long is a shortest word that brings two notes together? Which pairs does one pass on the way?
+++ Ours
Take two notes and a word that brings them together. After it at most $n - 1$ notes are possible. Take two of these, and so on. After at most $n - 1$ rounds only one is left.

A shortest word that brings two notes together passes a pair of different notes with each letter, and no pair twice, since otherwise one could leave out what lies between. There are $\frac{n(n-1)}2$ pairs. So all together at most $(n-1) \cdot \frac{n(n-1)}2$ letters are needed.
:::

For four notes that is $18$. In the piece nine letters are enough, and fewer are not.

## Walking back

Until now the voice could not be asked to repeat anything. Let the word now stand on a long strip. The machine begins on the first letter, and with each step it goes one place to the right *or to the left*. It accepts if it leaves the strip at the right end on a yes. It may walk to and fro as often as it likes, but it cannot write.

:::try crossing
Does this help it to recognise more? Cut the strip somewhere. Let $u$ be the piece on the left. What does the rest of the strip ever learn about $u$?
+++ A hint
The machine goes over the cut to the right, comes back, goes over it again. What happens on the left each time?
+++ Another hint
Make a table for $u$ with $n + 1$ lines.
+++ Ours
The rest learns only two things. *On which note does the machine first leave $u$ at the cut?* And *for each note $q$: if it comes back into $u$ from the right on the note $q$, on which note does it leave $u$ at the cut again?* In each case the answer may also be "never", for it can fall off on the left or walk to and fro for ever.

This is a table with $n + 1$ lines, and each line has one of $n + 1$ entries. If $u$ and $u'$ have the same table, then for each $v$ the machine crosses the cut in $uv$ and in $u'v$ on the same notes in the same order. So it accepts both or neither. So $u$ and $u'$ have the same future. There are at most $(n+1)^{n+1}$ tables, and with the empty word at most one more future. So a machine that only goes forward can do the same.
:::

:::law Walking back is not needed
A machine that may walk to and fro on the word, but cannot write, recognises nothing that a machine cannot recognise that reads the word once from left to right.
:::

This, too, was proved by Rabin and Scott in 1959. Guessing, turning round, going back: all of them shorten the way, and none of them leads out. It is time to look for what is outside.

# Too much for any sheet
@ How can one be sure that no number of notes is enough?

First come some letters $a$, then some letters $b$. *Are there equally many?*

:::try equal
Show that no machine recognises the words $a^n b^n$, that is $n$ letters $a$ followed by $n$ letters $b$, for all $n = 0, 1, 2, \dots$
+++ Ours
After $a^n$ the word $b^n$ is a good rest, and after $a^m$ with $m \ne n$ it is not. So the words $a, a^2, a^3, \dots$ all have different futures. These are infinitely many, and each needs a note of its own.
:::

That was easy, since the futures lay open. For the prime numbers they do not. After $1011$, which rows of digits lead to a prime? Nobody can say it in a useful way. There one needs another look at the same thing.

A machine has $n$ notes, and a word is longer than that. Then on its way through the word the machine shows some note *twice*. Between these two moments it has gone in a circle. It does not know this. It would go round this circle twice, or ten times, or not at all, and end in the same way.

:::law The circle
Let a machine have $n$ notes, and let it accept a word $w$ with at least $n$ letters. Then $w$ can be cut into three pieces $xyz$, where $y$ is not empty and $xy$ has at most $n$ letters, so that *all* the words $xz$, $xyz$, $xyyz$, $xyyyz$, … are accepted.
:::

For along the first $n$ letters the machine shows $n + 1$ notes, the one at the beginning included. So one of them comes twice, and $y$ is what is read in between. This is also in the paper of Rabin and Scott.

It is a weapon against machines, and it is used like a game. Somebody claims to have a machine with $n$ notes. You choose a word. They show you where the circle lies. You choose how often it is run through, and get a word on which the machine errs.

:::piece cutting
:::

*Somebody claims to have a machine with four notes.* The marked piece is the circle. Choose how often it is repeated, so that the machine is wrong. Try all three sets.

:::try primes
Show that no machine recognises the prime numbers in binary, read from the largest digit on. You may use Fermat's little theorem: if $p$ is an odd prime, $2^p$ and $2$ have the same remainder on division by $p$.
+++ A hint
Suppose that there is a machine with $n$ notes. Take a prime $p$ larger than $2^n$, and repeat the circle. Two or three times may give a prime again. Which number of times has something to do with $p$?
+++ Another hint
Repeat it $p$ times, and calculate with remainders on division by $p$. If $y$ has $l$ digits, repeating it multiplies its value by $1 + 2^l + 2^{2l} + \dots$
+++ Ours
There are infinitely many primes, so there is one with $p > 2^n$. It has more than $n$ digits. Cut it into $xyz$ as above, and let $y$ have $l$ digits, with $1 \le l \le n$. We show that $x$, then $p$ times $y$, then $z$ is a number that has *the same remainder* on division by $p$ as $xyz$, namely $0$. Since it is longer than $p$ and begins with the same $1$, it is larger than $p$, so it is not a prime. But the machine accepts it.

By Fermat's theorem $2^{lp} = (2^p)^l$ has the same remainder as $2^l$. So it makes no difference for the remainder whether $x$ is moved to the left by $lp$ places or by $l$ places.

The $p$ copies of $y$ have together the value of $y$ times $s$, where $s = 1 + 2^l + 2^{2l} + \dots + 2^{(p-1)l}$. Now $s \cdot (2^l - 1) = 2^{lp} - 1$ has the same remainder as $2^l - 1$. And $2^l - 1$ is not divisible by $p$, for it lies between $0$ and $2^n < p$. So one may divide by it, and $s$ has the remainder $1$. So the copies together count as much as one.
:::

So the sheet is too small for the primes, however large it is. And it does not help to read them from the units on, since one could turn the machine round.

## A test that says nothing

The third set in the piece could not be caught. It consists of the words that have first some letters $c$, then some $a$, then some $b$, each perhaps none, with one condition: *if there is exactly one $c$, there are as many $a$ as $b$.*

:::try silent
Show that in every nonempty word of this set a piece $y$ at the beginning can be repeated or left out as in the law of the circle. Show that nevertheless no machine recognises it.
+++ A hint
How many letters $c$ does the word have? With two of them one has to be careful.
+++ Another hint
For the second part look at the futures of $c\,a^n$.
+++ Ours
If the word has exactly one $c$, let $y$ be this $c$. Without it there is no $c$, and with more copies there are at least two. In both cases there is no condition. If it has exactly two, let $y$ be both. Then there are none, two, four, and so on, but never one. If it has three or more, let $y$ be one of them. At least two always remain. If it has none, let $y$ be the first letter. There is never a $c$, and the order stays right.

But after $c\,a^n$ the rest $b^n$ is good, and after $c\,a^m$ with $m \ne n$ it is not. So there are infinitely many futures.
:::

So if the circle finds an error, there is no machine. If it finds none, one knows nothing. The futures always give the answer. The circle is only easier to use.

## The cube

Here is another kind of outside. Think of a toy with finitely many moves, each of which can be undone by moves of the toy, like the coloured cube whose layers one turns. Somebody calls out moves. When they stop, you say *whether the toy is again as it was at the beginning*. You may not touch a cube, you have only a sheet of paper.

:::try undo
Show that one needs exactly as many notes as there are positions which can be reached.
+++ A hint
As many are enough. For the other direction: two rows of moves lead to different positions. What does one call out next?
+++ Ours
The position itself is a sufficient note. Conversely, let $u$ and $u'$ lead from the beginning to different positions. Let $v$ be a row of moves that undoes $u$ step by step. Then after $uv$ the toy is as it was at the beginning. If this were also true after $u'v$, then $v$ would lead from two different positions to the same one. But each move can be undone, so no move does that, and no row of moves. So $u$ and $u'$ have different futures.
:::

:::law Back at the beginning
A finite memory can tell whether a toy with moves that can be undone is back at its beginning exactly if only finitely many positions can be reached. It needs one note for each of them.
:::

For the cube this means more than forty million million million notes, and that is finite. For a walker on endless squared paper who hears "north, east, east, south" no sheet is enough, though the question looks much simpler. A sheet of paper cannot find the way home from everywhere, unless there are only finitely many places to be.

:::answer 2
Equal numbers, primes and the endless plane are out of reach, and guessing and walking back do not help. **What can be recognised with a finite memory?** What do you say now? How would you *find out*, for a set that somebody puts before you?
:::

# A finite list
@ How much must one test to know everything?

Two programmers have written machines for the same task, with ten notes each. A tester gives both machines all words of at most $18$ letters and finds no difference. May the tester go home? A difference might still show at the length $19$, or at a million.

:::try pairs
Show that a difference, if there is one, shows at a word with at most $99$ letters.
+++ A hint
Let both machines run side by side.
+++ Ours
Put the machines side by side. There are $10 \cdot 10 = 100$ pairs of notes. Take a shortest word on which the two answers differ. On the way the pairs are all different. If one came twice, one could cut out what lies between, and a shorter word would end on the same pair. So at most $100$ pairs are shown, the first one included, and the word has at most $99$ letters.
:::

But the tester has only got to $18$.

:::try sort
Show that $18$ is enough. Write all $20$ notes of both machines in one row. Sort them first into those that mean yes and those that do not. Then sort more finely: two notes stay together if they were together before and if, for each letter, their next notes were together before. Go on. How often can this change something?
+++ A hint
What do two notes have in common that are still together after $k$ rounds?
+++ Another hint
What happens after a round in which nothing changed? And how many groups can there be?
+++ Ours
Two notes that are together after $k$ rounds give the same answer to all words with at most $k$ letters, and those that have been separated do not. For $k = 0$ this is the first sorting. In the next round a word with one letter more is the first letter, followed by a word that is read from the next note.

If a round changes nothing, no later one does, for it would do the same again. Now count the groups. If all notes mean yes, or none does, the machines never differ. Otherwise there are two groups at the beginning. Each round that changes something makes at least one more, and there are at most $20$. So at most $18$ rounds change anything. If the two notes at the beginning are together after $18$ rounds, they stay together for ever.
:::

:::law When the tester may go home
If two machines with $m$ and $n$ notes give the same answer to all words with at most $m + n - 2$ letters, they give the same answer to all words.
:::

Edward Moore described such sorting in 1956. It also finds the smallest machine: strike out the notes that are never reached, sort the others until nothing changes, and make one note of each group.

Infinitely many words, and a finite list of them decides all. But the tester must *know* how many notes the machines have. If one hands over a machine in a closed box and does not say how large it is, no number of tests is enough. It might say no to a single word that is longer than all that have been tried.

## Leaving out digits

Write down a prime number. Leave out some of its digits, so that what remains is again a prime, and go on until nothing more can be left out.

:::piece leave
:::

*Mark the digits that shall go, then leave them out.* The others stay in their order. A number may not begin with $0$. Where can one end?

It is known where. The list has exactly $26$ numbers, and the largest of them is $66600049$:

$$\begin{aligned}
&2,\ 3,\ 5,\ 7,\ 11,\ 19,\ 41,\ 61,\ 89,\\
&409,\ 449,\ 499,\ 881,\ 991,\\
&6469,\ 6949,\ 9001,\ 9049,\ 9649,\ 9949,\\
&60649,\ 666649,\ 946669,\\
&60000049,\ 66000049,\ 66600049
\end{aligned}$$

One would like to know what the primes have done to deserve this. They have done nothing. *Every* set of words has such a finite list, even a set that nobody can describe.

We say that $u$ *is contained in* $w$ if one gets $u$ from $w$ by leaving out letters, perhaps none. The empty word is contained in every word. Call a sequence of words *bad* if no word in it is contained in a later one.

:::try bad
Show that no bad sequence over a finite alphabet is infinite.
+++ A hint
Suppose that there are infinite ones. Choose one that is as short as possible: the first word as short as the first word of a bad infinite sequence can be. The second word as short as it can be after this first one, and so on.
+++ Another hint
Infinitely many of its words begin with the same letter. Take this letter away from them.
+++ Ours
Suppose that there are infinite bad sequences. Let $w_1$ be a shortest word with which one of them begins. Let $w_2$ be a shortest word so that some infinite bad sequence begins with $w_1, w_2$, and so on. The sequence $w_1, w_2, w_3, \dots$ is bad, for each two of its words stand together at the beginning of some bad sequence.

None of the words is empty, as the empty word is contained in all later ones. The alphabet is finite, so infinitely many of the words begin with the same letter $a$, say $w_i = a v_i$ for the places $i = i_1 < i_2 < \dots$ Now look at the sequence
$$w_1, \dots, w_{i_1 - 1},\ v_{i_1},\ v_{i_2},\ v_{i_3},\ \dots$$
It begins like the old one, and then comes a word that is shorter than $w_{i_1}$. By the choice of $w_{i_1}$ it is not bad. So in it some word is contained in a later one. It cannot be some $w_j$ in a later $w_k$. If $w_j$ were contained in $v_i$, it would also be in $w_i = a v_i$. If $v_i$ were contained in a later $v_k$, then $a v_i$ would be in $a v_k$. All three contradict that the old sequence is bad.
:::

Graham Higman proved this in 1952, and the short way with the smallest bad sequence is due to Crispin Nash-Williams, 1963.

:::try list
Let $L$ be *any* set of words. Show that finitely many words of $L$ are enough so that each word of $L$ contains one of them. Then show that a machine recognises the words that contain some word of $L$.
+++ A hint
Take the words of $L$ that contain no other word of $L$.
+++ Another hint
How does a machine find out whether a word contains $a_1 a_2 \dots a_k$? For what does it wait?
+++ Ours
Let $M$ consist of the words of $L$ that contain no other word of $L$. Each word of $L$ contains one of them: go on leaving out letters as long as one stays in $L$, and since the words get shorter, this ends. No two words of $M$ are contained in each other. So if $M$ were infinite, its words, one after the other, would make an infinite bad sequence. So $M$ is finite.

Whether a word contains $a_1 a_2 \dots a_k$ is found out by waiting for $a_1$, then for $a_2$, and so on. For this $k + 1$ notes are enough. A word contains some word of $L$ exactly if it contains one of the finitely many words in $M$. So put the machines for them side by side, with "or".
:::

:::law What remains when letters may be left out
Let $L$ be any set of words over a finite alphabet. Then a machine recognises the set of all words that contain a word of $L$, and another one the set of all words that are contained in a word of $L$.
:::

For the second half look at the words that are *not* contained in a word of $L$. If one of them is contained in $w$, then $w$ is not contained in a word of $L$ either. So the words that contain one of them are just they themselves. The first half gives a machine for them, and "not" gives the one we want.

The most complicated set in the world becomes simple if one may leave out letters. But look at what has been proved. There *is* a finite list. Nobody has said how one finds it.

Take a single letter, a stroke. Let $L$ consist of all rows of $n$ strokes for which there is an odd perfect number that is at most $n$. A number is perfect if it is the sum of its smaller divisors, like $6 = 1 + 2 + 3$. Whether there is an odd one is not known. If there is none, $L$ is empty. If there is one, $L$ consists of all rows that are long enough. In both cases there is a machine for $L$, and a very simple one. *It exists, and today nobody can write it down.*

So two finite lists have turned up. The first one decides whether two machines agree on everything, and one can work through it, since one knows how long it is. The second one is finite too, but nobody tells us where it ends.

# Your turn
@ What is the note?

## Four problems

:::try brackets
**Brackets.** A row of opening and closing brackets fits if there are as many of both, and if at no place more have been closed than opened. No formula may be nested more than five deep, that is, never may more than five brackets be open. How many notes does one need to check this? And what happens if every depth is allowed?
+++ A hint
What has to be known at each moment? Do not forget the rows that can no longer be saved.
+++ Ours
One notes how many brackets are open, from $0$ to $5$, and there is a seventh note for "lost". Yes is the $0$. All seven are needed: with $i$ open brackets, $i$ closing ones make a good end, and for any other number of open brackets they do not. From "lost" nothing makes a good end.

If every depth is allowed, the numbers $0, 1, 2, \dots$ of open brackets all have different futures. Then no machine is enough.
:::

:::try often
**Equally often.** Consider words of $0$ and $1$. Is there a machine for the words that have as many noughts as ones? Is there one for the words in which $01$ occurs as often as $10$, as neighbouring letters? If so, how many notes does it need?
+++ A hint
In the second case write a word as blocks of equal letters. What happens at each border?
+++ Ours
*For noughts and ones there is none.* After $n$ noughts, $n$ ones make a good end, but not $m \ne n$ ones.

*For $01$ and $10$ there is one.* At each border between two blocks there is a $01$ or a $10$, and the two alternate. So they occur equally often exactly if the number of borders is even, that is, if the word ends with the letter with which it began, or if it is empty. One notes the first letter and the last one. With the beginning that makes five notes.

None is superfluous. The empty word, and the pairs with first and last letter equal, mean yes, the two others mean no. After a further $0$ the pair "first $0$, last $0$" means yes and "first $1$, last $1$" means no, and the same tells the other two apart. After the empty word both letters lead to yes, and after no other.
:::

:::try halves
**The first half.** A machine recognises $L$. Let $H$ consist of all words $u$ to which one can add a word $v$ *of the same length*, so that $uv$ is in $L$. Is there a machine for $H$? It does not know how long $u$ will be.
+++ A hint
While $u$ is read, let something grow from the other end.
+++ Another hint
Which notes have the property that some word of length $k$ leads from them to a yes? How does one get from $k$ to $k + 1$?
+++ Ours
Let $S_k$ be the set of the notes from which some word with $k$ letters leads to a yes. $S_0$ consists of the notes that mean yes. A note is in $S_{k+1}$ exactly if some letter leads from it into $S_k$. So $S_{k+1}$ can be found from $S_k$ without knowing $k$.

The new machine notes two things after a word $u$ with $k$ letters: the note $q$ of the old machine after $u$, and the set $S_k$. Both can be carried on with each letter. It says yes if $q$ is in $S_k$. If the old machine has $n$ notes, there are at most $n \cdot 2^n$ such pairs.
:::

:::try counting
**The next number.** Among the words of length $0, 1, 2, \dots$ made of $0$ and $1$ there are $1, 1, 2, 3, 6, 11, 22$ whose number is divisible by $3$. Noughts in front are allowed. Find the next number without looking at a single word, and a rule with which one can go on for ever.
+++ A hint
Count the words by the notes to which they lead.
+++ Another hint
Let $x_n$, $y_n$ and $z_n$ words of length $n$ lead to the notes $0$, $1$ and $2$. From which notes does one get to $0$?
+++ Ours
One gets to $0$ from $0$ by the digit $0$ and from $1$ by the digit $1$, and so on. So $x_{n+1} = x_n + y_n$ and $y_{n+1} = x_n + z_n$ and $z_{n+1} = y_n + z_n$.

The first gives $y_n = x_{n+1} - x_n$. Then the second gives $z_n = x_{n+2} - x_{n+1} - x_n$. Put both into the third one:
$$x_{n+3} = 2x_{n+2} + x_{n+1} - 2x_n .$$
So the next number is $2 \cdot 22 + 11 - 2 \cdot 6 = 43$.

For every machine the numbers of accepted words obey such a rule from some length on. The converse is false. There is one word $a^n b^n$ for each even length, and also one word that consists of an even number of letters $a$. The numbers are the same, and only for the second set there is a machine.
:::

## Still open

**Telling two words apart.** Given are two different words with $n$ letters. How many notes does a machine need that says yes to one and no to the other? For some pairs the number grows at least like the logarithm of $n$. On the other side Zachary Chase showed in 2020 that, up to a power of the logarithm, the cube root of $n$ is always enough. A preprint of December 2026 claims the same with the fourth root. Nobody knows what is right between the logarithm and such roots.

**Finding the way again.** If a machine with $n$ notes has a word after which only one note is possible, how long must it be? In the ring of four it was $9 = 3^2$. Ján Černý found for every $n$ a machine that needs $(n-1)^2$ letters. He conjectured that this is the worst case. For many kinds of machines it has been proved, and for all of them neither a proof nor a counterexample is known.

:::answer 3
**What can be recognised with a finite memory?** Answer once more. Say also how one proves that something can *not* be recognised.
:::

:::ours
**Our answer.** Everything for which the past has only finitely many different consequences.

One does not have to ask what has happened, and not even what one knows about it. One asks which endings would still be good. If only finitely many answers occur, however long one listens, these answers are the notes, and no memory can do with fewer. If infinitely many occur, no sheet is large enough. So one proves that something is out of reach by naming infinitely many beginnings, each two of which are told apart by some ending.

What one *does* with the finite memory hardly matters. One may guess, read backwards, walk to and fro, or cut the word into pieces and hand them out. The descriptions become shorter or longer, but the limit stays where it is. Inside it the great questions have answers that one can find: whether it ever says yes, whether two of them agree, and whether a sentence about sums is true. For a finite memory must repeat itself, and so finitely many steps are enough for each of these questions.

And if one adds to a set all words that arise from its words by forgetting letters, every set comes inside this limit, even one that nobody can describe. Only the machine is then not always one that we can find.
:::

:::found
- A sheet of paper that knows the remainder of a number with a million digits
- Futures, and why they are the smallest memory
- Sets of possibilities in place of luck
- Turning round twice, and nothing is superfluous any more
- A machine that decides sentences about sums
- Tables in place of words, and a cube that needs one note for each position
- Circles, and what they do not show
- Two finite lists, one that can be worked through and one that only exists
:::
