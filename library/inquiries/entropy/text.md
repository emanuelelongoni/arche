title: Weight and room
question: How far can a message be squeezed?
design: entropy
needs: logarithms, chances and means, independence, variance for one section
colour: #8a1270
form: chapters

# Guess the next letter
@ What is left when everything that can be guessed is gone?

Here is an English sentence. You do not see it, but you may guess it, letter by letter. The gap between two words counts as a letter too. Go on guessing each letter until you are right.

:::piece guess
:::

The first letter costs you some guesses. Then it goes better. After a Q you do not think about what comes next, and the end of a long word is often a formality. Under each letter stands how many guesses it took. For most sentences the row of numbers consists mainly of ones.

Claude Shannon played this game in 1951, with the sentence "There is no reverse on a motorcycle a friend of mine found this out rather dramatically the other day". Of its $102$ letters and gaps, $79$ were right at the first guess.

:::try twin
Now rub out the letters and keep only the numbers. For whom is the sentence still there?
+++ A hint
Somebody would have to know, at the first place, which letter you guessed first, which second, and so on.
+++ Another hint
Suppose that you had a twin who, in the same situation, always guesses the same letters in the same order.
+++ Ours
For a twin who guesses exactly as you do. The first number is, say, $4$. The twin asks: what would I have guessed first, second, third, fourth? The fourth is the first letter. Now the twin knows as much as you knew before the second letter, and goes on in the same way. At the end the whole sentence stands there.

For everybody else it is a row of numbers. So the letters and the numbers say the same, *to two people who expect the same*.
:::

The twin is Shannon's idea. It shows something strange. The row of numbers holds the whole sentence, and yet nearly nothing stands in it: one, one, one, two, one, one. A row of ones is quickly told. What you could have guessed anyway need not be sent.

So a sentence can be squeezed. By how much? And could one do better with a cleverer twin, or with a cleverer way to write the numbers down? Is there an end?

## A program for every file

A file in a computer is a word made of zeros and ones. Each zero or one is a *bit*. Somebody sells a program that makes *every* file shorter, by at least one bit, and nothing gets lost: another program brings the old file back.

:::try every
Would you buy it? Try to refute it without having seen it.
+++ A hint
Let the program work on its own result. And again.
+++ Another hint
For a refutation that finds the exact fault, count. How many files with $n$ bits are there? How many are shorter?
+++ Ours
If it worked, one could run it again and again on its own result, and every film would end as an empty file, from which the other program had to restore all films.

Counting finds the fault. There are $2^n$ files with $n$ bits. The shorter ones, with the empty one, are
$$1 + 2 + 4 + \dots + 2^{n-1} = 2^n - 1 ,$$
one fewer. So two files with $n$ bits would have the same result, and nobody could tell which one to bring back.
:::

One could think that this only forbids "every", and that a good program shortens nearly every file.

:::try eleven
Take all files with a million bits. A program shortens some of them by eleven bits or more, and nothing gets lost. What share of the files can that be, at most?
+++ Ours
The results have at most $n - 11$ bits, with $n = 1\,000\,000$. There are $1 + 2 + \dots + 2^{n-11} = 2^{n-10} - 1$ such words. So fewer than $2^{n-10}$ of the $2^n$ files can be shortened so much. This is a share of less than $2^{-10} = \frac1{1024}$.

*Not even one file in a thousand can be shortened by eleven bits,* by any program whatever. Eleven bits are not much out of a million.
:::

And yet such programs help us every day, and halve the length of a letter without effort. This is no contradiction. Nobody writes the files of which the count speaks. Of all files with a million bits hardly any is a letter, a picture or a piece of music, and nearly all look like the result of a million tosses of a coin.

A program that squeezes is therefore a *bet*. It says: these messages will come, and those will not. For the ones that will come it keeps the short words. When it loses the bet, the file gets longer. The game with the letters was such a bet too, made by somebody who knows English.

:::answer 0
**How far can a message be squeezed?** Say what it depends on, as far as you can see today.
:::

# Room
@ Which lengths can the words have?

Let us begin with something small. Every day you send one of four signals: sun, cloud, rain, snow. With the words $00$, $01$, $10$, $11$ it takes two bits each time. But there are shorter words. Why not take these?
$$\text{sun } 0 \qquad \text{cloud } 1 \qquad \text{rain } 00 \qquad \text{snow } 01$$

:::try ambiguous
What goes wrong on the second day?
+++ Ours
The words are written one after the other, and nothing marks where one ends. Then $01$ can be "snow", or "sun" and "cloud". The row $0100$ can be read in four ways. (Write a comma somewhere and you have added a third sign.)
:::

The trouble is that $0$ is the beginning of $00$. If no word is the beginning of another one, there is never a doubt: one reads until a word is complete, and it cannot become anything else. Telephone numbers are made like this. Where $112$ calls for help, no other number may begin with $112$. So a short word is dear. It does not only take itself away from the others, but also everything that begins with it.

Let us call a list of words **clear** if none of them is the beginning of another one.

:::piece room
:::

*Press a word to take it.* What begins with it is gone, and so are its own beginnings. Try to get words with the lengths $1, 2, 3, 3$. Then $2, 2, 2, 3, 3$. Then $1, 2, 2, 3$.

:::try coin
The last one does not work. Find out why no list with the lengths $1, 2, 2, 3$ is clear. A coin helps: toss it for ever, and write $0$ for heads and $1$ for tails.
+++ A hint
How likely is it that the endless row begins with a given word of length $l$?
+++ Another hint
Can the endless row begin with two different words of a clear list?
+++ Ours
A word of length $l$ fixes $l$ tosses, so the row begins with it with the chance $2^{-l}$. If the row begins with two words, the shorter one is the beginning of the longer one. In a clear list this is excluded. So the row begins with at most one word of the list, and the chances may be added:
$$2^{-l_1} + 2^{-l_2} + \dots + 2^{-l_n} \le 1 .$$
For $1, 2, 2, 3$ the sum is $\frac12 + \frac14 + \frac14 + \frac18 = \frac98$. That is too much.
:::

So there is one unit of **room**, and a word of length $l$ takes the part $2^{-l}$ of it. The picture shows the same: the words that begin with a given word lie under it, and take that part of the width.

:::try serve
Now the other direction. Somebody gives you lengths whose rooms add up to at most $1$. Can you always find a clear list with these lengths?
+++ A hint
The order matters. If one takes $000$, $010$, $100$ and $110$ first, half of the room is still free, and yet there is no word of length $1$ left.
+++ Another hint
Serve the short words first, always as far to the left as you can. Where does each one begin?
+++ Ours
Yes. Let $l_1 \le l_2 \le \dots \le l_n$, and lay the parts from left to right on the line from $0$ to $1$. The part of the word number $k$ begins at $2^{-l_1} + \dots + 2^{-l_{k-1}}$. All these lengths are at most $l_k$, so this is a whole multiple of $2^{-l_k}$. So the part is exactly one of the $2^{l_k}$ equal parts into which the words of length $l_k$ divide the line, and there stands our word. As the sum is at most $1$, nobody sticks out. The parts do not overlap, so no word is the beginning of another one.
:::

:::law Room
There is a clear list of words with the lengths $l_1, \dots, l_n$ exactly if $2^{-l_1} + \dots + 2^{-l_n} \le 1$.
:::

Leon Kraft wrote this down in 1949, in a master's thesis.

## Cunning

A clear list can be read without a doubt. But is it the only way? Look at the words $0$, $01$, $011$. Each of them is the beginning of the next one. And yet no row of them can be read in two ways, because every word has exactly one $0$, at its beginning. A new $0$ says: here begins a new word. One only has to wait for one more sign.

So there are lists that are not clear and still **readable**: no row of signs can be cut into words of the list in two ways. Perhaps with enough cunning one gets shorter words after all? One may hope so. For readable lists the coin says nothing, because an endless row can begin with several words.

:::try power
Let a readable list have the lengths $l_1, \dots, l_n$, and let $s = 2^{-l_1} + \dots + 2^{-l_n}$. Multiply $s$ by itself, $k$ times in all, and multiply out. What do the terms have to do with rows of words?
+++ A hint
For two words $v$ and $w$ we have $2^{-|v|} \cdot 2^{-|w|} = 2^{-|vw|}$, where $|v|$ is the length of $v$, and $vw$ is $v$ followed by $w$.
+++ Another hint
Sort the terms by the length of the whole row. How many different rows of length $m$ are there at most?
+++ Ours
Each term of $s^k$ belongs to a choice of $k$ words, one after the other, and it is $2^{-m}$ where $m$ is the length of the row that they make. The list is readable, so different choices make different rows. There are only $2^m$ rows of length $m$. So all terms with the same $m$ add up to at most $2^m \cdot 2^{-m} = 1$. If $l$ is the largest length, then $m$ is at most $kl$. Therefore
$$s^k \le kl \qquad \text{for each } k .$$
:::

:::try grow
What follows for $s$?
+++ Ours
If $s$ were larger than $1$, its powers would grow like the money on an account with interest. They would pass each multiple of $k$, as $1.01^k$ is larger than $1000k$ in the end. But $s^k$ is never more than $kl$. So $s \le 1$.
:::

:::law Cunning gains nothing
For the lengths $l_1, \dots, l_n$ of a readable list we have $2^{-l_1} + \dots + 2^{-l_n} \le 1$. So there is also a clear list with the same lengths.
:::

Brockway McMillan proved it in 1956, and the short proof with the powers is by Jack Karush. It is one of those proofs in which a small excess is not refuted at once, but made to grow until everybody sees it.

:::found
The words of a message live in one unit of room. A word of length $l$ takes $2^{-l}$. One bit more halves the room, one bit less doubles it. What fits can be built, and no trick makes it larger.
:::

# Eight horses
@ Who should get the short words?

Eight horses run every day, and each day you send the name of the winner. With three bits for each horse it works, since $2^3 = 8$. All rooms are $\frac18$.

But the horses are not equally good. They win with the chances
$$\tfrac12, \quad \tfrac14, \quad \tfrac18, \quad \tfrac1{16}, \quad \tfrac1{64}, \quad \tfrac1{64}, \quad \tfrac1{64}, \quad \tfrac1{64} .$$
You may give the horses words of different lengths. What counts is the length *on average*, each length multiplied by the chance of the horse.

:::piece horses
:::

*Change the lengths, and keep the room at $1$ or below.* The upper bar is cut by the chances, the lower one by the room that the words take. Get the average as low as you can.

You will arrive at two bits. The four slow horses get words with six bits, twice as long as before, and that is no loss, because they hardly ever win. When you are there, look at the picture. The two bars are cut at the same places.

:::try below
Why can nobody get below two bits? Let the chances be $p_1, \dots, p_n$, all positive, with the sum $1$, and let the rooms be $q_i = 2^{-l_i}$ with a sum of at most $1$. Write the average length with the $q_i$. Which $q_i$ would be the best, if a room could have any size?
+++ A hint
The length is $l_i = \log_2 \frac1{q_i}$. Compare the average $\sum p_i \log_2\frac1{q_i}$ with $\sum p_i \log_2\frac1{p_i}$.
+++ Another hint
The difference is $\sum p_i \log_2\frac{q_i}{p_i}$, and this should not be positive. The curve of the logarithm lies below each of its tangents. Take the tangent at $1$: $\ln x \le x - 1$.
+++ Ours
We use $\log_2 x = \frac{\ln x}{\ln 2} \le \frac{x - 1}{\ln 2}$ for $x = \frac{q_i}{p_i}$:
$$\begin{aligned} &\sum p_i\log_2\frac1{p_i} - \sum p_i\log_2\frac1{q_i}\\ &= \sum p_i \log_2\frac{q_i}{p_i}\\ &\le \frac1{\ln 2}\sum p_i\left(\frac{q_i}{p_i} - 1\right)\\ &= \frac{\sum q_i - 1}{\ln 2} \le 0 . \end{aligned}$$
The tangent touches the curve only at $1$. So there is equality only if $q_i = p_i$ for each $i$. *Every message should have as much room as it has weight.*

For the horses the smallest average is therefore $\frac12 \cdot 1 + \frac14 \cdot 2 + \frac18 \cdot 3 + \frac1{16} \cdot 4 + \frac4{64} \cdot 6 = 2$.
:::

One line with a tangent, and an infinity of plans is beaten. The number on the left deserves a name.

:::law Weight and room
Let the messages have the chances $p_1, \dots, p_n > 0$ with the sum $1$. Their **entropy** is
$$H = p_1\log_2\frac1{p_1} + \dots + p_n\log_2\frac1{p_n} .$$
If $q_1, \dots, q_n$ are positive with a sum of at most $1$, then $\sum p_i\log_2\frac1{q_i} \ge H$, with equality only if $q_i = p_i$ for all $i$. So every readable list of words has an average length of at least $H$.
:::

Shannon found this measure in 1948. A message with the chance $p$ would like a word of the length $\log_2\frac1p$. Let us call this number its **surprise**. The entropy is the average surprise. For $\frac18$ that is $3$. For $\frac13$ it is $1.58\dots$, and there are no such words.

:::try round
What can one do if the $\log_2\frac1{p_i}$ are not whole numbers? How much does one lose on average?
+++ Ours
Round them up: let $l_i$ be the smallest whole number with $l_i \ge \log_2\frac1{p_i}$. Then $2^{-l_i} \le p_i$, so the rooms add up to at most $1$, and there is a clear list with these lengths. As $l_i < \log_2\frac1{p_i} + 1$, the average is less than $H + 1$.
:::

:::law Less than one bit away
For all chances $p_1, \dots, p_n > 0$ with the sum $1$ there is a clear list of words whose average length is at least $H$ and less than $H + 1$.
:::

:::try most
Among all ways to divide the weight among $m$ messages, which has the largest entropy?
+++ A hint
In the law above you may choose the $q_i$ as you like.
+++ Ours
Take $q_i = \frac1m$ for all $i$. Then the law says $H \le \sum p_i\log_2 m = \log_2 m$, with equality only if all chances are $\frac1m$. So the largest entropy is $\log_2 m$, and only when nobody has an idea of what will come. On the other side, $H$ is never negative, and it is $0$ if one message is certain.
:::

## Coins on a balance

A row of answers is a message too. If somebody finds something out by asking, the answers are the word that the plan of questions gives to the result. One stops as soon as the result is known, so no row of answers is the beginning of another one, and the list is clear. With "yes" and "no" there are two signs. A balance has three: left, right, level.

:::try balance
Among $27$ coins one is lighter than the others. Find it with a balance on which you can compare two groups of coins. How many weighings do you need? Could a cunning plan do it with fewer on average, if each coin is the light one with the same chance?
+++ A hint
How should one divide the coins, so that every answer has the same weight?
+++ Another hint
With three signs a word of length $l$ takes the room $3^{-l}$.
+++ Ours
Three weighings. Divide into $9$, $9$ and $9$, and weigh two of the groups against each other. The light coin is in the group that goes up, or in the third one if the balance is level. Then $3, 3, 3$, then $1, 1, 1$.

No plan is better, not even on average. The proof is the same, with $3$ in place of $2$: the average is at least $\sum p_i\log_3\frac1{p_i} = \log_3 27 = 3$.
:::

:::try thirteen
Among $13$ coins one is false. It is lighter *or* heavier than the others, and nobody knows which. You want to find the coin and say which of the two it is. With three weighings there are $27$ possible rows of answers, and only $26$ cases. Is there a plan?
+++ A hint
Look at the first weighing only. How many cases may be left after it?
+++ Another hint
Let $k$ coins lie on each side. How many cases remain if the balance tips to the left? How many if it stays level?
+++ Ours
There is none. After the first weighing at most $9$ cases may be left, since two weighings have only $9$ rows of answers. (The two sides must hold equal numbers of coins. If the false coin differs only a little, then the side with more coins goes down in every case, and one has learned nothing.) If $k$ coins lie on each side and the left one goes down, then one of the $k$ on the left is heavy or one of the $k$ on the right is light. These are $2k$ cases, so $2k \le 9$ and $k \le 4$. If it stays level, the false coin is among the $13 - 2k$ others, with $2(13 - 2k)$ cases. For $k \le 4$ these are at least $10$.

So the room is there, and no plan can use it. *The entropy says what is impossible. It does not promise that everything else is possible.* With words one has a free hand. A balance has its own will.
:::

## The last question first

Ten cards: four aces, three kings, two queens and one jack. I draw one, and you are to find out which kind it is, by questions with yes or no.

:::try cards
A good question cuts the weight in halves. "Is it an ace or the jack?" cuts ten cards into five and five. What could be better? Work out the average number of questions for this plan, and for the plan that begins with "Is it an ace?".
+++ Ours
After the first question of the first plan two kinds are left in both cases, and one more question decides. So it always takes $2$.

The second plan asks "ace?", then "king?", then "queen?". An ace takes one question, a king two, a queen and the jack three. On average it is $0.4 \cdot 1 + 0.3 \cdot 2 + 0.3 \cdot 3 = 1.9$.

The best first question is the worse beginning. After five and five the rest is divided $4:1$ or $3:2$, and there no good question is left.
:::

How does one find the best plan, if it is wrong to ask the best question? In 1951 Robert Fano let the students of his course at MIT choose between an examination and a paper on this problem. David Huffman chose the paper and worked on it for months. He did not get through, gave up, and began to study for the examination. He was throwing his notes away when he saw it. Only later did he learn that Fano and Shannon had both tried their hands at the problem. They had always begun with the first question.

:::piece join
:::

*Press two weights to join them.* This is a plan of questions, told from its end: to join two results means that one question, the last one, will tell them apart. From then on they are one result with a common weight.

:::try sum
The piece adds up the weights of all joined pairs and says that this is the average number of questions. Why?
+++ A hint
How often does a single card count in this sum?
+++ Ours
A question is asked exactly if the result is one of those that it still has to tell apart. The chance of this is the joined weight at this place. So the number of questions is, on average, the sum of all these chances. For the ten cards and the plan "ace?" it is $1 + 0.6 + 0.3 = 1.9$, and for the other one $1 + 0.5 + 0.5 = 2$.
:::

:::try rarest
Which two results may be told apart by the last question? Show that in some best plan they are the two with the smallest weights.
+++ A hint
Take a best plan and a result that takes the most questions in it. Look at the last of these questions.
+++ Ours
A best plan has no useless question, one that leaves all the results on one side. (There are only finitely many plans without such questions, so there is a best one.) Take a longest row of questions. The last one tells two results apart, because a third would need yet another question. Exchange these two with the two rarest. The rare ones get the longer words, the frequent ones the shorter, and so the average does not become larger. So the new plan is a best one too.
:::

:::law Huffman
Let there be at least two results. Join the two with the smallest weights to one, take a best plan for the shorter list, and in the end tell the two apart by one more question. This is a best plan.
:::

*Proof.* Some best plan tells the two rarest apart at its end. Leave out this question, and there remains a plan for the shorter list, whose average is smaller by the joined weight. In the same way one more question turns every plan for the shorter list into one for the longer list, and adds the same weight to the average. So the best goes over into the best. $\square$

:::answer 1
Somebody sends you the name of the winner each day. **How far can a message be squeezed?** What is the end, and when does one reach it?
:::

# A thousand heads
@ Must every toss cost a whole bit?

A bent coin shows heads with the chance $\frac9{10}$. Its entropy is $0.9\log_2\frac1{0.9} + 0.1\log_2\frac1{0.1} = 0.469\dots$. But each toss needs a word, and no word is shorter than one bit. So one pays more than double. Did we prove too little, or do we pay too much?

:::try pairs
Take two tosses together as one message. There are four messages. Find the best words and the average for each toss.
+++ Ours
The weights are $0.81$, $0.09$, $0.09$, $0.01$. Join $0.01$ and $0.09$ to $0.1$, this and $0.09$ to $0.19$, and this with $0.81$ to $1$. The sum is $0.1 + 0.19 + 1 = 1.29$ bits for two tosses, so $0.645$ for each. With three tosses together it is $0.533$.
:::

Two tosses have become cheaper by being told in one breath, although neither says anything about the other.

:::try adds
Take $n$ tosses together. What is the entropy of the whole row? How much does the best list need for each toss?
+++ A hint
The chance of a row is the product of the chances of its tosses. The logarithm makes a sum of it.
+++ Ours
Let the row $x_1 \dots x_n$ have the chance $p(x_1)\cdots p(x_n)$. Then
$$\log_2\frac1{p(x_1)\cdots p(x_n)} = \log_2\frac1{p(x_1)} + \dots + \log_2\frac1{p(x_n)} .$$
On average each term is the entropy $H$ of one toss. So the row has the entropy $nH$. The best list needs at least $nH$ and less than $nH + 1$ bits for it. For each toss that is at least $H$ and less than $H + \frac1n$. The loss from rounding is paid once for the whole row, and not once for each toss.
:::

:::law Long rows
Let the letters of a message be drawn independently with the same chances, with the entropy $H$ for one letter. For rows of $n$ letters the best readable list needs, on average and for each letter, at least $H$ and less than $H + \frac1n$ bits.
:::

So we did not prove too little. The end is really $0.469$, and one comes as near to it as one likes. But at what price? For rows of a hundred tosses the list has $2^{100}$ words. Nobody can write it down.

## One point on a line

There is a way without a list. Lay the line from $0$ to $1$ before you. The first toss cuts it at $0.9$: left for heads, right for tails. Go into the part that belongs to your toss, and cut it again, in the same proportion. And so on.

:::piece line
:::

*Toss, and watch the line.* Each row has its own part of the line, and the part is exactly as long as the row is likely. A row of heads goes slowly. A tail costs much.

:::try inside
You hold a part of the line of length $w$. You want to tell somebody where it lies, by a word of zeros and ones. The word $v$ of length $l$ stands for one of the $2^l$ equal parts of the line. Which $l$ is enough, so that some word has its whole part inside yours?
+++ A hint
Cut the line into equal parts of length $2^{-l}$. If your part is only just as long as one of them, it can lie badly.
+++ Another hint
What if your part is at least twice as long?
+++ Ours
If $2 \cdot 2^{-l} \le w$, some word fits. Let $a$ be the left end of your part, and go to the first cut at $a$ or to the right of it. This is less than $2^{-l}$ away. The equal part that begins there ends before $a + 2 \cdot 2^{-l}$, so it is still inside.

So it is enough to round $\log_2\frac1w$ up and to add $1$. This is less than $\log_2\frac1w + 2$.
:::

The parts of different rows do not overlap, and so neither do the parts of their words. The list is clear without anybody having written it down.

:::law The line
A message with the chance $w$ can be written with fewer than $\log_2\frac1w + 2$ bits, by a clear list in which each message gets a word inside its own part of the line. The average is less than $H + 2$, for the message as a whole, however long it is.
:::

Fewer than two bits are lost on average, for a whole book. Jorma Rissanen and Richard Pasco made a practical method of it in 1976, independently of each other. The numbers have to be rounded with care, and then the bits can be written while the message is still coming.

And something else has happened quietly. We cut the line in the proportion $9 : 1$ each time, but nothing depends on this. *One may cut in a different proportion at each step*, if only the receiver knows which. After a Q one gives nearly everything to the U. Now the twin is back, who guesses exactly as you do. You say before each letter how likely you think each of the $27$ possibilities is, and cut the line like that. The twin does the same and reads. What you expected costs next to nothing, and a letter that you held for possible with the chance $\frac1{1000}$ costs about ten bits. The length of the whole message is the sum of your surprises.

## What does come

A coin with the chance $\frac9{10}$ is tossed a thousand times.

:::try likely
Which row is the most likely one? Would you bet that it comes?
+++ Ours
A thousand heads. Each other row has a tail somewhere, and with a head in this place it would be nine times as likely. But the chance of a thousand heads is $0.9^{1000}$, less than $2 \cdot 10^{-46}$. Nobody will ever see it.

What does come is a row with about a hundred tails. A single one with exactly $900$ heads is $9^{100}$ times less likely than a thousand heads. But there are more than $2^{464}$ of them.
:::

*The most likely message is not a typical one.* What comes is decided by the likelihood of a single row, multiplied by the number of rows like it. So let us count the rows that really come. Here you are given a certain number of bits for each toss, and with them you can name some rows, but not all. You take the most likely ones first. How often do you have a name for what comes?

:::piece budget
:::

*Move the bits for each toss, first for ten tosses, then for a thousand.* The longer the row, the steeper the step. It stands at $0.469$.

:::try settle
Explain the step. Let $X_1, \dots, X_n$ be the letters of the row, independent and with the entropy $H$. Show that for each $\varepsilon > 0$ the chance that the row has a likelihood between $2^{-n(H + \varepsilon)}$ and $2^{-n(H - \varepsilon)}$ comes as near to $1$ as one likes when $n$ grows.
+++ A hint
The surprise of the row, $\log_2$ of one over its chance, is a sum of $n$ independent terms. What is its mean? How far does it usually go away from it?
+++ Another hint
Let $\sigma^2$ be the variance of one term. The variance of the sum is $n\sigma^2$. If the sum were farther than $n\varepsilon$ from its mean with the chance $c$, then the variance would be at least $c \cdot (n\varepsilon)^2$.
+++ Ours
The surprise of the row is $S = \log_2\frac1{p(X_1)} + \dots + \log_2\frac1{p(X_n)}$. Each term has the mean $H$, so $S$ has the mean $nH$. As the terms are independent, the variance of $S$ is $n\sigma^2$. Let $c$ be the chance that $S$ is at least $n\varepsilon$ away from its mean. Then the mean of the squared distance is at least $c\,(n\varepsilon)^2$. So
$$c \le \frac{n\sigma^2}{n^2\varepsilon^2} = \frac{\sigma^2}{n\varepsilon^2} ,$$
and this becomes as small as one likes. In all other cases $S$ lies between $n(H - \varepsilon)$ and $n(H + \varepsilon)$, and this is the claim.
:::

Let us call these rows **typical**. They are not all equally likely, but nearly so, if one looks only at the exponent for each letter.

:::try step
How many typical rows are there at most? And what can one achieve with only $2^{n(H - 2\varepsilon)}$ names?
+++ Ours
Each typical row has at least the weight $2^{-n(H + \varepsilon)}$, and all of them together have at most $1$. So there are at most $2^{n(H+\varepsilon)}$. With this many names one can name nearly everything that comes.

With $2^{n(H-2\varepsilon)}$ names one fails. Of the rows that have a name, some are typical. Each of these has at most the weight $2^{-n(H - \varepsilon)}$, so together at most $2^{n(H - 2\varepsilon)} \cdot 2^{-n(H-\varepsilon)} = 2^{-n\varepsilon}$. The others belong to the rows that are not typical, and these have hardly any weight all together. Both parts become as small as one likes.
:::

:::law The step
Let independent letters have the entropy $H$, and let $R$ bits for each letter be allowed, so that about $2^{nR}$ of the rows of $n$ letters get a name. If $R > H$, one can choose the rows so that the chance to have a name for the row that comes tends to $1$ as $n$ grows. If $R < H$, this chance tends to $0$ for every choice.
:::

So the entropy is not only an average. It is a wall. A bent coin with $2^{1000}$ possible rows behaves as if there were only about $2^{469}$, all of nearly the same weight. *Squeezing means no more than numbering the rows that really come.*

:::read R:dev.comb.tally.multinomial.how-many-choices | In how many ways can one choose?
There one counts the rows with exactly a hundred tails, and learns why the order of things is divided out.
:::

# The wrong belief
@ What does it cost to believe the wrong thing?

You have made a perfect list for long rows of the bent coin. It needs $0.469$ bits for each toss. One night somebody exchanges the coin for a fair one, and nobody tells you.

:::try price
How many bits for each toss does your list need now? And how many would be enough?
+++ A hint
Your list gives a head the length $\log_2\frac1{0.9}$ and a tail the length $\log_2\frac1{0.1}$, apart from the rounding for the whole row. How often do they come now?
+++ Ours
Now each comes half of the time, so on average it is $\frac12\log_2\frac1{0.9} + \frac12\log_2\frac1{0.1} = 1.737\dots$ bits. For a fair coin the entropy is $1$, and one could simply write down the tosses. You lose $0.737$ bits with each toss, and your clever list is worse than no list.
:::

In general let $p_i$ be the true chances and $q_i$ those that you believed in and laid out the room for. The average is $\sum p_i\log_2\frac1{q_i}$ and not $\sum p_i\log_2\frac1{p_i}$. The difference is
$$D(p, q) = \sum p_i\log_2\frac{p_i}{q_i} .$$
We have met it, in the proof with the tangent. There we saw that it is never negative, and that it is $0$ only if $p = q$. It is the price of a wrong belief, in bits for each message.

:::try other
Turn it round. The coin is bent, and you believe that it is fair. What is the price now? What is the price if you hold something for impossible, and it happens?
+++ Ours
Your list needs $1$ bit for each toss, and $0.469$ would do. So the price is $0.531$, and not $0.737$ as before. *It is not the same to take a bent coin for a fair one as to take a fair one for a bent one.*

What you hold for impossible gets no room, so it has no word. If it happens, you cannot say it at all. One calls the price infinite.
:::

## At the races

Four horses run, with the chances $\frac12, \frac14, \frac18, \frac18$. A bookmaker who knows nothing about horses pays the same for each: four times your stake, if your horse wins. You have $100$ coins, you know the true chances, and you may come back every day. Each day you divide all your money among the horses, as you like.

:::piece bets
:::

*Choose how to divide the money, and let the horses run.* The grey line belongs to somebody who divides by the chances.

:::try allin
The first horse wins every second race and pays four for one. If you put everything on it, your money doubles on average with every race. Why is this a terrible plan?
+++ Ours
You have four times as much after a win and nothing after a loss. After ten races you are a millionaire many times over with the chance $\frac1{1024}$, and otherwise you have nothing. The average is wonderful because of one row of races that hardly ever comes. It is the thousand heads again.
:::

:::try kelly
Let $q_i$ be the share of your money that you put on the horse $i$, day after day. By what is your money multiplied in a long row of $n$ races? How should you divide?
+++ A hint
If the horse $i$ wins, your money is multiplied by $4q_i$. In a long row the horse $i$ wins about $p_in$ times.
+++ Another hint
Take the logarithm. Which sum has to be as large as possible? You know which $q_i$ do that.
+++ Ours
The logarithm of the money grows with each race by $\log_2(4q_i)$. The mean of this is
$$\sum p_i\log_2(4q_i) = 2 - \sum p_i\log_2\frac1{q_i} = 2 - H - D(p, q) .$$
As with the surprise of a long row, the sum over many independent races stays close to its mean, compared with $n$. So the money grows about like $2^{n(2 - H - D(p,q))}$. It grows fastest if $D(p, q) = 0$. So put *half of the money on the first horse, a quarter on the second, and an eighth on each of the others*, always, whoever won yesterday.

Here $H = 1.75$, so the money doubles about every four races. If one divides it evenly, $q_i = \frac14$, one has every day what one had before.
:::

To divide the money is to divide the room. Whoever can squeeze the results of the races to $H$ bits, instead of the $2$ bits that four horses would need, has on average $2 - H$ bits left over with each race. *With each bit that is saved the money doubles once.*

:::try odds
A cleverer bookmaker believes in the chances $r_1, \dots, r_n$ with the sum $1$ and pays $\frac1{r_i}$ times the stake for the horse $i$. When does your money grow?
+++ Ours
The mean growth is $\sum p_i\log_2\frac{q_i}{r_i}$. Write $\frac{q_i}{r_i}$ as $\frac{p_i}{r_i} \cdot \frac{q_i}{p_i}$. This gives
$$D(p, r) - D(p, q) .$$
You need not know the truth. You win in the long run if your belief is less wrong than the bookmaker's, and the logarithm of your money grows, on average for each race, by the difference of the two prices.
:::

John Kelly of Bell Laboratories published this in 1956. The numbers of Shannon, Kelly showed, have a meaning even where nobody thinks of squeezing anything.

## Evidence

Back to the coin that was exchanged. You see the tosses come in. How soon will you notice?

:::try evidence
A row of $n$ letters contains each letter exactly as often as the chances $p_i$ say, so $p_in$ times. Compare the likelihood of this row under the belief $q$ and under $p$. By which factor do they differ?
+++ Ours
Under $q$ the row has the chance $\prod q_i^{p_in}$, and under $p$ it is $\prod p_i^{p_in}$. The quotient is
$$\prod\left(\frac{q_i}{p_i}\right)^{p_in} = 2^{-n\sum p_i\log_2\frac{p_i}{q_i}} = 2^{-nD(p, q)} .$$
So on average each letter makes the belief $q$ look less likely by the factor $2^{-D}$, compared with the truth. With the exchanged coin and as many heads as tails this is $0.6$ for each toss. After twenty tosses the old belief has fallen behind by a factor of more than $27\,000$.
:::

:::law One number, three times
Let $p$ be the true chances and $q$ those that somebody believes in, all positive. For each letter of a long row of independent letters $D(p, q)$ is, on average,
- the number of bits that are lost by a list made for $q$,
- the number of doublings that are lost by a player who divides the money by $q$ instead of by $p$,
- the logarithm of the factor by which $q$ falls behind $p$ as an explanation of what is seen.
:::

*Proof.* For the first two we have done it. For the third, the quotient of the chances of the row under $p$ and under $q$ is a product, and its logarithm is a sum with the mean $\sum p_i\log_2\frac{p_i}{q_i}$ for each letter. $\square$

So one cannot be wrong for long without paying, and one cannot pay for long without noticing. It is the same account.

## A coin that nobody knows

But what does one do if one does not know the chances at all? First with two possibilities: the coin is fair, or it is bent as before.

:::try both
Find *one* list for rows of $n$ tosses that is good in both cases. How much does it lose at most, for the whole row?
+++ A hint
You have one unit of room. Two beliefs want it.
+++ Ours
Give half of the room to each belief. A row with the chance $p(x)$ in one case and $p'(x)$ in the other gets the room $\frac12\left(p(x) + p'(x)\right)$. This is at least half of what it would have got from the right belief, whichever that is. Half the room is one more bit. So one loses *one bit, for the whole row*, and with the line perhaps two more for the rounding.
:::

One bit, whether the row has a hundred tosses or a million. It names the right belief, so to speak. Now take courage. Suppose that heads come with a chance $c$, and nobody knows anything about $c$.

:::try laplace
There are infinitely many beliefs now. Divide the room for the rows of $n$ tosses in another way: first equally among the possible numbers of heads, $0, 1, \dots, n$, and then equally among all rows with this number. Compare the room of a row with its chance for the coin with the true $c$. What does one lose at most?
+++ A hint
A row with $k$ heads gets the room $\frac1{(n+1)\binom nk}$. What is its chance?
+++ Another hint
The quotient contains $\binom nk c^k(1 - c)^{n-k}$. What is this the chance of?
+++ Ours
The chance of a row with $k$ heads is $c^k(1-c)^{n-k}$. Divided by its room this is
$$(n + 1)\binom nk c^k(1-c)^{n-k} .$$
The last part is the chance that $k$ heads come in $n$ tosses, and it is at most $1$. So the row has at least the $(n+1)$-th part of the room that it would get from somebody who knows $c$. One loses at most $\log_2(n + 1)$ bits for the whole row.

For a thousand tosses these are less than ten bits, *whatever the coin is*.
:::

For each toss the loss is at most $\frac{\log_2(n+1)}n$, and this goes to $0$. So in the long run it costs nothing at all not to know the coin. How is this possible? Somewhere the list must find out what coin it is.

:::try next
Look at the room like a line that is cut toss by toss. So far $m$ tosses have come, and $k$ of them were heads. In which proportion does our list cut the line at the next toss?
+++ A hint
The part of a beginning is made up of the parts of all its continuations. Suppose that a beginning with $m$ tosses and $k$ heads has the room $\frac1{(m+1)\binom mk}$, and check that this fits together.
+++ Ours
If a head follows, there are $m + 1$ tosses with $k + 1$ heads. The quotient of the two rooms is
$$\frac{(m+1)\binom mk}{(m+2)\binom{m+1}{k+1}} = \frac{m+1}{m+2} \cdot \frac{k+1}{m+1} = \frac{k+1}{m+2} ,$$
and for a tail it is $\frac{m - k + 1}{m + 2}$ in the same way. The two add up to $1$. So the rooms for all lengths fit together, each beginning has just the room of its two continuations, and the list cuts the line at $\frac{k+1}{m+2}$.
:::

There it is. The list *learns*. At the beginning it holds both sides for equally likely. After one head it says $\frac23$, after $90$ heads in $100$ tosses it says $\frac{91}{102}$. Pierre-Simon Laplace gave this rule in the 18th century, for the question how likely it is that something will happen again that has always happened so far. We have not put it in. We only divided the room fairly, and the rule came out.

And now it is your turn to be the coin.

:::piece mind
:::

*Press heads or tails, in any order, and try to be as unpredictable as a fair coin.* Go on for at least a hundred presses. The page cuts its line before each of your presses. It has four beliefs and gives each a quarter of the room: that your presses do not depend on the past, that they depend on the last one, on the last two, or on the last three. In each of these it counts, and cuts by Laplace's rule.

:::try yourself
How many bits did it need for your row? What does it mean if it needs fewer than you have presses? What does it mean if it needs more?
+++ Ours
If it needs clearly fewer, it has found something in you. Most people change sides too often and avoid long rows of one side. If a fair coin presses, the page will need a few bits more than there are presses, because it pays for its learning and there is nothing to learn. If it needs more than one bit for each of your presses, you are either as good as a coin, or you have a habit that needs a longer memory than three.

What it can never do is to save much on a fair coin. For $n$ tosses the chance that a given list saves $k$ bits or more is at most $2^{-k}$. For such a row has at least $2^k$ times the room $2^{-n}$, and there is place for at most $2^{n-k}$ rows with so much room.
:::

:::answer 2
You do not know who sends the messages, only that there will be many. **How far can a message be squeezed?** What do weight, room and learning have to do with it?
:::

# What you know already
@ Must I know what you know, to tell you only the rest?

There are $127$ boxes, and each of us has a list on which some of them are ticked. We know that our lists differ in one box at most. We do not know in which, or whether they differ at all. On the telephone I may tell you seven bits, and you may say nothing. Then you know my whole list.

One would think that I first have to know where we differ. But I do not see your list, and you do not say anything. Begin with fewer boxes.

:::piece boxes
:::

*Tick what you like in the upper list. The lower one is yours, and it differs in at most one box.* Four bits are sent, for fifteen boxes. What do they say?

:::try three
Find the trick for three boxes and two bits. My list is one of eight, and yours is the same or differs in one box.
+++ A hint
The four bits, or here the two, must be different for two of my lists if you could hesitate between them. When could you hesitate between two lists of mine?
+++ Another hint
Write the numbers of the boxes in binary: $01$, $10$, $11$.
+++ Ours
I write the numbers of my ticked boxes in binary and add them without carrying, so that $1 + 1 = 0$ in each place. For the boxes $1$ and $3$ this is $01 + 11 = 10$. I tell you the result. You do the same with your list, and add your result to mine. Boxes that both of us have ticked cancel. What is left is the number of the box in which we differ, or $00$ if there is none.
:::

With seven bits one writes the numbers from $1$ to $127$. *So I tell you seven bits, without knowing which box I am speaking of, and you learn it.*

:::try six
Could it be done with fewer than seven bits? What if I knew your list?
+++ Ours
No, not even then. Whatever your list is, mine can be any of $128$: the same, or changed in one of $127$ places. You must be able to tell all of them apart, so you need $128$ different messages, and with six bits there are only $64$.

So here it costs me nothing that I do not know what you know.
:::

Richard Hamming used this trick to repair a row of bits in which one had been damaged on the way, and published it in 1950. The damaged bit is the box in which the two lists differ.

## What is left

How much is there to tell, if the other one knows something already? Let $X$ be what I want to tell and $Y$ what you know. If $Y$ has the value $y$, you have your own chances for $X$, and they have an entropy $H(X \text{ given } y)$. On average over what you may know, this is
$$H(X \mid Y) = \sum_y P(Y = y)\,H(X \text{ given } y) ,$$
the entropy that is **left**. For the boxes let the $128$ cases (one of the $127$ boxes, or none) be equally likely, whatever your list is. Then you always hesitate between $128$ equally likely lists, and $\log_2 128 = 7$ bits are left.

:::try chain
Write $H(X, Y)$ for the entropy of the pair. Show that $H(X, Y) = H(Y) + H(X \mid Y)$.
+++ A hint
The chance of the pair is $P(Y = y)$ times the chance of $x$ given $y$. What does the logarithm do with a product?
+++ Ours
Let $p(x, y)$ be the chance of the pair, $p(y)$ that of $y$, and $p(x \mid y) = \frac{p(x, y)}{p(y)}$. Then
$$\log_2\frac1{p(x, y)} = \log_2\frac1{p(y)} + \log_2\frac1{p(x \mid y)} .$$
Take the mean over all pairs. The first term gives $H(Y)$. The second gives, for each $y$, the entropy of $X$ given $y$ with the weight $p(y)$.
:::

First I tell you the one, and then what is left of the other. One may begin with either of them, and the sum is the same.

## News

Does it always help to learn something? One of ten people has a certain disease. There is a test that finds every sick person, but it also calls one of nine healthy people sick.

:::try test
How uncertain are you before the test whether you have the disease, how uncertain after a positive result, and how uncertain after a negative one? How uncertain are you after the test on average?
+++ Ours
*Before:* the chance is $\frac1{10}$, and the entropy is $0.469$ bits, as for the bent coin.

*After a positive result:* of ten people one is sick and positive, and one is healthy and positive. So the chances are equal, and the entropy is $1$ bit. You know *less* than before, although you have learned something.

*After a negative result:* you are healthy, and the entropy is $0$. This happens to eight of ten people.

*On average:* $\frac2{10} \cdot 1 + \frac8{10} \cdot 0 = 0.2$ bits.
:::

A single piece of news can make one more uncertain. On average here it did not. Is there a test after which one is, on average, more uncertain than before?

:::try news
Show that $H(X \mid Y) \le H(X)$, whatever $X$ and $Y$ are. When is there equality?
+++ A hint
By the last rule this says $H(X, Y) \le H(X) + H(Y)$. Which wrong belief about the pair would have the price $H(X) + H(Y) - H(X, Y)$?
+++ Another hint
Believe that $X$ and $Y$ have nothing to do with each other.
+++ Ours
Let the true chances of the pair be $p(x, y)$, and believe in $q(x, y) = p(x)\,p(y)$. The sum of all $q(x, y)$ is $1$. The price of this belief is
$$\sum p(x, y)\log_2\frac{p(x, y)}{p(x)\,p(y)} = H(X) + H(Y) - H(X, Y) ,$$
and a price is never negative. So $H(X, Y) \le H(X) + H(Y)$, and with $H(X, Y) = H(Y) + H(X \mid Y)$ we get the claim. It is $0$ only if the belief is right, that is, if $X$ and $Y$ are independent.
:::

:::law Two rules
For all $X$ and $Y$ with finitely many values:
- $H(X, Y) = H(Y) + H(X \mid Y)$,
- $H(X \mid Y) \le H(X)$, with equality only if $X$ and $Y$ are independent.

If $Z$ is something that is known already, then $H(X \mid Y, Z) \le H(X \mid Z)$.
:::

*Proof of the last line.* For each value of $Z$ use the second rule with the chances that one has then, and take the mean. $\square$

Look at the price in the last proof once more. If one exchanges $X$ and $Y$, it does not change. So what you save on me by knowing $Y$ is as much as what you would save on $Y$ by knowing me:
$$H(X) - H(X \mid Y) = H(Y) - H(Y \mid X) .$$
Smoke tells us as much about fire as fire tells us about smoke. For this one has to look at the average, not at a single day.

And the last line of the law says why the guessing of letters became easier. What is left of the next letter, if one knows the three before it, is at most what is left if one knows two. *On average nobody guesses worse for having read more*, if they use it well. Shannon concluded from his experiments that somebody who knows the hundred letters before has something like one bit left for the next one. With $27$ possible signs, all equally likely, it would be $4.75$.

# Shadows
@ What can this say about things that nobody draws and nobody sends?

Somebody has piled up cubes in a room, in a regular grid, one or none in each cell. Some may float. You do not see them. But a lamp from above throws a shadow of $6$ squares on the floor, a lamp from the front one of $8$ squares on the wall, and a lamp from the side one of $12$.

:::piece shadows
:::

*Fill and empty the cells, floor by floor, and watch the three shadows.* The room of the piece is smaller. Try to have many cubes with small shadows.

:::try first
How many cubes can there be with the shadows $6$, $8$ and $12$? Find a bound, any bound.
+++ A hint
If you know which square of the floor a cube stands over, and which square of the front wall it covers, what do you know?
+++ Ours
The square on the floor says how far to the right and how far back the cube is, and the one on the front wall says how far to the right and how high. Together this fixes the cube. So there are at most $6 \cdot 8 = 48$ cubes.

The third shadow was not used, and we know "how far to the right" twice. That is a waste.
:::

Nothing here is random, and nobody sends anything. But we may *make* a message. Draw one of the cubes, each with the same chance. If there are $N$ cubes, the entropy of the result is $\log_2 N$. So whoever bounds this entropy bounds the number of the cubes.

:::try shadow
Let $X$, $Y$, $Z$ be the three coordinates of the drawn cube. What do the shadows say about $H(X, Y)$, $H(X, Z)$ and $H(Y, Z)$? Show that
$$2H(X, Y, Z) \le H(X, Y) + H(X, Z) + H(Y, Z) ,$$
and find the best bound for $N$.
+++ A hint
Each pair of coordinates is a square of a shadow. Not all squares need to be equally likely. What do you know all the same?
+++ Another hint
Take everything apart in the order $X$, $Y$, $Z$: $H(X, Y, Z) = H(X) + H(Y \mid X) + H(Z \mid X, Y)$. Do the same with the pairs. Which terms are too large on the right?
+++ Ours
The pair $(X, Y)$ is one of the $6$ squares on the floor. So $H(X, Y) \le \log_2 6$, however the weight may be spread over them. In the same way $H(X, Z) \le \log_2 8$ and $H(Y, Z) \le \log_2 12$.

For the inequality take the pairs apart:
$$\begin{aligned} H(X, Y) &= H(X) + H(Y \mid X),\\ H(X, Z) &= H(X) + H(Z \mid X)\\ &\ge H(X) + H(Z \mid X, Y),\\ H(Y, Z) &= H(Y) + H(Z \mid Y)\\ &\ge H(Y \mid X) + H(Z \mid X, Y). \end{aligned}$$
Each step says that more knowledge leaves less, on average. Now add up. On the right stands twice $H(X) + H(Y \mid X) + H(Z \mid X, Y)$.

So $2\log_2 N \le \log_2(6 \cdot 8 \cdot 12) = \log_2 576$, and $N \le 24$. A brick with the sides $2$, $3$ and $4$ has these shadows and $24$ cubes.
:::

:::law Three shadows
If a finite set of cubes in a grid has shadows with $a$, $b$ and $c$ squares in the three directions, it has at most $\sqrt{abc}$ cubes.
:::

Lynn Loomis and Hassler Whitney proved this in 1949, without entropy. The way with a drawn cube goes back to James Shearer. You do not see the cubes. You know nothing about their arrangement. And still a sentence about the average effect of news tells you how many there can be.

The same law speaks about people.

:::try triangles
Among some people there are $m$ pairs who know each other. How many triangles are there at most, that is, groups of three in which each knows each? Try it with $m = 4950$, the number of pairs among $100$ people.
+++ A hint
Make cubes out of triangles. Where are the coordinates?
+++ Ours
Number the people. Let the cube $(x, y, z)$ be there if $x$, $y$, $z$ form a triangle. A triangle can be written in six orders, so $t$ triangles give $6t$ cubes. Each shadow consists of pairs $(x, y)$ who know each other, and each pair can be written in two orders. So each shadow has at most $2m$ squares, and
$$6t \le \sqrt{(2m)^3}, \qquad t \le \frac{\sqrt2}3\,m\sqrt m .$$
For $m = 4950$ this is $164\,172$. A hundred people who all know each other form $\binom{100}3 = 161\,700$ triangles. So the bound is nearly reached.
:::

## Half of the sets

Here is a question that sounds like a puzzle for children. Somebody has written down a finite list of different finite sets, not only the empty one. Whenever two sets are on the list, their union is there too. *Is there always an element that lies in at least half of the sets?*

Take all subsets of a set that is not empty: each element lies in exactly half. Small examples do it at least as well. The question is ascribed to Péter Frankl, in 1979, and it is not decided. For decades nobody could even show that there must be an element in one set out of a hundred, or out of a million.

In November 2022 Justin Gilmer had the idea to *draw two sets*. Let $A$ and $B$ be drawn from a list with $N$ sets, independently and each set with the same chance. The union $A \cup B$ is on the list again. So its entropy is at most $\log_2 N$, and this is the entropy of $A$ alone. In a word: *to unite must not make things more uncertain.*

:::try unite
Look at one single element, which lies in $A$ with the chance $p$. With which chance does it lie in $A \cup B$? For which $p$ is one more uncertain about the union than about $A$?
+++ A hint
The entropy of a yes or no with the chances $p$ and $1 - p$ grows from $p = 0$ to $p = \frac12$, and is the same for $p$ and $1 - p$.
+++ Another hint
Two chances $p < r$ with $p < \frac12$: when does $r$ have the larger entropy?
+++ Ours
It is missing in the union if it is missing in both. So it lies in $A \cup B$ with the chance $r = 1 - (1-p)^2$, which is larger than $p$ for $0 < p < 1$.

One is more uncertain about $r$ than about $p$ if $r$ is nearer to $\frac12$ than $p$, that is, if $p < r < 1 - p$. The right part says $(1 - p)^2 > p$, or $p^2 - 3p + 1 > 0$. For $p$ between $0$ and $1$ this means
$$p < \frac{3 - \sqrt5}2 = 0.3819\dots$$
So for a rare element, union makes things more uncertain.
:::

If every element were rare, one would expect that the union as a whole is more uncertain than one set. That would be a contradiction, so some element is not rare. The difficulty is that the elements depend on each other, and one cannot simply add. *On trust:* Gilmer got through with one hundredth: some element lies in at least one percent of the sets. In the same month others reached $\frac{3 - \sqrt5}2$, the number that you have just found for a single element. By now one is a little beyond it, and still far from one half.

:::found
A set can be counted by drawing from it. Whatever leaves little open about the drawn element makes the set small. And what a shadow or a union says about it can be added up, in bits.
:::

# Where it ends
@ What can no weight tell?

:::try one
Take one particular message, say this sentence. How far can it, and it alone, be squeezed?
+++ A hint
You may choose the list of words.
+++ Ours
To a single bit. Choose a list in which the word $0$ means just this sentence, and all other messages begin with $1$. One can go down to nothing, if no other message is possible: the entropy of something certain is $0$.
:::

So for one single message the question has no answer. There is no such thing as the amount of information *in* a message. There is only what it takes to pick it out among those that could have come instead. The first million digits of $\pi$ look as if they had been tossed with a die with ten sides. Each digit occurs close to a hundred thousand times, and our list that learns saves nothing on them. But for somebody who knows what they are, half a line is enough. *The weights are not in the message. They are in whoever expects it.*

**The letters say nothing about the row.** Entropy belongs to a source and not to its single letters.

:::try thrice
Somebody tosses a fair coin and writes each result three times: $000111111000\dots$ What is the entropy of a single digit of this row? How many bits for each digit does one need?
+++ Ours
Each single digit is $0$ or $1$ with the same chance, so its entropy is $1$. But a row of $3m$ digits has only $2^m$ equally likely possibilities. So $m$ bits are enough, a third of a bit for each digit. That is no contradiction to the law about long rows, because there the letters were independent.
:::

The other way round it is the same. One may count how often each letter occurs in English and gets an entropy of a little more than four bits. That is a bound from above, and the guessing player with a memory was near one.

**The average forgets that nobody may err.** For the boxes it cost me nothing that I did not know what you knew. That was luck.

:::try cards3
One of three cards is drawn. I see it. You are told one of the two others, so you know one card that was *not* drawn. How many bits are left for you? How many different messages do I need, if I know what you were told? And how many if I do not know it, and you must never err?
+++ A hint
Two of my cards need different messages if there is a hint that leaves both of them open.
+++ Ours
You hesitate between two cards. If you were told each of the others with the same chance, both are equally likely, and one bit is left. If I know what you know, two messages are enough: "the one on the left of the two", or "the one on the right".

If I do not know it, I need three. For any two cards you may have been told the third one, and then you hesitate between just these two. So any two cards need different messages.

The price for my not knowing is $\log_2 3 - 1 = 0.58\dots$ bits, and no average shows it.
:::

**It may be infinite.** All our lists had finitely many messages. If there are infinitely many, each can still have a word of finite length.

:::try endless
Divide the weight $1$ among infinitely many messages so that $\sum p_i\log_2\frac1{p_i}$ has no bound. What does it mean?
+++ A hint
Form groups. Give the group number $k$ the weight $2^{-k}$, and divide it equally among very many messages.
+++ Ours
Let the group number $k = 1, 2, 3, \dots$ have the weight $2^{-k}$, divided equally among $2^{2^k}$ messages. Each of these has the chance $2^{-k-2^k}$, and its surprise is $k + 2^k$. So the group contributes $2^{-k}(k + 2^k) > 1$ to the sum, each group, without end.

Every message can have a word, with $k + 2^k$ bits for the group $k$, and the rooms fit exactly. Each day a finite word arrives. But the average length is infinite. If the messages of the days are independent of each other, then the mean over the days so far surely grows beyond all bounds in the long run, although nothing infinite ever happens.
:::

**It does not know what matters.** "The bridge is closed" and "The bridge is open" may differ by one bit, and so may "tea" and "coffee". Shannon said it on the first page in 1948: for the task of the engineer the meaning of a message does not matter. The bits say how much there is to choose. They do not say what the choice is about.

# Your turn
@ Where is the room, and who gets it?

## Four problems

:::try sort
**In order.** Somebody has $n$ cards with different numbers, face down. You may ask which of two cards has the larger number, as often as you like, and at the end you must know the order of all cards. Show that at least $\log_2(1 \cdot 2 \cdots n)$ questions are needed on average, if all orders are equally likely. How many are needed for five cards in the worst case, and is there a plan that does it with so many?
+++ A hint
A row of answers is a word, and it must tell all orders apart. For five cards there are $120$ orders.
+++ Another hint
For the plan compare two and two cards first, and then the larger ones of the two pairs.
+++ Ours
There are $n! = 1 \cdot 2 \cdots n$ orders, all with the same weight. The rows of answers form a clear list, so their average length is at least the entropy $\log_2 n!$.

For five cards $2^6 = 64 < 120$, so some order needs at least $7$ questions. And $7$ are enough. Compare $a$ with $b$ and $c$ with $d$, say $a < b$ and $c < d$. Compare the larger ones, say $b < d$. Now $a < b < d$, and $c < d$. After three questions put the fifth card $e$ into the row $a, b, d$, beginning with the middle one. This takes two. Now $c$ has to be put in order with the cards that may be smaller than $d$: these are $a$, $b$ and perhaps $e$. They are at most three and already in a row, so two more questions are enough, beginning with the middle one again.
:::

:::try twice
**Squeezed twice.** The messages have the chances $2^{-l_1}, \dots, 2^{-l_n}$ with whole numbers $l_i \ge 1$, and the words of a clear list have exactly these lengths. Each day a message is drawn, independently, and its word is written behind the others. What does the endless row of bits look like? Could one squeeze it once more?
+++ A hint
Go backwards. Toss a fair coin for ever, and read the tosses as words of the list. Can this always be done?
+++ Ours
The rooms add up to $1$, so the words fill the line. So each endless row of tosses begins with exactly one word of the list, and with the word $i$ this happens with the chance $2^{-l_i}$. After that the tosses begin anew. So if one reads the tosses of a fair coin as words, one gets the messages, independently, each with its right chance. Read backwards this says that the row that is written each day *is* a row of tosses of a fair coin.

So its first $m$ bits have the entropy $m$, and nobody can squeeze them. What has been squeezed perfectly looks like pure chance. This is why no program can shorten its own results again and again.
:::

:::try hats
**Seven hats.** Seven people get hats, each red or blue by the toss of a coin. Each sees the six others and not their own. At a sign, all at once, each says "red", "blue" or nothing. They win together if at least one of them speaks and nobody who speaks is wrong. They may agree on a plan beforehand. One of them alone could always say "red" and win half of the time. How can they win seven times out of eight? And why can no plan do better?
+++ A hint
Give them the numbers from $1$ to $7$, and think of the boxes.
+++ Another hint
Add up the numbers of the red hats without carrying. When is the sum $0$? How rare is it, and who can see that it is possible?
+++ Ours
Write the numbers $1$ to $7$ in binary, and let $s$ be the sum of the numbers with red hats, without carrying. Each sum from $0$ to $7$ belongs to the same number of the $128$ cases, namely $16$. (If one changes the hat with the number $s$, a case with the sum $s$ becomes one with the sum $0$, and back.) So $s = 0$ has the chance $\frac18$.

*The plan is to bet that it is not $0$.* Each person works out which of the two colours of the own hat would make the sum $0$. For the person with the number $j$ this happens if the numbers of the others add up to $0$ (then blue does it) or to $j$ (then red does it). In these cases they name the other colour, and otherwise they say nothing. If $s$ is not $0$, only the person with the number $s$ speaks, and is right. If $s = 0$, all seven speak and are wrong.

*No plan does better.* A person who speaks is right in just as many of the $128$ cases as wrong, since what they say depends only on the other hats, and with these the own hat is red in one case and blue in another. So over all cases there are as many right words as wrong ones. Each case that is won uses up at least one right word, and a case that is lost has at most seven wrong ones. So there are at most seven times as many wins as losses. The art is to be wrong all together.
:::

:::try few
**Few heads.** Let $h(x) = x\log_2\frac1x + (1-x)\log_2\frac1{1-x}$ be the entropy of a coin with the chance $x$. Show that for $1 \le k \le \frac n2$
$$\binom n0 + \binom n1 + \dots + \binom nk \le 2^{n\,h(k/n)} .$$
+++ A hint
The left side counts something. Draw one of these things.
+++ Another hint
What is the chance that the first place of the drawn row is a head? Use that $h$ grows from $0$ to $\frac12$.
+++ Ours
On the left stands the number of rows of $n$ tosses with at most $k$ heads. Draw one of them, each with the same chance. Its entropy is the logarithm of this number. It is at most the sum of the entropies of the $n$ places.

All places have the same chance $x$ of a head, because one may exchange places. The average number of heads is $xn$ and at most $k$. So $x \le \frac kn \le \frac12$, and $h(x) \le h\left(\frac kn\right)$. Together the logarithm is at most $n\,h\left(\frac kn\right)$.

For $n = 1000$ and $k = 100$ this is about $2^{469}$, the number that we know from the bent coin.
:::

## Still open

**Letters that vanish.** You send a long row of bits, and on the way each bit gets lost with the chance $\frac1{10}$, without a gap. Nobody tells the receiver where something is missing. How many bits for each bit sent can one still tell reliably? If the lost places are marked, it is $\frac9{10}$. If they are not marked, nobody knows the number.

**Half of the sets.** Is there always an element in at least half of the sets of a list that is closed under union?

**The rules of news.** For three quantities $X$, $Y$, $Z$ all linear inequalities between their entropies that hold always follow from $H(X \mid Y, Z) \le H(X \mid Z)$ and the like. For four quantities this is no longer so. Zhen Zhang and Raymond Yeung found a new one in 1998. Since then endless families of them have been found, and nobody has a complete list.

**A language.** How many bits has a letter of English, if one knows everything that came before? Shannon measured people. One can only measure from above: each better twin lowers the number, and none can prove to be the best.

:::answer 3
**How far can a message be squeezed?** Answer for the last time. Say what the end depends on, and who has to know what.
:::

:::ours
**Our answer.** A single message has no such limit. What can be squeezed is a choice among messages that could come, and one needs somebody who expects some of them more than others. There is one unit of room, and a word of length $l$ takes $2^{-l}$ of it. The messages have weights. It is best to give each as much room as it has weight, and then the average length is the entropy. No trick gets below it, and one comes as near as one likes, if one tells many things in one breath.

Whoever lays out the room for wrong weights pays for it with every message, and by the same number the error comes to light. One need not know the weights beforehand. Whoever divides the room fairly among several beliefs, one of which is right, learns it on the way, and pays little for this. For a coin with an unknown weight the price of $n$ tosses is at most $\log_2(n+1)$ bits. And what the other one already knows need not be told, sometimes even if one does not know what it is.

So on average messages can be squeezed down to their surprise, for somebody who expects the right things. And because nobody has to send anything in earnest for this, one can count with it: draw from a set, and what is left open about the drawn element says how large the set can be.
:::

:::found
- A sentence as a row of guesses, for a twin who expects the same
- No program shortens every file, and none shortens one in a thousand by eleven bits
- One unit of room: which lengths words can have, clear or only readable
- Entropy, and why no list gets below it
- Three answers on a balance, and thirteen coins that no plan can master
- The best plan of questions, found from its end
- One point on a line instead of an endless list
- Typical rows, and the step at the entropy
- The price of a wrong belief, in bits, in money and as evidence
- A list that learns an unknown coin for $\log_2(n + 1)$ bits
- Seven bits for a list of $127$ boxes
- News helps, on average
- At most $\sqrt{abc}$ cubes with the shadows $a$, $b$, $c$
- Two sets drawn at random, and a question from 1979
- Seven hats that win seven times out of eight
:::
