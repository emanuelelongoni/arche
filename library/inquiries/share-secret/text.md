title: In front of everyone
question: How can a secret be kept while everybody listens?
design: share-secret
needs: remainders and how to calculate with them; chances of independent events; polynomials and how many zeros they can have; Fermat's theorem on powers modulo a prime
colour: #8f2f3f
form: chapters

# Two sheets of noise
@ What does a listener hear?

Here are two transparent sheets. Each is covered with small black and clear fields, without any order. You may look at each of them as long as you like. There is nothing to be found.

:::piece sheets
:::

*Push one sheet over the other.* A picture appears, and it is gone again if they are shifted by a single field.

Say that a friend took the first sheet home last week. Today you stand on one side of a crowded square, your friend on the other. You hold up the second sheet, so that all can see it, photograph it, and take it home. Only your friend sees the picture.

:::try sheets
How are two such sheets made? And does either of them, taken alone, know anything of the picture?
+++ A hint
Every point of the picture is a little square with two halves on each sheet, one black and one clear. What does one see through both sheets if the same half is black on both? And if it is not?
+++ Another hint
Make the first sheet before you have chosen the picture.
+++ Ours
*The first sheet.* For each point toss a coin. It says which half is black, the left one or the right one.

*The second sheet.* Where the picture is to be bright, make the same half black as on the first sheet. Then half of the point stays clear. Where the picture is to be dark, take the other half. Then nothing remains clear.

The first sheet knows nothing, for it was made before the picture. And the second? At each point it shows the result of a coin, sometimes as it fell and sometimes turned round. A fair coin that is turned round is a fair coin. So the second sheet is a row of fair tosses too, whatever the picture is. If the two were exchanged, nobody would notice.
:::

So where is the picture? Not in the first sheet, and not in the second. It is not hidden somewhere in them, too small or too faint for our eyes. It is in the *comparison* of the two, and nowhere else. Moni Naor and Adi Shamir described sheets of this kind in 1994.

:::answer 0
Your friend had a sheet from you. Now think of somebody whom you have never met, on the other side of the square. **How can a secret be kept while everybody listens?** Is it possible at all? Write down what you believe now.
:::

## What "nothing" means

We need an exact word for what the people in the square have learned. They know how the sheets are made. They may be cleverer than we are. They may have had a good idea of the picture before.

*A listener learns nothing if everything that can be heard has the same chance, whatever the secret is.* Then no secret has become more or less likely than it was before, and no cleverness helps. There is nothing to be clever about.

The same can be done with numbers. We calculate with remainders on division by $n$, as on a clock with $n$ hours.

:::law The mask
Let $m$ be one of the numbers $0, \dots, n - 1$. Choose $k$ among the same numbers, all with the same chance, and independently of $m$. Then the remainder of $m + k$ on division by $n$ has every value with the chance $\frac1n$, whatever $m$ is.
:::

For to get the value $c$, one needs exactly one $k$, namely the remainder of $c - m$. The number $k$ is the mask, and $m + k$ is the masked number. Whoever knows $k$ takes it off again.

:::try salaries
Three colleagues would like to know the average of their salaries. None of them wants to tell the others their own. There is nobody whom all of them trust, but they can whisper. What do they do?
+++ A hint
Let the first one put on a mask that covers more than one salary.
+++ Ours
They agree on a number $n$ that is larger than the sum can be. The first colleague chooses a mask $k$ and whispers $k$ plus the own salary to the second, as a remainder of $n$. The second adds the own salary and whispers the result to the third. The third does the same and whispers it back to the first. The first takes off $k$ and tells everybody the sum.

The second and the third have heard a masked number, and by the law it says nothing about the salaries before it. The first one learns the sum and nothing more, and the sum was to be known by all.

One weakness remains. If the first and the third put their heads together, they know what the second has heard and what the second has said, and so the salary of the second. But look: those two know their own salaries and the sum. So they could find it in any case.
:::

## Not twice

The same sheet once more would be convenient. One gives it to the friend, and uses it for every picture that is still to come.

:::try twice
Somebody has used one mask sheet for two pictures, and held up both results. What can the people in the square do? *Choose "One mask for two pictures" above, and lay the two sheets that everybody has seen on each other.*
+++ Ours
At each point both results contain the same toss. If the two pictures agree at this point, the results have the same black half, and if not, they have opposite ones. So the two sheets on each other show the places where the pictures differ. That is no picture of either, but it is far from nothing.

With numbers: from $m + k$ and $m' + k$ one gets $m - m'$. The mask has fallen out.
:::

Frank Miller described masks for telegrams in 1882, one for each message. It is not always done. During the Second World War pages with masks for Soviet telegrams were used more than once, and for that reason some of these telegrams could be read later.

One would like to do with less. Must the mask be as long as the message? Perhaps a clever machine can make much out of a short secret.

:::try keys
Before they part, two friends agree on one of $K$ possible keys. Later one of them wants to send the other one of $M$ possible messages, in front of everybody. The friend can always read it with the key. The listeners know the method and learn nothing, in the exact sense. Show that $K \ge M$.
+++ A hint
Look at one text $c$ that is sent for some message. For how many other messages may the same $c$ be sent?
+++ Another hint
If two messages lead to the same $c$ with the same key, what will the friend read?
+++ Ours
Let $c$ be a text that is sent with a positive chance for some message. The listeners learn nothing, so $c$ has the same chance for every message. So for each message $m$ there is a key, say $k(m)$, with which $m$ can be sent as $c$.

The friend holds a key and $c$, and reads one message. So if $k(m) = k(m')$, then $m = m'$. So different messages belong to different keys, and there are at least as many keys as messages.
:::

:::law As many keys as messages
If the listeners learn nothing and the friend can always read the message, then the two must have agreed before on one of at least as many keys as there are messages.
:::

Claude Shannon published this in 1949. It is sobering. To keep a film secret, one needs beforehand a secret that is as long as the film. And with a stranger one has agreed on nothing, so one can say nothing. It looks as if our question had been answered on the first few pages, and with no.

But the law has conditions, and each is a door.

# Three of five
@ Can a secret lie in nobody's hands?

The number of a safe shall be given to five people. Any three of them shall be able to open it. Two of them shall not only fail. They shall *learn nothing*.

:::try pieces
The number has six digits. Somebody proposes to cut it into three pieces of two digits, and to give each of the five some of the pieces. Why can this not be good enough? And how do you share the number among five people so that all five are needed, and four learn nothing?
+++ A hint
For the second question use masks.
+++ Ours
Whoever holds a piece knows two digits. For this one person alone, only $10\,000$ of the million numbers are left. That is a great deal, and not nothing.

For all five: give four people a mask each, $k_1, \dots, k_4$, chosen independently, and give the fifth the remainder of $s - k_1 - k_2 - k_3 - k_4$ on division by a million, where $s$ is the secret. All five shares together have the sum $s$. If the fifth is absent, the other four hold only masks. If somebody else is absent, the share of the fifth has a mask on it that nobody present knows. In both cases every secret fits equally well.
:::

For three of five one needs a new idea. Begin with two of five. Two points determine a line, and one point does not.

Let the secret be the height at which a line meets the axis over $0$. The person with the number $1$ gets the height of the line over $1$, the person with the number $2$ the height over $2$, and so on. Two people know the line. One person knows a single point, and through it there is a line to *every* height over $0$.

:::piece shares
:::

*Open the shares one after the other.* On the left you see how many ways lead to each height over $0$. Then change to "three are needed".

Here we calculate with remainders on division by $11$. That is why the lines look like scattered points. It is not done to make things difficult. If one drew real lines, one could not choose the slope so that all slopes have the same chance, and a person whose point lies very high would guess that the secret is a large number. Among eleven slopes one can choose fairly.

For three of five one takes a parabola, $f(x) = s + bx + cx^2$. The numbers $b$ and $c$ are chosen by chance, all with the same chance, and the secret is $s = f(0)$.

:::try values
Let $p$ be a prime. We look at the polynomials $f(x) = c_0 + c_1x + \dots + c_{k-1}x^{k-1}$ whose coefficients are remainders on division by $p$. Choose $k$ different places and prescribe a value at each. Show that exactly one of these polynomials takes these values.
+++ A hint
How many such polynomials are there? How many ways to prescribe the values?
+++ Another hint
Can two different polynomials have the same values at all $k$ places? Look at their difference.
+++ Ours
There are $p^k$ polynomials and $p^k$ lists of $k$ values. Two different polynomials never give the same list. For their difference is a polynomial of degree at most $k - 1$ that is not zero, and such a polynomial has at most $k - 1$ zeros modulo a prime. So the $p^k$ polynomials give $p^k$ different lists, and these are all.
:::

:::try silent
Let $k$ people be needed, and let the prime $p$ be larger than the number of people. The coefficients $c_1, \dots, c_{k-1}$ are chosen by chance, and the secret is $c_0$. Show that any $k$ people find the secret and that any $k - 1$ people learn nothing.
+++ A hint
Add the place $0$ to the places of the $k - 1$ people.
+++ Ours
$k$ people know $k$ values at different places. Only one polynomial fits, and its value at $0$ is the secret.

Now let $k - 1$ people look at their shares. Take any secret $s$ that one likes. The value $s$ at the place $0$ and the $k - 1$ shares are $k$ prescribed values at different places, and exactly one polynomial fits. So for each secret there is exactly one among the $p^{k-1}$ equally likely choices that leads to just these shares. So these shares have the chance $\frac1{p^{k-1}}$, whatever the secret is.
:::

:::law The secret at zero
Let the $p$ possible secrets be the remainders on division by a prime $p$ that is larger than the number of people. A secret can be shared among them so that any $k$ of them can find it, and any $k - 1$ of them learn nothing.
:::

This is Adi Shamir's method, from a paper of 1979 that fills not quite two pages. The law holds against listeners with unlimited patience and unlimited machines. Two people, where three are needed, have not a difficult problem but *no* problem that could be solved.

:::try recover
Three are needed, and the prime is $11$. The people $2$, $3$ and $5$ come together. Their shares are $9$, $3$ and $10$. Find the secret.
+++ A hint
There are numbers $u, v, w$, the same for all parabolas, with $f(0) = u f(2) + v f(3) + w f(5)$. Test $1$, $x$ and $x^2$.
+++ Ours
We look for $u + v + w = 1$, $2u + 3v + 5w = 0$ and $4u + 9v + 25w = 0$. The solution is $u = 5$, $v = -5$, $w = 1$. So the secret is $5 \cdot 9 - 5 \cdot 3 + 10 = 40$, and this leaves $7$ on division by $11$. The parabola was $7 + 2x + 5x^2$.
:::

## Calculate with what nobody knows

Five people hold the shares of a secret $s$, and also the shares of another secret $t$, made with two polynomials $f$ and $g$. Nobody knows $s$ or $t$. Now let each of them add their two shares. The person $i$ then has $f(i) + g(i)$. That is the value of the polynomial $f + g$ at the place $i$. So the five hold the shares of $s + t$, a number that nobody has ever calculated.

:::try ballot
Five people want to vote with yes or no. They have only each other, and each may whisper to each. They want to know the number of votes for yes and nothing else, even if two of them put their heads together. How?
+++ A hint
Everybody has a secret, $1$ or $0$.
+++ Ours
Each of the five shares the own vote, $1$ or $0$, among all five, three of whom are needed, with the prime $11$. So everybody receives five shares, one from each. Each adds the five and says the result aloud.

These five sums are the values of the sum of all five polynomials. Any three of them give its value at $0$, and that is the number of votes for yes. It is at most $5$, so nothing is lost with the remainders.

What do two people see who put their heads together? Two shares of each foreign vote, which say nothing about it. And the five sums, from which they get the sum of all polynomials. They take away their own two. What remains is the sum of the three foreign polynomials, of degree at most two. But they know this one already: its values at their own two places are the sums of the shares that they hold, and its value at $0$ is the number of foreign votes for yes, which follows from the result. So the five sums tell them the result and nothing more.
:::

With multiplication one has to be careful. $f(i)\,g(i)$ is the value of the polynomial $f \cdot g$, and its value at $0$ is $s \cdot t$. But its degree is $4$. So now all five are needed.

## How short can a share be?

In Shamir's method each share is one of $p$ numbers, just like the secret. Could it be shorter?

:::try short
In some method, whatever it is, a group $A$ of people learns nothing. If one more person $X$ comes, the group can always find the secret. Show that $X$ has at least as many possible shares as there are secrets.
+++ A hint
Fix the shares of the group $A$. Which secrets are still possible?
+++ Another hint
You have done it before, with two friends and a key.
+++ Ours
Take shares for the group $A$ that can occur. As $A$ learns nothing, they can occur with every secret. So for each secret there is a share of $X$ that can occur together with them. The shares of $A$ and of $X$ determine the secret. So different secrets need different shares of $X$.
:::

It is Shannon's law, word for word. The shares of the group are the text that is held up in the square, and the share of $X$ is the key. *What everybody hears, and what one of them holds in the hand*: in all that follows there are these two.

:::read R:dev.ring.free.values.do-values-decide | Do its values decide a polynomial?
Why a polynomial has at most as many zeros as its degree, and what can happen if one does not divide by a prime.
:::

# Seven cards
@ Can a game of cards take the place of a meeting?

Two strangers have no sheet in common. But let us be modest. Let somebody deal cards to them.

There are seven cards, with the numbers $1$ to $7$. Anna gets three, Ben gets three, and Clara gets the last one. Everybody looks only at their own. *Now Anna and Ben would like to tell each other their cards. They may only speak aloud, and Clara hears every word.* They have never agreed on anything. At the end Clara shall not know of a single one of the six other cards who has it.

:::try careless
Anna has $1, 2, 3$. She says: "I have $1, 2, 3$, or I have $4, 5, 6$." Why is this not good?
+++ A hint
Anna does not know which card Clara has.
+++ Ours
If Clara has $7$, all is well. Ben has $4, 5, 6$ and understands, and Clara is as wise as before. But if Clara has the card $4$, she sees that the second half of the sentence is false. Then she knows Anna's cards, and Ben's too. Anna cannot exclude this.
:::

Anna needs a longer list of triples, with her own among them, that is good for *every* hand which Ben can have and for *every* card which Clara can have.

:::piece plane
:::

The seven triples in the piece are the lines of a small geometry. *Any two of its lines have exactly one common card, and any two cards lie on exactly one common line.* One of the lines is drawn as a circle. Anna writes her three cards on any line, and puts the other four on the free places by chance. Then she reads out the seven lines, ordered by their numbers so that the order betrays nothing, and says: "My hand is one of these."

:::try ben
Show that Ben now knows Anna's cards, whatever he holds.
+++ A hint
Which lines remain for him? Could there be two?
+++ Ours
Anna's cards are among the four that Ben does not have. If two lines lay in these four cards, they would have at least two cards in common, because three and three are six, and there are only four. But two lines have only one card in common. So only one line avoids Ben's hand, and it is Anna's.
:::

:::try clara
Show that Clara learns nothing about any single card: for her, each of the six other cards is with Anna with a chance of exactly $\frac12$, just as before.
+++ A hint
How many lines avoid Clara's card? On how many of these does another given card lie?
+++ Ours
On each card there are three lines. For the other six cards are divided among its lines, two on each. So four of the seven lines avoid Clara's card $c$.

These four are equally likely for her. Before Anna spoke, all hands without $c$ were equally likely. And if Anna's hand is one of the four, the chance that her drawing comes out with just these seven lines is the same for each, since she places the other cards by chance and no line is distinguished. (The figure can be turned so that any line goes to any other.)

Now take another card $x$. Three lines go through it, and exactly one of them contains $c$. So $x$ lies on two of the four lines.
:::

Now Ben says aloud: "Clara has the card $c$." Clara knew that. But Anna did not, and now she knows Ben's cards as well.

:::law Seven cards
After these two sentences Anna and Ben know where all the cards are. For Clara there are still four possible hands of Anna, all with the same chance, and each foreign card is with Anna with the chance $\frac12$.
:::

Thomas Kirkman considered such a deal in 1847 and proposed the seven triples. In 2000 the problem was posed at the Mathematics Olympiad in Moscow, and there a shorter solution was expected: Anna says the sum of her cards, as a remainder on division by $7$. All seven cards have the sum $28$, so Ben takes away his own and Anna's sum, and has Clara's card. It works, and Clara never knows a card for certain. But she learns something. If she has the $7$ and Anna says $1$, then Anna has $1, 2, 5$ or $1, 3, 4$ or $4, 5, 6$, and so the card $1$ is with her in two cases out of three. The geometry is cleaner.

:::try twobits
Two strangers, seven cards, two sentences. Show that Anna and Ben can now send a message in front of Clara, one of the four words *north, south, east, west*, so that she learns nothing, in the exact sense.
+++ A hint
There are four hands that Clara cannot tell from each other. Anna and Ben know which one it is.
+++ Ours
All three can write down the four lines that avoid Clara's card, in the order in which Anna has read them out, and number them $0, 1, 2, 3$. Anna and Ben know the number $k$ of the true line. For Clara all four numbers have the same chance. So $k$ is a mask. The four words get the numbers $0$ to $3$ as well, and Anna says aloud the remainder of $m + k$ on division by $4$.
:::

So they have a common sheet after all, a tiny one. They have found it in a conversation that everybody heard. Where does it come from? Not from the conversation. When the cards were dealt, Ben learned something about Anna's hand: three cards that she does not have. *The dealer was the meeting.*

## Without a dealer

And if there is no dealer? Anna and Ben are on two sides of the square, and each has only a coin of their own. They may toss it as often as they like, talk to each other as long as they like, and agree aloud on any rule. At the end both shall have the same number, surely, and it shall be their secret.

Let us write all that Anna has tossed as one long row $a$, and all that Ben has tossed as $b$. Then everything that she says depends on $a$ and on what she has heard, and everything that he says depends on $b$ and on what he has heard.

:::piece rows
:::

*Each row is something that Anna may have tossed, each column something that Ben may have tossed. The fields that are drawn are the pairs that fit the whole conversation, as the listener knows it. Give each row the number with which Anna would end, and each column the number of Ben. In every field that is drawn the two must be equal.*

:::try rectangle
Suppose that the pairs $(a, b)$ and $(a', b')$ both lead to the same conversation, word for word. Show that $(a, b')$ leads to it too. Conclude that the listener can find the common number.
+++ A hint
Follow the conversation from the first sentence. Who speaks, and what does the sentence depend on?
+++ Another hint
Anna's number at the end depends only on her row and on the conversation, Ben's only on his. Compare $(a, b)$, $(a, b')$ and $(a', b')$.
+++ Ours
*The conversation.* Let Anna have tossed $a$ and Ben $b'$. Suppose that up to some moment all has been said as in the given conversation. If Anna speaks next, her sentence depends only on $a$ and on what was said, so it is the same as with $(a, b)$. If Ben speaks next, his depends only on $b'$ and on what was said, so it is the same as with $(a', b')$. So the whole conversation is the same.

*The number.* So for the pairs $(a, b)$, $(a, b')$ and $(a', b')$ the two end with a common number each time. Anna has the same number with $(a, b)$ and with $(a, b')$, since she cannot tell the two apart. Ben has the same number with $(a, b')$ and $(a', b')$. So the number is the same for all pairs that fit the conversation. The listener takes *any* pair that fits, plays the conversation through, and has it.
:::

:::law Nothing from nothing
Let two people have nothing in common at the beginning, and let them speak so that everybody hears it. If they surely end up with the same number, then this number is determined by what everybody has heard.
:::

In the piece the pairs that fit form a full rectangle, and then all rows and all columns must have the same number. With the cards it was different. There the pairs of hands that fitted form only a diagonal, for if Anna has this hand, Ben must have that one. On a diagonal every row may have its own number.

:::answer 1
With a sheet from last week it is possible. With shares, and with dealt cards, it is possible too. Two people who have nothing in common cannot do it, and that was proved. **How can a secret be kept while everybody listens?** What do you say now? And is there still a door in the last law?
:::

# Two padlocks
@ What if the listener has too little time?

Let us send a parcel. The messenger opens every box that is not locked. Anna has a padlock with a key, Ben has another one with another key. The keys do not go by post.

:::try box
How does Anna get a ring to Ben?
+++ A hint
The box may travel more than once, and it can carry two padlocks.
+++ Ours
Anna puts the ring into the box, closes it with her padlock, and sends it. Ben cannot open it. He adds *his* padlock and sends the box back. Anna takes off hers and sends the box again. Now it carries only Ben's lock, and he opens it.
:::

Three journeys, and the box was locked each time. What made it possible? The two locks can be taken off in another order than the one in which they were put on.

We already know locks with this property, the masks. Let the ring be a number $m$.

:::try threemasks
Anna sends $m + a$. Ben adds his mask and sends back $m + a + b$. Anna takes off $a$ and sends $m + b$. All this is said aloud, as remainders on division by $n$. What has the listener learned?
+++ Ours
Everything. The first number minus the second plus the third is $(m + a) - (m + a + b) + (m + b) = m$.
:::

Each of the three numbers alone says nothing. Together they say all. And we could have known it, for "nothing from nothing" holds here as well: at the end Ben has Anna's number, so it is determined by what was heard.

But *determined* is not yet *found*. The listener in our proof plays through all possible tosses. If there are $2^{1000}$ of them, that will never be finished. So the last door is a matter of time. We need locks that can be taken off in any order, and for which it takes a very long time to find the key by comparing the locked box with the open one.

## Powers

Take a prime $p$, and lock a number $m$ between $1$ and $p - 1$ by raising it to a power, $m \to m^a$, always as a remainder on division by $p$. Two such locks can be put on and taken off in any order, for $(m^a)^b = (m^b)^a$. And if one compares $m$ with $m^a$, the exponent does not simply drop out as a mask did.

Then one can even do without the ring. In 1976 Whitfield Diffie and Martin Hellman proposed the following. All in the square agree on a prime $p$ and a number $g$. Anna chooses a secret exponent $a$ and shouts $g^a$. Ben chooses a secret exponent $b$ and shouts $g^b$. Then Anna raises Ben's number to the power $a$, and Ben raises Anna's number to the power $b$. Both have
$$g^{ab} .$$

:::piece clock
:::

:::try agree
Let $p = 29$ and $g = 2$. Anna takes the exponent $9$ and Ben $20$. What does each of them shout, and which number do both have at the end? You are the listener: how do you find Anna's exponent?
+++ A hint
Do not calculate $2^{20}$ and divide. Square, and take the remainder each time.
+++ Ours
$2^9 = 512$ leaves $19$. For $2^{20}$ square again and again: $2^5 = 32$ leaves $3$, so $2^{10}$ leaves $9$, and $2^{20}$ leaves $81 - 58 = 23$. So they shout $19$ and $23$. Anna gets $23^9$, Ben gets $19^{20}$, and both are $7$.

The listener writes down the powers of $2$ one after the other, $2, 4, 8, 16, 3, 6, 12, 24, 19$, and finds the $19$ at the ninth place. With $29$ the method is a toy.
:::

How large must $p$ be? That depends on how fast the two are, and how fast the listener is.

:::try fast
Show that $g^a$ can be calculated with at most $2\log_2 a$ multiplications, for $a \ge 1$. How many are that for an exponent with $600$ digits?
+++ A hint
How does one get from $g^{12}$ to $g^{24}$ and $g^{25}$?
+++ Ours
If one has $g^c$, one gets $g^{2c}$ by squaring, and $g^{2c+1}$ with one more multiplication. Write $a$ in the binary system. Begin with the first digit, that is with $g^1$, and for each further digit square, and multiply by $g$ if the digit is $1$. If $a$ has $d + 1$ binary digits, these are at most $2d$ multiplications, and $2^d \le a$.

A number with $600$ digits is less than $10^{600}$, and $\log_2 10 < 3.33$. So fewer than $4000$ multiplications are enough. After each of them one takes the remainder, so the numbers do not grow. A telephone does this in a moment.
:::

The listener who goes through all powers needs up to $10^{600}$ steps. But a good listener does not go through all.

:::try lists
Modulo $29$ the number $17$ is a power of $2$. Find the exponent by writing down two lists of six numbers each, and nothing else.
+++ A hint
Every number from $0$ to $35$ can be written as $6i + j$, with $i$ and $j$ between $0$ and $5$.
+++ Another hint
$2^{6i + j} = 17$ means $2^j = 17 \cdot 2^{-6i}$. The factor $2^{-6}$ is $5$, for $2^6 = 64$ leaves $6$, and $5 \cdot 6 = 30$ leaves $1$.
+++ Ours
The first list is $2^j$ for $j = 0, \dots, 5$: it is $1, 2, 4, 8, 16, 3$. The second begins with $17$ and goes on by multiplying with $5$: $17, 27, 19, 8, \dots$ The $8$ stands in both lists, in the first at $j = 3$ and in the second at $i = 3$. So the exponent is $6 \cdot 3 + 3 = 21$.
:::

In the same way two lists of about $\sqrt p$ numbers are enough for every prime $p$. This halves the number of digits. For a prime with $600$ digits it is still $10^{300}$, and there are not that many atoms in the universe. And there are better methods that use what is special about numbers, their prime factors. In 2019 a group of six people found an exponent for a prime with $240$ digits. The primes that are used for this purpose have more than $600$.

:::law What is proved
Anna and Ben have the same number at the end, and each of them needs only a few thousand multiplications if the numbers have some hundred digits. Whoever can find $a$ from $g^a$ has the number too.
:::

And what is *not* proved? That it takes a long time to find $a$. Nobody has a fast method for an ordinary computer, or nobody has told. Nor do we know whether the listener has to find $a$ at all. Perhaps there is a way from $g^a$ and $g^b$ to $g^{ab}$ that leads past both exponents. The two sheets were safe by a theorem. This is safe because many people have looked for a way for a long time.

At the Government Communications Headquarters in Britain Malcolm Williamson had written down the same idea in 1974, in a secret report. It became known in 1997.

## The sheet comes back

Now the two strangers have a common number $K = g^{ab}$. It can serve as a mask. Anna wants to send the number $m$, from $1$ to $p - 1$, and shouts $m \cdot K$. Ben divides by $K$.

:::try factor
We have multiplied in place of adding. Show that this is a mask as good as the first one: if $K$ had every value from $1$ to $p - 1$ with the same chance, the product would say nothing about $m$. And what did we have to give up?
+++ Ours
For each value $c$ there is exactly one $K$ with $m \cdot K = c$, namely $\frac cm$, since one may divide modulo a prime. So $c$ has the chance $\frac1{p-1}$, whatever $m$ is.

But for the listener $K$ does not have every value with the same chance. It is determined by what was shouted. A listener with unlimited time would find it, and then the message. That is what we had to give up, and by Shannon's law and by "nothing from nothing" there was no way to avoid it.
:::

# A lock that snaps shut
@ Can one person alone know the way back?

An open padlock can be closed by anybody. It takes no key. So send open padlocks to all the world, and keep the key. Then everybody can write to you, also people whom you do not know and while you are asleep.

Here is such a lock. *Everybody may know the numbers $33$ and $3$.* To send you a number $m$ from $0$ to $32$, one takes $m^3$ and its remainder on division by $33$. If somebody has $m = 5$, they send $125 - 99 = 26$. You raise $26$ to the power $7$, and there is the $5$ again.

:::piece grid
:::

:::try seven
Where does the $7$ come from? Why does it bring back *every* message, also $11$ and $12$?
+++ A hint
$33 = 3 \cdot 11$. In the piece look at the numbers as the owner sees them.
+++ Another hint
What does Fermat's theorem say about $m^{21}$, on division by $11$ and on division by $3$?
+++ Ours
One after the other the two powers give $m^{21}$. If $11$ does not divide $m$, then $m^{10}$ leaves $1$ on division by $11$, so $m^{21} = m^{10} \cdot m^{10} \cdot m$ leaves the same as $m$. If $11$ divides $m$, both leave $0$. In the same way $m^2$ leaves $1$ on division by $3$, if $3$ does not divide $m$, and so $m^{21} = (m^2)^{10} \cdot m$ leaves the same as $m$.

So $m^{21} - m$ is divisible by $3$ and by $11$, hence by $33$. What was needed is that $3 \cdot 7 = 21$ leaves $1$ on division by $2$ and by $10$.
:::

:::law The way back
Let $p$ and $q$ be different primes and $N = pq$. Let $e$ and $d$ be positive, and let $ed$ leave the remainder $1$ on division by $p - 1$ and on division by $q - 1$. Then $(m^e)^d$ leaves the same remainder as $m$ on division by $N$, for every whole number $m$.
:::

The proof is the one for $33$, with other letters. Ronald Rivest, Adi Shamir and Leonard Adleman published the method in 1978.

Whoever knows $p$ and $q$ finds $d$ quickly, with Euclid's algorithm. And whoever knows only $N$ and $e$? With $33$ one sees the primes. With six hundred digits nobody knows how to split $N$. So the primes are the key, and their product is the open padlock. One may show it to all the world.

How far have the splitters come? Several numbers were published as a challenge, products of two primes without a trace of their origin. The largest that has been split, as far as we know in December 2026, has $270$ digits.

## As hard as something else

Is this lock safe, then, if only nobody can split $N$? That is not known either. Perhaps there is a way to undo the third power that does not betray the primes. But for the *second* power one knows more.

:::try fourroots
On division by $91$ the squares of $1$, $27$, $64$ and $90$ all leave $1$. Find the greatest common divisor of $91$ with $27 - 1$, with $64 - 1$ and with $90 - 1$. What do two of the four roots know that the others do not?
+++ Ours
The common divisors are $13$, $7$ and $1$. We have $91 = 7 \cdot 13$. On division by $7$ the number $1$ has the roots $1$ and $-1$, and so it has on division by $13$. The number $27$ leaves $-1$ on division by $7$ and $1$ on division by $13$. For $64$ it is the other way round. These two are neither $1$ nor $-1$ on division by $91$, and in the comparison with $1$ they separate the two primes.
:::

:::try machine
Somebody has built a machine. One gives it a number that is a square on division by $N$, and it gives some root of it, always and at once. Here $N$ is the product of two different odd primes. Show that with this machine you can split $N$, in two trials on average.
+++ A hint
Choose the root yourself, by chance, and show the machine only the square.
+++ Another hint
The machine cannot know with which of the four roots you began.
+++ Ours
Choose $x$ by chance among the numbers from $1$ to $N - 1$. If it has a common divisor with $N$, that is one of the primes, and we are done. Otherwise give the machine the remainder of $x^2$. It answers with a root $y$.

The number $x^2$ has four roots. They are $x$ and $-x$, and two others, $z$ and $-z$, where $z$ agrees with $x$ on division by the one prime and with $-x$ on division by the other. You could have begun with any of the four, with the same chance, and the machine would have seen the same number. So with the chance $\frac12$ its answer $y$ is neither $x$ nor $-x$. Then $x - y$ is divisible by exactly one of the primes, and the greatest common divisor of $x - y$ and $N$ is this prime. If it is $x$ or $-x$, try again. A chance of $\frac12$ or more means two trials on average, at most.
:::

:::law As hard as splitting
Let $N$ be the product of two different odd primes. Whoever can take roots of squares on division by $N$ can split $N$, with about the same work.
:::

Michael Rabin found this about 1978. (A square has four roots, so the message must be written in such a way that one can recognise it among the four.) It is a strange kind of theorem. It does not say that anything is hard. It says that two things are *equally* hard. If one day somebody finds a quick way to read these messages, then on the same day it will be known how to split numbers.

## The listener who guesses

:::try guess
Ben has published $N$ and $e$. Anna is asked whether she will come, and she sends $m^e$, where $m$ is the word "yes" or the word "no", written as a number. How does the listener find out which one it was? Why can no public padlock of this kind help, if the same message is always locked in the same way?
+++ Ours
The listener does what everybody can do. They lock the word "yes" and the word "no" themselves, and compare with what Anna has sent. This is possible with every method in which the locked text depends only on the message and on what is public.

So chance has to come in again. Anna could add a long row of tosses to her word before she locks it. Then "yes" has so many locked forms that nobody can go through them.
:::

So the coin is needed even where the time of the listener is short. Whoever says the same thing twice in the same way has already told something: that it is the same.

## The lock turned round

The two powers can be taken in the other order as well. You raise a number to your *secret* power $7$ first, and give away the result. Then everybody can raise it to the power $3$, and finds the number.

:::try sign
What is this good for? And here is a danger. You have treated the numbers $4$ and $5$ in this way, on division by $33$, and given away the results. Show that everybody can now make the result for $20$, without knowing the $7$.
+++ Ours
Only you can make a number whose third power is a given text. So it is a signature. Everybody can test it, and nobody else can make it, unless they know the way back.

But the results for $4$ and $5$ are $4^7$ and $5^7$, and their product is $20^7$. So a signature can be made out of two others. In practice one therefore signs not the text itself but a short number that is calculated from it in a tangled way, so that products of texts do not lead to products of these numbers.
:::

# Nothing to take home
@ How can one be sure to have told nothing?

A net consists of points and of lines between them. Can its points be coloured with *three* colours so that the two ends of each line are different? For large nets nobody knows a quick way to find out. But if somebody has such a colouring, it is quickly checked.

I say that I have one. You do not believe me. I would like to convince you, and I do not want to help you find it.

:::piece net
:::

*I have coloured the points and laid a coin on each. Choose a line, and I lift the two coins at its ends. Then I cover all again.* Do it a few times. Then let somebody play who has no correct colouring, and see how long they get by.

:::try rename
Between two looks I change the names of the colours. I choose by chance one of the six ways to exchange the three colours, and colour anew. Why is that necessary? And what do you see in the end?
+++ A hint
What could you put together from many looks if the colours stayed as they are?
+++ Ours
If the colours stayed, you would know both ends of every line after some time, and so my whole colouring.

With the exchange you see two different colours each time, and nothing more. For if the ends of a line have, say, the colours $1$ and $2$, then the six exchanges bring them to the six pairs of different colours, each once. So each pair has the chance $\frac16$, whatever my colouring is, whichever line you choose, and whatever you have seen before.
:::

:::try caught
A net has $m$ lines, and there is no correct colouring. I play all the same. Show that I get through $t$ rounds with a chance of at most $\left(1 - \frac1m\right)^t$, if you choose the lines by chance. The net in the piece has $15$ lines. How likely is it that I get through a hundred rounds?
+++ Ours
When you choose, the coins already lie on the points, and what is under them is fixed. As there is no correct colouring, at least one line has two equal ends. You choose it with a chance of at least $\frac1m$. So I survive a round with a chance of at most $1 - \frac1m$, whatever happened before.

For $15$ lines and a hundred rounds this is $\left(\frac{14}{15}\right)^{100}$, about one in a thousand. After two hundred rounds it is one in a million.
:::

So you are convinced. What else do you know? You have a long list of lines and pairs of colours in your hand.

:::try film
Show that you could have written this list *alone*, at home, without me and without any colouring, and so that nobody can tell it from a true one.
+++ A hint
Choose the line first.
+++ Ours
Choose a line, in the same way as you did with me. Then choose two different colours for its ends by chance, each of the six pairs with the same chance. Write it down, and go on.

In the true conversation the pair had the same chance each time, whatever was seen before. So the list that you have made alone has exactly the same chances as the true one.
:::

That is the point. What you could have made yourself, I have not given to you. In 1985 Shafi Goldwasser, Silvio Micali and Charles Rackoff turned this thought into a definition.

:::law Nothing to take home
Suppose that you can produce alone, with your own coins and with little work, everything that you see in a conversation, with the same chances. Then the conversation has given you nothing that you did not have before, except the conviction that the other one speaks the truth.
:::

And where does the conviction come from, if the list is worthless? From the *order*. I had to cover the colours before you chose the line. In the list this can no longer be seen. If you show it to a friend, the friend will say that you may have written it yourself. You are convinced, and you cannot pass it on.

Now look back at the first page. The people in the square see a sheet full of noise. Each of them could have made such a sheet at home, with a coin. That is why it gave them nothing. *It was the same definition all the time.*

## To know an exponent

Coins on a table are not much use on the telephone. So let us do it with numbers. Let $p$ be a prime, $g$ a number, and let everybody know $y = g^x$. I say that I know $x$. I would like to prove it.

One round goes like this. I choose a number $r$ from $0$ to $p - 2$, all with the same chance, and send you $t = g^r$. You toss a coin.
- For heads you want to know $r$. You check that $g^r = t$.
- For tails you want to know $r + x$, as a remainder on division by $p - 1$. You check that $g^{r + x} = t \cdot y$.

(The exponents may be reduced by $p - 1$, since $g^{p-1} = 1$ by Fermat's theorem.)

:::try both
Show that somebody who does not know $x$ and cannot find it gets through $t$ rounds with a chance of about $\frac1{2^t}$ at most. Why may I never answer both questions for the same $r$?
+++ A hint
Suppose that they have a correct answer ready for heads and one for tails.
+++ Ours
Let $u$ be the answer for heads and $v$ the answer for tails. Then $g^u = t$ and $g^v = t \cdot y$, so $g^{v - u} = y$. So whoever has both answers ready knows an exponent for $y$. Somebody who cannot find one has at most one of the two, and is caught with the chance $\frac12$ in each round.

For the same reason I must not answer both. Then you would have my exponent.
:::

:::try alone
Now write a list of such rounds alone, without knowing $x$.
+++ A hint
Toss the coin first.
+++ Another hint
For tails, what must $t$ be so that your answer $v$ is right?
+++ Ours
Toss the coin. Then choose the answer by chance, a number $v$ from $0$ to $p - 2$. For heads write $t = g^v$. For tails write $t = \frac{g^v}y$. Then the test is right.

In the true round $r$ has every value with the same chance. For heads the answer is $r$. For tails it is $r + x$, and this also has every value with the same chance, because $r$ is a mask. And $t$ is then determined by the coin and the answer, by the test. So true rounds and invented ones have the same chances.
:::

There it is again, the mask from the beginning. The answer $r + x$ contains the secret, spoken aloud, and says nothing about it.

:::answer 2
A mask that somebody already has. A calculation that is quick in one direction only. A conversation that you could have made up. **How can a secret be kept while everybody listens?** What have these three in common, and what does each of them cost?
:::

:::read R:dev.nt.whole.splitting.no-number-to-divide | What does a prime split into if there is no number to divide it?
Here the splitting of numbers was a threat. There it is the beginning of a theory, and one splits what cannot be split.
:::

# Who is there?
@ What can no calculation give?

Anna and Ben stand far apart in the square, and shout. Between them stands Mallory. The square is so loud that all shouts have to be passed on, and Mallory passes them on.

:::try middle
How can Mallory read every message between the two, although they agree on a number by powers and do everything right?
+++ A hint
Mallory can choose exponents too.
+++ Ours
Mallory does not pass on $g^a$ and $g^b$, but shouts $g^c$ to both, with an exponent $c$ of their own. Then Anna has the number $g^{ac}$ and believes that Ben has it as well. Ben has $g^{bc}$. Mallory has both. Each message is unlocked, read, locked again with the other number, and passed on. Neither of the two notices anything.
:::

Is there a cleverer agreement against which this does not work? No. If all that Anna knows about Ben is that he is somebody who shouts back, then Mallory can do whatever Ben can do. Mallory needs no trick. *For Anna, Mallory is Ben.*

So something has to be known beforehand after all. But how little it has become! At the beginning one needed a sheet, as long as all that one would ever want to say, and it had to be kept secret. Now it is enough that Anna has once learned Ben's *public* number $N$ from somebody whom she trusts. He can sign with it, everything else can be agreed on aloud, and it does no harm if the whole world reads $N$ along with her. The secret between the two has turned into an address.

## All on one card

The sheets, the shares and the seven cards are safe against everybody and for ever. All the rest stands on the belief that some things take long. How firm is it?

:::try check
The listener has heard $g^a$ and $N$. Somebody whispers an exponent, or two factors. How long does it take to find out whether this is right? What would happen to all these methods if everything that can be *checked* quickly could also be *found* quickly?
+++ Ours
One power, or one multiplication, and it is checked. So both tasks belong to those whose solutions can be checked quickly. If all such solutions could be found quickly, the listener would find $a$, and also the primes. And it is the same with every other method that has not even a key in common to begin with: the listener looks for any tosses of Anna and Ben that fit the conversation, and whether they fit is quickly checked.

Whether finding is really harder than checking is the best known open question about calculating. So no method for strangers has a proof of its safety that does not rest on something unproved. Whoever had such a proof would have answered that question on the way.
:::

And not even that would be enough. It could be that finding is hard only in rare cases, and easy for the numbers that one usually meets. A lock needs a task that is hard nearly always, and of which one knows the solution oneself.

:::try period
Somebody can do only one thing: for a number $a$ without a common divisor with $N$ they find the least $r \ge 1$ for which $a^r$ leaves $1$ on division by $N$. Take $N = 91$ and $a = 2$. The answer is $r = 12$. Split $91$ with it.
+++ A hint
You have seen what a root of $1$ can do that is neither $1$ nor $-1$.
+++ Ours
$2^{12}$ is the square of $2^6 = 64$. So $64$ is a root of $1$ on division by $91$, and it is neither $1$ nor $-1 = 90$. The greatest common divisor of $64 - 1$ and $91$ is $7$.
:::

This is how a machine would do it that does not exist yet in the size that is needed. *On trust:* in 1994 Peter Shor showed that a computer which calculates with quantum states can find such periods quickly. It could split $N$, and find the exponent $a$ from $g^a$ as well. Both of our locks would open on the same day. For this reason one has begun to exchange the locks. In August 2024 the American standards office published the first three standards for methods against which no quick quantum method is known. Two of them use systems of equations with small errors in them. That these are hard is, once more, not proved.

## Careless owners

Sometimes the lock is good and the key lies under the mat.

:::try twins
Two people have published the numbers $8051$ and $10379$. Each is the product of two primes, and each alone would be hard to split if it were very long. But the two people have used the same machine for choosing primes. Split both.
+++ A hint
What have the two numbers in common?
+++ Ours
The greatest common divisor is found by Euclid's algorithm. $10379 - 8051 = 2328$, then $8051 - 3 \cdot 2328 = 1067$, then $2328 - 2 \cdot 1067 = 194$, then $1067 - 5 \cdot 194 = 97$, and $194 = 2 \cdot 97$. So $97$ divides both, and $8051 = 83 \cdot 97$, $10379 = 97 \cdot 107$. This takes a few steps even with a thousand digits.
:::

The mask that was used twice, the message that was locked twice in the same way, the $r$ that was asked for twice, and now a prime that was chosen twice. It is always the same mistake. *Chance protects only once.*

# Your turn
@ Who learns what?

In each of these problems write down first what each person sees. Then ask whether they could have made it alone.

## Four problems

:::try dinner
**Three at dinner.** Three friends have eaten together. The waiter says that the bill has been paid, and that the one who paid does not want to be named. Either one of the three has paid, or their employer. They respect it if one of them wants to stay unknown. But they would like to know whether it was the employer. They have a coin, a menu to hide it behind, and may speak aloud.
+++ A hint
Let each two of them toss a coin that the third does not see. So everybody sees two coins.
+++ Another hint
Everybody says whether the two coins that they see are equal or different. How many times can "different" be said, if all tell the truth?
+++ Ours
Each pair tosses a coin that only the two of them see. Then each says aloud whether their two coins are equal or different. But the one who has paid says the opposite.

If all tell the truth, "different" is said an even number of times: go round the three coins, and count how often one passes from heads to tails or back. If one lies, it is an odd number. So all know whether one of them has paid.

Suppose that Anna has not paid, and that one of the other two has. She sees two coins, but not the one between Ben and Clara. If this one had fallen on the other side, and Clara had paid and not Ben, then both would have said just the same. The coin falls on both sides with the same chance. So what Anna hears is equally likely in both cases, and she does not learn who it was. (David Chaum published this in 1988. The coin between the two is a mask that they have in common.)
:::

:::try locks
**Eleven scientists.** Eleven scientists keep their papers in a cabinet with many locks. Any six of them shall be able to open it, and no five. There are only ordinary locks and keys, and as many copies of each key as one likes. What is the smallest number of locks, and how many keys must each scientist carry?
+++ A hint
Look at a group of five. There must be a lock that they cannot open. Who can?
+++ Another hint
Can two different groups of five fail at the same lock?
+++ Ours
For each group of five there is a lock that none of them can open. Everybody else must have the key to it, because together with any sixth person the five open everything. Two different groups of five have at least six people together. These can open every lock. So the two groups do not fail at the same lock. So there are at least as many locks as groups of five, and that is $\binom{11}5 = 462$.

And each scientist has the key for the lock of each group of five to which they do not belong. These are $\binom{10}5 = 252$ keys, at least. If one has exactly one lock for each group of five, and gives the key to the other six, it works. For any six people contain somebody outside each group of five.

The same works without a cabinet. For each group of five make a mask, so that all $462$ masks together have the secret number as their sum, and give each mask to the six people outside the group. Six people have all masks. Five people lack one, and learn nothing. This is possible for *every* rule in which a larger group can do at least what a smaller one can.

The problem is from a book by C. L. Liu of 1968, and Shamir's paper begins with it. For his method, one number for each of the eleven is enough.
:::

:::piece shy
:::

:::try shy
**A shy question.** Two people would like to know whether *both* of them want to see each other again. If one says yes and the other does not, the first should not have to hear it said, and the other should not learn of the yes. On the table are five cards with equal backs, three hearts and two clubs. Can five cards do it?
+++ A hint
Each gets a heart and a club, and lays both face down, in an order that means yes or no. The third heart lies between them, face down too. *In the piece try all four cases.*
+++ Another hint
Think of the five cards as lying in a circle. In which case are the two clubs neighbours?
+++ Ours
One heart lies face down in the middle. The person on the left lays club, heart for yes, and heart, club for no. The person on the right lays heart, club for yes, and club, heart for no. So a yes brings the heart next to the middle.

In the circle of the five cards, two times yes gives $\clubsuit\heartsuit\heartsuit\heartsuit\clubsuit$, and the two clubs are neighbours, for the last card is a neighbour of the first. The other three cases are $\clubsuit\heartsuit\heartsuit\clubsuit\heartsuit$, $\heartsuit\clubsuit\heartsuit\heartsuit\clubsuit$ and $\heartsuit\clubsuit\heartsuit\clubsuit\heartsuit$. In each of them exactly one heart lies between the clubs on one side, and two on the other. So these three rows are the *same circle*, only turned.

Now the cards are cut, face down, several times, until nobody knows how far the circle has been turned. All five turns have the same chance. Then they are opened. If the clubs are neighbours, both have said yes. If not, one sees a circle that comes with the same chances in all three other cases. Whoever has said no learns nothing about the other. Whoever has said yes knows that the other has said no, and that follows from the result itself. (Bert den Boer invented this in 1989.)
:::

:::try liar
**One of them lies.** Three of five people are needed for a secret modulo $11$, by Shamir's method. All five come, and they say that their shares are $8, 3, 5, 10, 0$, for the places $1$ to $5$. One of them lies. Who is it, and what is the secret? Show that one liar among five can always be found.
+++ A hint
The four honest shares lie on one parabola. Can there be another parabola that goes through four of the five values?
+++ Another hint
Try to leave out one person at a time. Three of the remaining values determine a parabola, and the fourth tests it.
+++ Ours
Suppose that two parabolas each go through at least four of the five values. Then they agree at three places or more, since each misses at most one. So they are the same. So if we find *one* parabola through four of the values, it is the true one.

If one leaves out person $3$, it works: $f(x) = 4 + 3x + x^2$ has the values $8, 14, 32, 44$ at $1, 2, 4, 5$, and these leave $8, 3, 10, 0$. So the secret is $4$. At $3$ the value would be $22$, which leaves $0$, and not $5$. Person $3$ has lied.

Three people would have been enough for an honest round. The two others were needed to find the liar. In the same way each further liar costs two more people.
:::

## Still open

**Is anything hard?** For no single one of the methods for strangers is there a proof that breaking it takes long. From such a proof it would follow that finding is harder than checking, and so it would settle a question for which a prize of a million dollars has been offered. Even whether undoing the third power is as hard as splitting $N$ is unknown.

**The price of a rule.** For "any three of five" each share is as long as the secret. But one may want other rules: the director with one engineer, or any four engineers, but never the two from the same office. The eleven scientists have shown a way for every such rule, but with very many masks. *On trust:* even in the best methods known that work for all rules the length of the shares grows exponentially with the number of people. What has been proved is only that for some rules with $n$ people a share must be longer than the secret by a factor of about $\frac n{\log n}$. Between the two there is an enormous gap, and nobody knows where the truth lies.

:::answer 3
**How can a secret be kept while everybody listens?** Answer for the last time. A good answer says what the listener hears, what they learn, and what must have happened before.
:::

:::ours
**Our answer.** Not by hiding it. All is said aloud. But what is said has the same chances whatever the secret is, so it could just as well have been made with a coin by the listener. Then it gives them nothing.

For this something is needed that the listener does not have. It may be a mask from an earlier meeting, and then it must be as long as the secret, and may be used only once. It may be shares in several hands, and it may even be a deal of cards, in which each hand knows something of the other. This is safe for ever, by a theorem.

Two people who have nothing in common cannot do it in this sense. What they find in a conversation is determined by the conversation. But to determine is not to find. If a calculation is quick in one direction and takes very long in the other, they can make the common mask in front of everybody, or publish a lock to which only one of them knows the key. That is safe only as long as nobody knows a quick way back, and no proof protects them from the day on which somebody does.

And in none of these ways does one learn who is standing on the other side. That must be known already.
:::

:::found
- Two sheets of noise with a picture that is in neither of them
- Why a mask must be as long as the message, and why it serves only once
- Shares of which any three say all and any two say nothing, and how to calculate with them
- How seven cards and a small geometry give two strangers a secret
- That two people with nothing in common can agree on nothing that is safe for ever
- Agreement by powers, and what it takes to undo a power
- A lock that everybody can close, and one that is as hard to open as it is to split a number
- How to convince somebody and give them nothing to take home
- Why nobody can recognise a stranger by calculating
:::
