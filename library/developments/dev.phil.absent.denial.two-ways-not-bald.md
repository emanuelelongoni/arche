---
id: dev.phil.absent.denial.two-ways-not-bald
title: Is it false that the king of France is bald?
status: draft
commission: the reading "false" of the inquiry "absent" in docs/proposals/levels (tree philosophy), a first sample outside mathematics; see docs/proposals/philosophy/README.md
checks: dev.phil.absent.denial.two-ways-not-bald/checks/
mathematics: dev.phil.absent.denial.two-ways-not-bald/mathematics.yaml
assumes: []
---

France has no king. Here are two sentences.

> *The present king of France is bald.*
>
> *The present king of France is not bald.*

Ask of each: is it true, is it false, or is it neither? Do not look for the clever answer. Take the one that comes first.

:::write guess line
Write down two answers, one for each sentence.
:::

Whatever you wrote, keep it. This page follows one answer to the end, the one that Bertrand Russell gave in 1905. It begins with a joke of his, it finds that the second sentence was two sentences, and it ends with what the answer costs.

## The wig

It is usually counted as a law of logic that of a sentence and its denial one is true. So it seems that one of our two sentences must be true. Which one? [Russell puts it like this][^wig]:

> "Yet if we enumerated the things that are bald, and then the things that are not bald, we should not find the present King of France in either list. Hegelians, who love a synthesis, will probably conclude that he wears a wig."

[^wig]: *Read.* Russell, "On Denoting", *Mind* 14 (1905), pages 479 to 493, [open here](https://en.wikisource.org/wiki/On_Denoting). It is the second of three puzzles. *Read* at the head of a note means that the source itself was opened, and that the words between the quotation marks are its own.

Go through the first list, of everything that is bald. He is not there, so the first sentence does not seem to be true. Go through the second list, of everything else. He is not there either, so the second does not seem to be true. And yet one of them should be.

:::pause
Something in this argument has to go. What would you give up? The law? The lists? Or something that nobody has said aloud?
+++
All three have been tried. We shall meet Frege and Strawson, for whom some sentences are neither true nor false. We shall meet Meinong, who lets us speak truly of the king as an object, though he does not exist. Whether that settles on which list to put him is a further question. Russell gave up something that was not said aloud: that the second sentence is *the* denial of the first.
:::

To see what he means, listen to another king. In *Through the Looking-Glass* Alice is asked to look along the road for two messengers.

> "I see nobody on the road," said Alice.
>
> "I only wish *I* had such eyes," the King remarked in a fretful tone. "To be able to see Nobody! And at that distance, too!"

[The King's mistake][^nobody] is about grammar. "I see nobody" is built like "I see Alice". So he takes "nobody" for the name of someone. But the sentence does not report that somebody was seen. It denies that anybody was. We are never fooled by "nobody". Russell's claim is that we are fooled by "the".

[^nobody]: *Read.* Lewis Carroll, *Through the Looking-Glass* (1871), chapter 7, [open here](https://www.gutenberg.org/ebooks/12). Later the King concludes that "Nobody walks slower" than the messenger. That Carroll's joke fits Russell's point is our comparison. It is not made in "On Denoting".

## Three claims in one small word

What does somebody claim who says "the king of France is bald"? Russell's answer is that they claim three things at once. There is a king of France. There is no other. And he is bald. No part of this is *about* a certain man, just as "nobody" is not about anybody. [In his words][^oneonly], "*C* has property phi", where *C* is "the term having the property *F*", means

> "one and only one term has the property *F*, and that one has the property phi".

[^oneonly]: *Read.* "On Denoting", towards the end. "Term" is his word for a thing of any kind, and what is called "phi" here will be $G$ for us. His main explanation uses "always true" and "not always false", his words for "for every" and "there is". He calls the short form less strict, but easier to follow.

:::atom logic.descriptions.the | The F is G
Let $M$ be a set, possibly empty, and let $F$ and $G$ be properties that each element of $M$ has or does not have.

*Exactly one element is $F$* if there is an $x \in M$ with $F(x)$ such that every $y \in M$ with $F(y)$ is equal to $x$.

*The $F$ is $G$*, in Russell's reading, is the sentence
$$\begin{aligned} \exists x \, \bigl( \, & F(x) \land {} \\ & \forall y \, (F(y) \to y = x) \land {} \\ & G(x) \, \bigr) . \end{aligned}$$

It says three things: at least one element is $F$, at most one is, and one that is $F$ is also $G$.
:::

Here let $M$ be a set that contains all people, $F$ says "is now king of France", and $G$ says "is bald". So the first of our two sentences, read in this way, has a simple answer. It claims among other things that there is a king. There is none. **It is false.**

[Russell counted this as a gain][^gain]. If the words "the king of France" had to stand for somebody, the sentence would have to be nonsense, he thought, since there is nobody for whom they could stand. Now it says something about the world, and the world is not like that.

[^gain]: *Read.* "Thus e.g. every proposition of the form '*C*(the present King of France)' is false. This is a great advantage to the present theory." Here *C* is a property that is said of the king, and not a phrase as before. Later in the article he limits this "every" to the sentences in which the phrase belongs to the whole sentence, and not only to a part of it, for example one that is denied. The next section is about that.

The second claim, that there is no other, is the one that is easily forgotten. Among the whole numbers $\dots, -2, -1, 0, 1, 2, \dots$ "the solution of $x \cdot x = 1$ is odd" is false in this reading. Both solutions are odd, but there are two.

::drills three

## Where the "not" goes

Now the second sentence, *the present king of France is not bald*. Here are three claims, and "not" can go to the last one, or to all of them together.

- **The narrow denial.** Exactly one person is king of France, and *that person is not bald*.
- **The wide denial.** *It is not so* that exactly one person is king of France and that this person is bald.

[In signs][^signs] the first is $\exists x \, (\dots \land \neg G(x))$ and the second is $\neg \exists x \, (\dots \land G(x))$. English has the same words for both.

[^signs]: ![scopes]
  How far does "not" reach? In the narrow denial it reaches the last claim only, and in the wide one all three.

There are only a few kinds of worlds that matter. Let us look at [four of them][^worlds]: a France without a king, with one bald king, with one king who is not bald, and with two kings who are both bald.

[^worlds]: ![worlds]
  Four worlds. Ours is the first.

:::pause
Take the four worlds in turn. In which is "the king is bald" true? In which is the narrow denial true, and in which the wide one?
+++
| World | is bald | narrow denial | wide denial |
|:--|:-:|:-:|:-:|
| no king | false | false | **true** |
| one, bald | **true** | false | false |
| one, not bald | false | **true** | **true** |
| two, both bald | false | false | **true** |

In the last world everybody who is king is bald. Still "the king is bald" is false, because it claims that there is only one.
:::

On this account the wig is gone. The law asks for a sentence and *its denial*, and for Russell this is the wide one. In each world exactly one of the two is true. The narrow denial is another claim. In our world it is false, just as the first sentence is, and no law is broken. For Russell, what went wrong was a step that sounds like the law:

:::atom logic.descriptions.false-middle | Is one of the two true?
Let $F$ and $G$ be properties of the elements of a set. Then one of the following two sentences is true: exactly one element is $F$ and it is $G$, or exactly one element is $F$ and it is not $G$.
:::

Everything *there is* is bald or not bald. But "the king of France" does not hand us a thing that there is. In Russell's reading the claim is refuted by our own world, and also by "the whole number whose square is $-1$".

[This is Russell's own solution][^solution]: "the King of France is not bald" is false in one reading, and it is true in the other. "Thus we escape the conclusion that the King of France has a wig."

[^solution]: *Read.* His terms are *primary* for the reading in which the denial is narrow and *secondary* for the one in which it is wide. For him the phrase occurs in the one case in the whole sentence, and in the other only in the part that is denied.

How much do the two denials differ? The table suggests an answer, and it is right in general.

:::atom logic.descriptions.denials | When the two denials agree
Let $F$ and $G$ be properties of the elements of a set. Write $S$ for "the $F$ is $G$", $N$ for its narrow denial and $W$ for its wide denial.

(a) $S$ and $N$ are not both true, and if $N$ is true, then $W$ is true.

(b) Exactly one of $S$ and $W$ is true.

(c) If it is not so that exactly one element is $F$, then $S$ and $N$ are both false and $W$ is true, whatever $G$ is.

(d) $N$ and $W$ have the same truth value if and only if exactly one element is $F$. The same condition is necessary and sufficient for one of $S$ and $N$ to be true.
:::

As long as there is one king and no other, nobody has to ask which denial was meant. Perhaps that is why we hardly ever notice that there are two. The question comes up just when the description fails.

:::write denials proof | Prove it
Prove the four statements.
+++ hint
Separate two cases: exactly one element is $F$, or this is not so.
+++ hint
If $x$ is the only element that is $F$, what do $S$ and $N$ say about $x$?
+++
$S$ says that exactly one element is $F$ and that this one is $G$. $N$ says that exactly one element is $F$ and that this one is not $G$.

*Not exactly one element is $F$.* Then $S$ and $N$ claim something false, and both are false. $W$ is the denial of $S$, so it is true. This is (c).

*Exactly one element $x$ is $F$.* Then $S$ says that $x$ is $G$, and $N$ says that $x$ is not $G$. Exactly one of these is true. So $N$ is true exactly if $S$ is false, and this means exactly if $W$ is true.

(b) holds because $W$ is the denial of $S$. In both cases $S$ and $N$ are not both true, and where $N$ is true, $W$ is true, which is (a). In the second case $N$ and $W$ agree, and one of $S$ and $N$ is true. In the first case $N$ and $W$ differ, and neither $S$ nor $N$ is true. This is (d).
:::

::drills denials

## The size of a yacht

The place of "not" is one example of something more common. A phrase with "the" can belong to a part of the sentence, or to the whole. [Russell tells of a guest][^yacht] who says to the owner of a yacht: "I thought your yacht was larger than it is." The owner replies: "No, my yacht is not larger than it is."

[^yacht]: *Read.* "On Denoting". Russell says that he has "heard of a touchy owner of a yacht". The guest's meaning in his words: "The size that I thought your yacht was is greater than the size your yacht is".

:::pause
What did the guest mean, and what does the owner pretend to have heard? Say both with "the size of the yacht", and look where it stands: inside the thought, or outside of it.
+++
Suppose that the guest had a particular size in mind. Then two sizes are compared. There is the size of the yacht, and there is the size that the guest expected, and the second is larger. The real size stands *outside* the thought: *there is a size, the real one, and the size that the guest expected is larger than that*.

The owner puts it *inside*: *the guest thought that the size of the yacht is larger than the size of the yacht*. On this reading the guest would have taken a size to be larger than itself.
:::

It works with time as well. "The president has always been a woman" can speak of the woman who is president now, or of whoever was president at each time. Whoever writes a proof or a law should know which they mean, and signs make them choose. Russell adds, about language, that this ambiguity ["is hard to avoid"][^avoid].

[^avoid]: *Read.* "The ambiguity as between primary and secondary occurrences is hard to avoid in language; but it does no harm if we are on our guard against it. In symbolic logic it is of course easily avoided."

::drills scope

## Whom he was arguing with

Two others had given answers, and Russell's article argues against both. Alexius Meinong held that we can speak truly of what does not exist. [He writes][^meinong]:

> "Not only is the much-cited golden mountain made of gold, but the round quadrilateral too is as surely round as it is four-sided."

[^meinong]: *Read, and translated here.* Meinong, "Über Gegenstandstheorie", in *Untersuchungen zur Gegenstandstheorie und Psychologie* (1904), page 8, [open here](https://archive.org/details/untersuchungenzu00mein). "Nicht nur der vielberufene goldene Berg ist von Gold, sondern auch das runde Viereck ist so gewiß rund als es viereckig ist." In English one usually says "the round square", as Russell does. Meinong's word *Viereck* means any figure with four corners.

The mountain and the quadrilateral are objects for him, though they do not exist, and Russell reports that the king of France is one too. He objects that such objects "are apt to infringe the law of contradiction", for what is square is not round, so the round square would be round and also not round, and he calls this "intolerable". In his own reading "the round square is round" is simply false.

[Meinong answered in 1907][^reply]. He admits the consequence and does not find it intolerable. The law of contradiction, he says, "has after all been applied by nobody to anything but the real and the possible". So nothing changes for what is real or possible. Whether the law holds for the impossible too would have to be examined separately. And whoever admits a round quadrilateral, he says, must not hesitate at something that is round and not round.

[^reply]: *Read, and translated here.* For the objection he cites a review that Russell wrote in 1905. Meinong, *Über die Stellung der Gegenstandstheorie im System der Wissenschaften* (1907), page 16, [open here](https://archive.org/details/berdiestellungd00meingoog). "Natürlich kann ich dieser Konsequenz in keiner Weise ausweichen", and "der Satz des Widerspruches ist ja von niemandem auf anderes als auf Wirkliches und Mögliches bezogen worden".

The other was Gottlob Frege. Of sentences in our everyday language [he said something else][^frege], and it is the rival of Russell's answer. For him such a phrase is a name. Whoever does not accept that a name stands for something can neither say of the thing named that it is so, nor that it is not so. So the sentence is neither true nor false. It still has a sense, he says: we understand it. For his symbolic language he preferred an agreement. There such a phrase gets an object also where nothing fits. Russell grants that this need not lead to an error in logic. [He calls it "plainly artificial"][^artificial]. Some programs that check proofs do it today, and it deserves a page of its own.

[^frege]: *Read, and translated here.* Frege, "Über Sinn und Bedeutung" (1892), pages 32 and 33, on the sentence that Odysseus was set ashore at Ithaca while sound asleep, [open here](https://archive.org/details/frege_sinn_und_bedeutung). "Wer eine Bedeutung nicht anerkennt, der kann ihr ein Prädikat weder zu- noch absprechen." The agreement for the symbolic language is in his [*Grundgesetze der Arithmetik*](https://archive.org/details/bub_gb_LZ5tAAAAMAAJ), volume I (1893), section 11.

[^artificial]: *Read.* "But this procedure, though it may not lead to actual logical error, is plainly artificial, and does not give an exact analysis of the matter." Russell reports there which objects Frege chose.

What did Russell's answer buy? He needs no objects that do not exist, he keeps both laws, that of a sentence and its denial one is true, and that they are not both true, and nothing is settled by agreement. He paid with the grammar. In "the king of France is bald" the words "the king of France" look like the subject. In his account of 1905 they are no unit at all, and when the sentence is taken apart, nothing is left that corresponds to them. [One can keep his three claims][^neale] without paying this. One treats "the king" as a phrase like "every king" or "no king", which nobody takes for a name either.

[^neale]: *Read through* the article "Descriptions" in the *Stanford Encyclopedia of Philosophy*, [section 3.1](https://plato.stanford.edu/entries/descriptions/#MetMotForRusTheDes), which writes "the $F$" as one unit, in a notation taken from Stephen Neale's book *Descriptions* (1990). That this saves the grammar, and the comparison with "every king", are our explanation.

## What it costs

*The table is covered with books.* You have said it, or something like it, and it was true. But in Russell's reading it claims that there is exactly one table. There are very many. So it would be false, and with it a great many ordinary sentences with "the".

[This objection][^books] was first raised by Peter Strawson, in 1950, and it is still discussed.

- *One reply* fills in what was left unsaid. We mean the table *over there*. Those who object ask which words exactly, and whether the speaker must have them in mind.
- *Another reply* says that we speak only of the things around us. In our terms, $M$ is not everything there is, and the situation tells how large it is. And this happens with other words too. "Everyone came to the party" does not mean everyone in the world. So the trouble would not be a trouble with "the". There are sentences in which $M$ would have to change on the way: "I put the book on the book." With one $M$ for the whole sentence, both phrases would speak of the same single book. Some who give this reply accept that. Their critics ask what would show that it really happens.

[^books]: *Read through* the article "Descriptions" by Peter Ludlow in the *Stanford Encyclopedia of Philosophy*, [section 5.3](https://plato.stanford.edu/entries/descriptions/#ArgInc), which names Strawson (1950) for the objection, and Jason Stanley and Zoltán Gendler Szabó (2000) for the second reply. The table, the party and the two books are its examples. Strawson's own article was not opened for this page. *Read through* means just that.

[Russell had seen a part of it][^strict]. "Now *the*, when it is strictly used, involves uniqueness," he says, and he adds that we do speak of "the son of So-and-so" when there are several sons, but that "a son" would be more correct. Is this a description of English, or a correction? It is a fair question to put to the whole theory.

[^strict]: *Read.* "On Denoting", where phrases with "the" are first explained. The example there is "the father of Charles II was executed".

Strawson had a second doubt, and it goes to the heart. Russell says of "the King of France is bald" that ["it is plainly false"][^plainly]. Look at what you wrote at the beginning.

[^plainly]: *Read.* The whole sentence: "Hence one would suppose that 'the King of France is bald' ought to be nonsense; but it is not nonsense, since it is plainly false."

:::recall guess

:::pause
If you wrote "false" and "false", or "false" and "true": which denial did you hear in the second sentence? If you wrote "neither": what would you say to Russell?
+++
"False" and "false" fits the narrow denial, and "false" and "true" the wide one. Russell's reading has room for both.

"Neither" is not on his list. You are in the company of Frege, and of Strawson, who defended an answer of this kind in 1950. [Russell replied in 1957][^shifty] with a story: in some country nobody may hold a public office who thinks it false that the Ruler of the Universe is wise. An atheist who took advantage of Strawson's doctrine, and said that they did not think it *false*, would be "regarded as a somewhat shifty character". Is that a good reply? And what do people answer when they may choose between FALSE, CAN'T SAY and TRUE? [Another page](/read/dev.phil.absent.gap.thirty-three-people) reports an experiment, and asks what such answers can tell us.

[^shifty]: *Read through* the same article, [section 5.1](https://plato.stanford.edu/entries/descriptions/#ChaRusTruCon), which quotes the passage. It says of Strawson that he wavered between two views: that the sentence has no truth value, and that it does not even express a definite statement.
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Words that stand where a name could stand need not name anything. "Nobody" is the clear case. That "the" is another one is Russell's claim.
- In his reading "the $F$ is $G$" says: there is one, there is no other, and it is $G$. If one of the three fails, the whole is false.
- "Not" can reach the last claim or all three. The two denials agree exactly if there is one $F$ and no other.
- If two sentences look like opposites and are both false, neither is the denial of the other. Look for a claim that both of them make and that fails.
- An answer in philosophy has a price. Here the bill has to do with all the tables that are covered with books, and, in the form of 1905, with grammar.
:::

## Problems

:::write root proof | The solution is not positive
Let $a$ be a real number. Consider the sentence *the real solution of $x^2 = a$ is positive*, its narrow denial and its wide denial. For which $a$ is each of the three true?
+++ hint
How many real solutions are there? It depends on whether $a$ is negative, zero or positive.
+++
For $a < 0$ there is no real solution, and for $a > 0$ there are two, $\sqrt a$ and $-\sqrt a$. In both cases it is not so that exactly one real number is a solution. So the sentence and its narrow denial are false, and the wide denial is true.

For $a = 0$ there is exactly one solution, $0$, and it is not positive. So the sentence is false, and both denials are true.

Together: the sentence is true for no $a$, the narrow denial only for $a = 0$, and the wide denial for all $a$. If somebody writes "the solution of $x^2 = a$ is not positive", ask what they want to claim.
:::

:::write itself proof | The king of France is the king of France
"The $F$ is $F$" sounds as if nothing could be safer.

1. For which properties $F$ is it true in Russell's reading?
2. "The king of France is the king of France" has the description twice. Read it as: exactly one is king, exactly one is king, and the two are the same. Is it true in our world? Is it true in the world with two kings?
3. Would Meinong agree?
+++ hint
Put $F$ in the place of $G$. Which of the three claims has now nothing left to say?
+++
1. The sentence says that exactly one element is $F$, and that this one is $F$. The last claim follows from the first. So it is true exactly if one element and no other is $F$.

2. It is false in both. Each of the two descriptions requires that there is exactly one king. If there is exactly one, both pick out that same person, and the sentence is true. So "the $F$ is the $F$" is true for the same $F$ as "the $F$ is $F$", though it says something else: it is about sameness, and not about a property. For our world Russell says so himself. In a book of 1919 he writes that "it is false that the present King of France is the present King of France, or that the round square is the round square" ([*Introduction to Mathematical Philosophy*](https://archive.org/details/introductiontoma00russ), chapter 16).

3. Probably not. In 1904 he says that the round quadrilateral is round and that it is four-sided. If one goes on in the same way, the king of France is king of France. He does not say this about the king in the passage quoted. And it is an answer about "the $F$ is $F$" only. That an object has the properties in its description does not yet say when "the $F$ is the $F$" is true, and the passage does not tell us. What would you find worse: to deny that the round square is round, or to say that something is round and not round?
:::

:::write exist proof | He does not exist
Would you call "the present king of France does not exist" true? The sentence is also built with "the".

1. Read it as a denial of "the present king of France exists". Write down the narrow and the wide denial, with "exists" in the place of "is bald". Let $M$ be a set of existing things that contains all people.
2. Which of the two is true in our world? Is there any world in which the other one is true?
3. Which of the two do people mean?
+++ hint
Which elements of $M$ have the property "exists"?
+++
1. Narrow: exactly one existing thing is king of France, and it does not exist. Wide: it is not so that exactly one existing thing is king of France and that it exists.

2. The wide one is true in our world, since there is no king. The narrow one is true in no world, because every element of $M$ exists. It contradicts itself.

3. The wide one, if they mean something true. This is one of the reasons that are given for Russell's theory. It is said to explain how we can deny that something exists without first having to have it. (The wide denial says a little less than "there is no king". It would be true with two kings as well.) The two readings of this sentence are discussed in the article ["Descriptions"](https://plato.stanford.edu/entries/descriptions/#MetMotForRusTheDes) of the *Stanford Encyclopedia*. For Meinong the narrow reading would not be a contradiction. He would let $M$ contain objects that do not exist.
:::
