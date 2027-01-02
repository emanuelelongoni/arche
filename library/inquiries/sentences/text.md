title: The next note is false
question: What is a sentence, and when is it true?
design: sentences
needs: the words "and", "or", "not", "if"; finite and infinite sets; proofs by contradiction and by induction
colour: #14566b
form: chapters

# Five notes
@ Can the truth of one sentence depend on another one?

Five notes lie in a ring on a table. On each of them is written one of two things: "The next note is false", or "The next note is true". Nothing else is written there. Nobody talks about the weather, or about numbers.

Which of the notes are true?

:::piece ring
:::

*Press a note to call it true or false.* With the words below you change what is written on it. A note complains if what you call it does not agree with what it says.

Let us be exact. A note is *right about its neighbour* if it says "true" and the next one is true, or if it says "false" and the next one is false. We look for a way of calling the notes true and false such that each note is called true exactly if it is right about its neighbour. Call this a *fit*.

Begin with one note. Its next note is itself. If it says "the next note is false", it says of itself that it is false. Should it be called true? Then it is false. Should it be called false? Then it is right, and true. There is no fit. This is the liar, and it is more than two thousand years old. If the one note says "the next note is true", both ways fit. Nothing forbids to call it true, and nothing demands it.

:::try tworing
Take two notes. Try the four things that can be written on them. How many fits are there in each case?
+++ Ours
Both say "false": two fits, one true and the other false, or the other way round. Both say "true": two fits, both true or both false. One says "true" and the other "false": none. Call the one that says "the next note is true" $A$. Then $A$ and $B$ have to be called the same, by what $A$ says. And $B$ says that $A$ is false, so they have to be called differently.
:::

The last pair is an old joke. On the front of a card is written that the sentence on the back is true, and on the back that the sentence on the front is false. It is called after Philip Jourdain. Neither sentence speaks about itself, and both are in order as sentences. Only together they are impossible.

:::law Rings of notes
Let $n$ notes lie in a ring, and let each of them say of the next one that it is true, or that it is false. If the number of notes that say "false" is even, there are exactly two fits, and in them each note is called differently. If it is odd, there is no fit.
:::

*Proof.* Choose what to call the first note. Then what it says decides what the second must be called, this decides the third, and so on. A note that says "true" passes on what it is called, and a note that says "false" passes on the opposite. After one round one comes back to the first note, and everything has been turned round as often as there are notes that say "false". If this number is even, one comes back to what one began with, and there is a fit. So each of the two beginnings gives one. If it is odd, one comes back to the opposite, and neither beginning gives a fit. $\square$

So with three notes that all say "false" it cannot be done, and with four it can, in two ways. It does not matter who says it, or how long the ring is. Only *even* or *odd* counts.

:::try sense
Somebody says: "These notes have no meaning. A sentence has to be about something, and in the end they are about nothing." Take seven notes in a ring, all of which say "false". Change one of them to "two times two is four". What happens to the others?
+++ Ours
This one note is true, whatever lies round it. The note before it says that it is false, so that one is false. The one before that is true, and so on, back round the ring. All seven are decided, and there is exactly one fit. The words on the other six are the same as before. So whether a sentence can be true or false is not written in the sentence.
:::

This is what makes the question "when is it true?" difficult. We are used to looking at a sentence, and then at the world. But a part of the world are the other sentences.

:::answer 0
**What is a sentence, and when is it true?** Give a first answer, however rough.
:::

# One kind of note is enough
@ What can one say with "these are false"?

To get further we make it simpler and richer at the same time. From now on every note has a *list* of notes on it, and it always says the same:

> All notes on my list are false.

The list may be empty. Then the note is true, as there is nothing on the list that could be true. One can take it for a note like "two times two is four". A list may contain one note, or many, and the note itself. A fit is as before: each note is called true exactly if all notes on its list are called false.

So a collection of notes is a drawing with arrows: from every note an arrow goes to each note on its list. In a fit, a true note has only arrows to false ones, and a false note has at least one arrow to a true one.

:::try words
You have some notes $a$, $b$, … Write new ones that are true exactly if 1. $a$ is false, 2. $a$ is true, 3. $a$ and $b$ are both true, 4. at least one of $a$ and $b$ is true. You may use more than one new note.
+++ A hint
First write a note that says the opposite of $a$. Then another one about this one.
+++ Ours
1. A note $n$ with the list $a$.
2. A note with the list $n$.
3. Notes $n$ and $m$ that say the opposite of $a$ and $b$, and a note with the list $n, m$. It is true exactly if both $n$ and $m$ are false.
4. A note $k$ with the list $a, b$ is true exactly if none of them is true. So a note with the list $k$ does it.
:::

So "and", "or" and "not" are there already, and with them everything that can be built from them.

:::read R:dev.logic.sentences.values.four-cards | What do "and", "or", "if" and "not" mean?
There one finds how every table of true and false can be written with few words, and that one single word would be enough.
:::

But notes can do something that an ordinary sentence cannot. They can *demand*.

:::try force
Let $a$ be a note in some collection. Add one new note $L$, which has itself and $a$ on its list: "I am false, and $a$ is false." What does this do to $a$?
+++ A hint
Go through the two cases for $a$.
+++ Ours
If $a$ is called true, then $L$ is wrong, since $a$ is on its list. So $L$ is called false, and all is well. If $a$ is called false, then $L$ says in effect only that $L$ itself is false, and there is no fit. So a fit of the larger collection is the same as a fit of the smaller one in which $a$ is true.
:::

So a liar is good for something. One can tie it to a note, like a guard dog, and it makes every fit impossible in which this note is false.

And one can write a *question*. Two notes $p$ and $q$, each with only the other one on its list, have exactly two fits: one of them is true, and the notes do not care which.

:::law Notes can ask every riddle
Let a riddle be given by finitely many letters, which may be true or false, and by a condition on them made with "and", "or" and "not". Then there is a finite collection of notes whose fits correspond exactly, one to one, to the solutions of the riddle.
:::

*Proof.* For each letter take a pair $p, q$ with each the only one on the list of the other. So any choice for the letters is possible, and $p$ stands for the letter. Build up the condition step by step with the notes for "and", "or" and "not". Each new note has on its list only notes that were there before, so for each choice of the letters there is exactly one way to call it. At the end there is a note $a$ that is true exactly if the condition holds. Tie a liar to it. $\square$

A puzzle with numbers in squares, a timetable, a map that is to be coloured with three colours: all of these are such riddles. So they can be laid out as notes that do nothing but call each other false. And to find out whether a collection of notes has a fit is as hard as to solve any of these. There is [a theorem](A:logic.complexity.three-sat) which says that of each riddle whose solutions are easily checked, whatever it is about.

:::piece notes
:::

*Five collections. Call each note true or false, until none complains.* In two of them it cannot be done. In which?

# When must it go well?
@ Which notes never get into trouble?

The liar is a ring of length one. Three notes that call the next one false are a ring of length three. In the drawing with arrows we walk from a note to one on its list, from there to one on its list, and so on. If such a walk comes back to its beginning, we have a *ring*. What if there is none?

Take piles of matches, and a game for two. One takes away one, two or three matches from a pile, in turn, and whoever takes the last one wins. On a slip of paper beside the pile with $n$ matches write:

> All the piles that one can leave from here are false.

That is, the note $n$ has the list $n - 1$, $n - 2$, $n - 3$, as far as these are not negative.

:::piece piles
:::

*Call the notes true or false, beginning where you like.* Then choose another game.

:::try fours
Which notes are true? And what does a true note mean for somebody who has to move?
+++ Ours
The note $0$ has an empty list, so it is true. Then $1, 2, 3$ are false, since each has $0$ on its list. The note $4$ has on its list $3, 2, 1$, all false, so it is true. It goes on like this: the true notes are $0, 4, 8, \dots$

"True" means that whoever has to move from this pile loses, if the other plays well. With $0$ matches one has lost already. If from a pile one can only leave false ones, one loses, and if one can leave a true one, one wins by doing so.
:::

Here there were no rings, since the notes point only to smaller piles. So one could begin at the bottom, and every note was decided when its turn came.

:::law No ring, one truth
Let a finite collection of notes have no ring. Then it has exactly one fit.
:::

*Proof.* If every note had an arrow leading on, one could walk for ever, and since there are only finitely many notes, a note would come twice. That would be a ring. So some note has an empty list. Put down one after the other the notes whose lists contain only notes that have already been put down. By the same argument one never gets stuck before all are there. When a note is put down, it is already decided what it has to be called. $\square$

With rings there may be many fits, or none. In the ring of notes an *even* number of denials did no harm. Is that always so?

:::law Without odd rings there is a fit
Let a finite collection of notes be such that every walk along the arrows that comes back to its beginning has an even number of steps. Then it has a fit.
:::

This was found by Moses Richardson in 1953, in another language: he spoke of arrows and of solutions of games. The proof has two halves, and both are short.

:::try cluster
First half. Suppose that from each note one can walk to every other one, that there are at least two notes, and that no ring is odd. Find a fit, and see that it comes in a pair.
+++ A hint
Choose a note $x$. How long are the walks from $x$ to another note $y$? Can one be even and another odd?
+++ Another hint
If there were an even walk and an odd one from $x$ to $y$, go back from $y$ to $x$ in the same way each time.
+++ Ours
Let $x$ and $y$ be notes. If an even walk and an odd one led from $x$ to $y$, take a walk back from $y$ to $x$. With one of the two it makes an odd walk from $x$ to $x$. That was excluded. So every note is either at even distance from $x$ or at odd distance, and every arrow leads from one kind to the other.

Call the even ones true and the odd ones false. An arrow from a true note leads to a false one. So true notes are right. A false note has at least one arrow, since one can walk on from it, and this leads to a true one. So it is rightly called false. The other way round it works as well.
:::

:::try richardson
Second half. Now let any finite collection without odd rings be given. Find a fit.
+++ A hint
There is a part that one cannot leave any more, in which one can get from each note to every other one. Begin there.
+++ Another hint
When the true notes of this part are fixed, which notes outside are decided at once?
+++ Ours
Walk on, until the set of the notes that one can still reach gets no smaller any more. Call this last set $C$. No arrow leads out of it, and from each note in $C$ one can get to every other one in $C$. Either $C$ is a single note with an empty list, and then call it true. (It cannot have itself on its list, for this would be a ring of length one.) Or $C$ has at least two notes, and the first half gives a fit for it.

Every note outside that has a true note of $C$ on its list is false. Call it so, and put $C$ and all these notes aside. What is left is a smaller collection without odd rings. Notes put aside may still stand on the lists that remain, but these are all false. (A true one would have made the note false and put it aside.) So they can be struck from the lists. Find a fit for the rest in the same way.

Together this is a fit. The notes that were put aside are rightly called, and those of the rest have only lost false notes from their lists.
:::

So whatever goes wrong with finitely many notes that deny each other, an odd ring has to be there. The opposite is not true. An odd ring can be harmless, if somebody from outside decides one of its notes. A single reliable witness can put order into a whole village of liars.

:::answer 1
The truth of a note is not in the note, and not in one look at the world. It is in the way in which it hangs together with others. **What is a sentence, and when is it true?** What would you say now?
:::

# Each denies all who come after
@ Can there be a paradox without a ring?

In all the trouble so far something came back to itself. So one is tempted to say: *paradoxes come from sentences that speak about themselves, directly or by a detour.* If one forbids this, one is safe.

Let there be infinitely many notes, with the numbers $0, 1, 2, \dots$ To begin with, let each say that the next one is false.

:::try row
Show that there are exactly two fits.
+++ Ours
If the note $0$ is called true, then $1$ must be false, so $2$ true, and so on, always in turn. If the note $0$ is called false, it is the other way round. Both fit. There is no ring here, and yet nothing decides between the two. There is no bottom at which one could begin.
:::

Now let every note speak about all the later ones:

> All notes after me are false.

Nobody speaks about themselves here. Nobody speaks about anybody who speaks about them. The arrows lead only forwards, for ever.

:::piece later
:::

*Only the first notes are drawn. Choose what the far ones are to be, and then call the drawn ones.* Can you satisfy them all?

:::law Nobody is right
Let the notes $0, 1, 2, \dots$ each say that all later ones are false. There is no fit.
:::

*Proof.* Suppose that there is one, and that some note $n$ is true. Then all later ones are false, in particular $n + 1$. But all those after $n + 1$ are false too, so $n + 1$ is right. Contradiction. So no note is true. But then all those after the note $0$ are false, so the note $0$ is right, and true. Contradiction again. $\square$

Stephen Yablo found this in 1985. Whether there is not still a hidden circle in it has been argued about ever since. In the drawing there is none.

:::try finitepart
Stop after the note $100$, so that it has an empty list. Is there a fit? What does this say about the endless row?
+++ Ours
Yes. The note $100$ is true, as nothing comes after it. So all before it are false, and rightly so. There is exactly one fit, and the last one alone is true.

So every finite beginning goes well. In the longer and longer beginnings the one true note moves out further and further, and in the endless row it is gone.
:::

Does it depend on the exact words? Let us change them a little.

:::try nexttwo
Again there are notes $0, 1, 2, \dots$ What fits are there if each says 1. "The next two notes are false", 2. "All notes after me, except perhaps the very next one, are false"?
+++ A hint
In the first case: if a note is true, what about the next three?
+++ Ours
1. Let some note be true. Then the next two are false. The first of these is false because one of the two after it is true, and so it is the third one after the true note. So from a true note on it goes true, false, false, true, false, false, for ever. Going backwards, the note before a true one is false, and the one two before it as well. And among any three neighbours one is true, or the first of them would be right. So the rhythm holds everywhere, and there are three fits, according to whether $0$, $1$ or $2$ is the first true one.

2. Suppose that the note $n$ is true. Then $n + 2$, $n + 3$, and so on are all false. But then $n + 2$ is right. Contradiction. So all are false, and then all are right. Contradiction again. There is no fit.
:::

So two things can go wrong, odd rings and endless lists. Endlessly many notes are harmless, as long as each of them speaks about finitely many.

:::law Short lists are safe
Let there be any number of notes, finite or infinite, each with a *finite* list, and no odd ring. Then there is a fit.
:::

*Proof.* Each note makes a demand on the calls of finitely many notes: itself and those on its list. Take finitely many of these demands. They concern finitely many notes. Consider only these, and let those whose demand is not among the chosen ones have an empty list. This is a finite collection without odd rings, so it has a fit, and the chosen demands are satisfied. So every finite number of demands can be met together. The [compactness theorem](A:logic.models.compactness) says that then all of them can be met together. $\square$

The demands of the last law were endless ones, and for such demands the theorem is not true. That is not a fault of the proof. The endless row of notes shows that it cannot be otherwise.

# Only what has a ground
@ What may one call true without hesitating?

A note with an empty list is true, whatever else there is. And this can decide others. Let us be as careful as possible, and call something true or false only if we *have to*. Begin with nothing. Then use two rules, as long as they can be used:

> If all notes on a list have been called false, the note is called true.
> If one note on a list has been called true, the note is called false.

:::piece ground
:::

*Press "One step", and watch what gets decided.* Some notes stay without a call for ever.

What gets a call in this way has a *ground*. One can give a reason for it, and a reason for the reason, and this comes to an end. Saul Kripke made a theory of truth out of this in 1975. He did not forbid any sentence. He only said that some of them never come to be true or false.

:::try careful
Let a finite collection be given. Show that 1. it does not matter in which order one uses the rules, 2. in every fit each note is called as the rules call it. What do the rules say about the liar, and about two notes that deny each other?
+++ A hint
For the first part: can a rule that can be used now become unusable because another one is used before?
+++ Ours
1. A rule that can be used stays usable, since calls are never taken back. So suppose that one order calls the notes $x_1, x_2, \dots, x_k$ one after the other. In any other order that goes on until nothing can be done, $x_1$ gets its call, then the reasons for $x_2$ are there as well, and so on. So each order that is carried to the end reaches the same. And no note can get both calls: look at the first note for which two orders would differ. Its reasons lie in notes that were called before and in which they agree.

2. Take a fit. Go through the calls of the rules in their order. If so far all agree with the fit, then the next one agrees too, since the two rules only repeat what a fit demands.

The liar gets no call, and neither do two notes that deny each other. But there is a difference that the rules do not see. The pair has two fits, and the liar has none.
:::

So what is grounded is true in every fit. Is the opposite also so? Is a note that is called the same in all fits always grounded?

:::try always
Three notes: $a$ has the list $b$, $b$ has the list $a$, and $c$ has the list $a, b$. What do the rules say about $c$? And the fits?
+++ Ours
No list is empty, so the rules say nothing at all. There are two fits: $a$ true and $b$ false, or the other way round. In both of them one note on the list of $c$ is true, so $c$ is false in every fit.

So one can know that $c$ is false without having a ground for it. "One of the two is true, I cannot say which, but in any case…" That is a way of thinking that the careful rules do not allow.
:::

With finitely many notes the rules come to an end. With infinitely many it can take longer than for ever.

:::try beyond
Let the note $0$ have an empty list, and let the note $n + 1$ have only the note $n$ on its list. One more note $Z$ has all the notes $1, 3, 5, \dots$ on its list. When does $Z$ get its call?
+++ Ours
In the first step $0$ becomes true, in the second $1$ becomes false, and so on. After each finite number of steps there are notes on the list of $Z$ that have no call yet, and none of those with a call is true. So at no finite step does one know anything about $Z$. But when *all* finite steps are done, all notes $1, 3, 5, \dots$ have been called false, and now $Z$ is true. If a note says that $Z$ is false, it comes one step later still.

So one has to count on beyond the finite numbers. What was proved for finitely many notes stays true: what has a ground is called in the same way in every fit.
:::

## The third outcome

In the game with the matches every note was decided, since the play always comes to an end. Chess may go on for ever, if we leave out the rules that forbid it. Write a note for every position: "All positions to which one can move from here are false." There are rings now, because one can move to and fro. (And whoever cannot move without being in check has not lost there, but drawn. For such a position we write a note that has only itself on its list, as if one could move on the spot for ever.)

:::law What the silence means
Consider a game for two with finitely many positions, in which whoever cannot move loses, and a play that never ends is a draw. Write for each position the note with all positions to which one can move. If the careful rules call the note true, whoever has to move there loses against good play. If they call it false, whoever has to move there can win. If they say nothing, each of the two can hold the draw.
:::

*Proof.* Give each called note the number of the step in which it got its call. If a note is called false, there is a true one on its list that got its call earlier. Move there. If a note is called true, all notes on its list are false and were called earlier. So if one plays from a false note always to an earlier true one, the other can only answer with a false one that was called still earlier, and the numbers fall. So the play ends, and it ends with the other one, at a true note with an empty list.

If a note has no call, then no note on its list is called true, or it would be false. And not all of them are called false, or it would be true. So there is one on its list without a call. Move there. Whoever does this each time is never in a position with a call, unless the other one goes to one that is called false, and that is a win. So neither can be forced to lose. $\square$

So silence is not a lack here. It is the exact answer "draw". Computers calculate the endings of chess in just this way, backwards from the positions in which somebody is mated.

:::answer 2
Some sentences are true, some are false, some could be either, and some can be neither. **What is a sentence, and when is it true?** Is every one of these a sentence?
:::

# Who may say "true"?
@ Can a language speak about its own truth?

The notes had numbers, and could simply point at one another. In a book nobody points. There a sentence can only speak about another one by *describing* it. Could one get rid of all the trouble if one did not write the numbers on the notes?

:::try quoted
"gives a false sentence when it stands after its own quotation" gives a false sentence when it stands after its own quotation.

About which sentence does this speak? Is it true?
+++ A hint
Do what it says. Take the words in quotation marks, write them down in quotation marks, and write them once more behind this.
+++ Ours
If one does what it says, one gets exactly the sentence itself, from the first sign to the last. So it says of itself that it is false. It is the liar. But nowhere stands "this sentence", or a number, or an arrow. Willard Quine invented it.
:::

:::piece quote
:::

*Choose some words.* Each time they are put behind their own quotation. Most of what comes out is harmless.

So every language that can speak of texts, of writing one behind the other and of quoting, has sentences that find themselves. Whole numbers can do this too, as texts can be coded by numbers. The trick can be told as a story about programs that print themselves, and [there](Q:one-argument) it has more room. Here we need only one thing. *Let a language have a property of texts as a word. Then there is a sentence in it that says of itself that it has this property, and one that says that it has not.* One puts the property in the place of "gives a false sentence".

:::law Truth cannot be said inside
Let a language be able to speak about its texts, to say "not", and to speak about what one gets if a text is put behind its own quotation. Then there is no word in this language that applies exactly to its true sentences.
:::

*Proof.* Suppose that "is true" were such a word. Then there is a sentence that says of itself that it is *not* true: "is not true when it stands after its own quotation" is not true when it stands after its own quotation. If it is true, then it is as it says, and it is not true. If it is not true, then it is as it says, and it is true. So there is no such word. $\square$

Alfred Tarski proved this in the 1930s, and the [exact form](A:logic.diagonal.tarski) lists what is used. It is not said that the sentences of the language are not true or false. They are, each one of them, and one can explain in a second language what it means. Only the word for it is missing in the first. And the second language again has no word for its own truth.

So there is a tower of languages, and in each of them one can say what is true in those below. In such a tower every note may only point downwards, and then it has a ground. This is the strict solution. It forbids the liar. But it also forbids harmless things. "Everything that I have said today was true" would need a number for the floor on which it is said.

:::try grelling
A word is called *homely* if it applies to itself. "Short" is short, so it is homely. "Long" is not long, so it is not homely. Is "not homely" homely? Draw the notes that are hidden here.
+++ Ours
If "not homely" is homely, it applies to itself, so it is not homely. If it is not homely, then it applies to itself, and is homely. So it is the liar, as a question about words. In the drawing there is a note for each word $w$, which says "$w$ applies to $w$". For most words the world decides. For "not homely" the note has itself on its list, and nothing else.
:::

# Half true
@ What if there is something between true and false?

Perhaps we are too strict. Why should there be only two values? Let a note be true to a degree, a number between $0$ and $1$. Call the degree of a note $1$ minus the largest degree on its list. For $0$ and $1$ this is the old rule: if all on the list have degree $0$, the note gets $1$, and if one has degree $1$, it gets $0$.

:::try halves
What degree does the liar get? Show that now every collection has a fit, also the endless one in which nobody was right. (For an endless list take the smallest number that is not exceeded on it, and for an empty list take $0$.)
+++ Ours
The liar gets $x = 1 - x$, so $x = \frac12$. It is half true.

If no list is empty, give *every* note the degree $\frac12$. Then the largest degree on every list is $\frac12$, and $1 - \frac12 = \frac12$. This is a fit, also for the endless row. If there are empty lists, first use the careful rules, as long as it goes, also endlessly often. The notes that remain have on their lists only notes called false, and at least one that remains. Give those that remain $\frac12$. Again it fits.
:::

So every collection is satisfied. Peace has been made, and cheaply. But look at what has been paid.

:::piece degrees
:::

*Move the degree of a note, and see which notes agree.* For a ring of four there are many fits, also the two old ones. For a ring of three there is only one.

In the endless row all are half true, in the ring of three all are half true, and the liar is half true. The answer does not tell them apart. And it does not even last. For a language that has the word "half true" can use it.

:::try revenge
Write on a note: "I am not wholly true." What degree can it have? Then show in general: let there be any set of values, with at least two of them, and let "wholly true" be one of them. Then there is something that one can write on a note such that none of the values fits.
+++ A hint
A note says something about its own value. What it says turns each value into another.
+++ Ours
A note says that its degree is less than $1$. If its degree is $1$, it is wrong, and should have $0$. If it is less than $1$, then it is plainly right, and should have $1$. So no degree fits. The liar is back, and has learned the new words.

In general: if it is allowed to say "my value is a different one", choose for each value $v$ another value $f(v)$. This is possible as there are at least two. Now let the note say "my value is $f$ of my value", in the sense that it gets the value $f(v)$ whenever it has the value $v$. A fit would be a value with $f(v) = v$, and there is none.
:::

With each repair one can build a sentence that breaks it. One has to give up something each time: some sentences must not be said, or some get no value, or some words are missing. What one cannot have is a language in which one can say everything, also about itself, and in which every sentence has exactly one of its values.

That is not a defect of our languages. It is the same small fact that decided about the first ring: whoever passes on the opposite and comes back to themselves does not fit.

# Your turn
@ Who on the table is right?

## Four problems

:::try hundred
**A hundred notes.** On the note number $k$, for $k = 1, 2, \dots, 100$, is written: "Exactly $k$ of these hundred notes are false." Which are true? And if on each is written "At least $k$ of these hundred notes are false"? And if there are only $99$ notes?
+++ A hint
In the first case: how many can be true at the same time?
+++ Ours
*Exactly.* Two notes contradict each other, so at most one is true. If none were true, all $100$ would be false, and then the last one would be right. So exactly one is true and $99$ are false, and it is the note $99$. This fits.

*At least.* Let $f$ be the number of false notes. Then the notes $1, \dots, f$ are true, and the others false. So $100 - f = f$, and $f = 50$. The first fifty are true, and the last fifty false.

With $99$ notes one would need $99 - f = f$, and there is no such number. So "at least" has no fit. "Exactly" has one, in which the note $98$ is true.
:::

:::try takeaway
**Another game.** From a pile one may take one, three or four matches. Whoever takes the last one wins. Which notes are true? Is a pile with $100$ matches good for the one who begins?
+++ A hint
Write down the first fifteen notes.
+++ Ours
$n$ is true if $n - 1$, $n - 3$ and $n - 4$ are all false, as far as they exist. One finds as true $0, 2, 7, 9, 14, 16, \dots$: all $n$ that leave the remainder $0$ or $2$ on division by $7$.

Suppose that this is right up to some number, and look at $n$. From a remainder $0$ one comes to $6, 4, 3$, and from $2$ to $1, 6, 5$. These are all false. From $1$ one comes to $0$, from $3$ to $2$ or $0$, from $4$ to $0$, from $5$ to $2$, and from $6$ to $2$. So each of these has a true one on its list. (For small $n$ not all moves are possible, but those that are needed are.)

$100 = 7 \cdot 14 + 2$. So the note is true, and whoever begins loses.
:::

:::try neighbourhood
**Neighbours.** $n$ notes lie in a straight row, and each says that its neighbours are false, the one or the two that it has. How many fits are there for $n = 1, \dots, 8$? Find a rule.
+++ A hint
In a fit the true notes are never side by side. And how many false ones can lie between two true ones?
+++ Another hint
Look at the last true note, and at the one before it.
+++ Ours
No two true notes are side by side, and each false one has a true neighbour. So between two consecutive true ones there is one false note, or there are two. At each end there is at most one false one.

Let $p_n$ be the number of fits in which the last note is true. The true one before it stands two or three places earlier. So $p_n = p_{n-2} + p_{n-3}$, as soon as $n \ge 4$, and $p_1 = p_2 = p_3 = 1$. The last one may also be false, and then the one before it is true. So the number of fits is $a_n = p_n + p_{n-1}$, with $p_0 = 0$. One gets $a_1, \dots, a_8 = 1, 2, 2, 3, 4, 5, 7, 9$, and also here $a_n = a_{n-2} + a_{n-3}$, for $n \ge 4$.

For $n = 3$: either the middle one is true, or the two outer ones are.
:::

:::try laterones
**Somebody later.** The notes $0, 1, 2, \dots$ now say: "At least one note after me is false." Is there a fit? And if each says: "Infinitely many of the notes after me are false"?
+++ A hint
For the first question suppose that some note is false.
+++ Ours
Suppose that the note $n$ is false. Then no later one is false, so all later ones are true. But the note $n + 1$ says that one after it is false, and this is wrong. So no note is false. But then the note $0$ is wrong. There is no fit.

"Infinitely many after me are false" means the same on every note, for finitely many more or fewer do not matter. So all are true or all are false. If all are true, they are wrong. If all are false, infinitely many are false after each, and they are right. Again there is no fit.
:::

## Still open

The position at the beginning of a game of chess is a note as well. Under the rules without a limit it is true, or false, or has no call, and this means: Black can win, or White can win, or both can hold the draw. Which of the three it is, nobody knows. In principle a machine could find out by the careful rules. But there are too many positions.

And is there a fast way to find out whether a finite collection of notes has a fit, one that gets by without trying a number of cases that grows enormously? If there is, then there is one for every riddle whose solutions can be checked quickly. That is the most famous open question about computing. It can be asked with notes that say nothing but "these are false".

:::answer 3
**What is a sentence, and when is it true?** Answer once more. What has become of your first answer?
:::

:::ours
**Our answer.** A sentence is something that makes a demand on its own truth: it is to be called true exactly if something is so. For most sentences this something lies outside, in numbers, in matches, in the weather. Then the demand can be met in exactly one way, and we do not notice that there was a demand.

But the something may again be the truth of sentences, and then one has to meet many demands at once. This can be impossible, as with an odd ring, or with the endless row in which each denies all that come after. It can be possible in several ways, and then the sentences do not decide it. And it can be possible in exactly one way. What has a ground is decided from below, step by step. That is the safe part, and in a game the undecided part has a meaning as well: it is the draw.

A language that is rich enough to describe its texts can always build a sentence that finds itself. So its own truth is a word that it cannot have. One can say from outside what is true in it. One can add values between true and false. But each new word can be used for a new liar.

So the truth of a sentence is not a property like the number of its letters. It is a place in a net. Some nets hang on something, and some hang only on themselves.
:::

:::found
- Rings of notes, and why only the number of denials counts
- "And", "or", "not", and every riddle, from one kind of note
- A liar as a guard dog
- No ring, one truth, and no odd ring, at least one
- A paradox in which nobody speaks about themselves, not even by a detour
- Careful rules for what has a ground, and the draw as their silence
- A word for truth that no language can have for itself
- The liar with new values, and its return
:::
