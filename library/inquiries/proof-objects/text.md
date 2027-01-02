title: Sealed envelopes
question: What is a proof, when it is itself an object?
design: proof-objects
needs: the words "and", "or", "if", "not"; maps between sets; powers of whole numbers
colour: #5c2f66
form: chapters

# How many proofs?
@ If something can be proved, in how many ways?

Here is a statement that nobody will doubt: *if $p$ and $p$, then $p$*. It seems a waste of time to prove it. But try, and be exact. What does one *do*?

Think of $p$ as a sealed envelope. In it there is a proof of some statement, but nobody tells you of which, and you may not open it. Somebody gives you a box with two such envelopes, a left one and a right one. You have to hand over one envelope of the same kind. So you take one out and hand it over.

Which one? There are two ways of doing it: *always the left one*, or *always the right one*. So this dull statement has two proofs.

:::piece recipes
:::

*Choose a statement, and say what you hand over.* Can you find all the proofs of each?

So a proof will be a thing that one can hand over, or a *recipe* that makes such things. Here are the rules for the whole matter.

> A proof of "$A$ and $B$" is a box with two places: in the left one lies a proof of $A$, and in the right one a proof of $B$.
> A proof of "$A$ or $B$" is a box with one thing in it, and a label. The label says "left" or "right", and in the box is a proof of $A$ or a proof of $B$, as the label says.
> A proof of "if $A$, then $B$" is a recipe. It turns each proof of $A$ that one gives to it into a proof of $B$.

Boxes may be opened, and labels may be read. Recipes may be used, as often as one likes, and things may be copied or thrown away. Only the envelopes for the letters $p, q, r$ stay closed. So a recipe cannot depend on what is in them. We write $A \to B$ for "if $A$, then $B$".

:::try counting
How many proofs do these statements have? 1. $p \to p$. 2. $p \to (p \text{ and } p)$. 3. $(p \text{ and } p) \to (p \text{ and } p)$. 4. $(p \text{ or } p) \to (p \text{ or } p)$. 5. $p \to q$.
+++ A hint
In the third one, two places have to be filled. In the fourth one, the recipe may read a label.
+++ Ours
1. One. You get one envelope and hand it over.
2. One. Both places need an envelope, and there is only one to be had. So you put a copy into each.
3. Four. For the left place there are two possibilities, and for the right one too.
4. Four. If the label says "left", you can write "left" or "right" on your own box. If it says "right", you have the same choice.
5. None. You have an envelope of the kind $p$, and one of the kind $q$ is wanted. Nothing that you can do with the first makes the second.
:::

This is a strange way to look at proofs. In school a proof is a text that makes one believe something. If one believes it, the text has done its work, and a second one would be a luxury. Here a proof is a *thing*, like a number or a map. One can count proofs, compare them, and put one into another.

It was seen step by step. Haskell Curry noticed in 1934 that certain rules for calculating with functions look exactly like rules of logic. William Howard wrote down in 1969 how every step of a proof corresponds to a step in building a program.

:::read R:dev.logic.objects.evidence.name-the-numbers | What does a proof of "and", "or" and "if" consist of?
The same rules, written as a language for programs, and compared one by one with the usual rules of proof.
:::

:::answer 0
**What is a proof, when it is itself an object?** You have seen a statement with two proofs. Give a first answer, however rough.
:::

# Once, twice, three times
@ Can a statement have infinitely many proofs?

Now a recipe gets a recipe. Take the statement
$$(p \to p) \to (p \to p).$$
You get a recipe $f$ that turns a $p$ into a $p$, and then an envelope $x$ of the kind $p$. You have to hand over an envelope of the kind $p$.

You do not know what $f$ does. Perhaps it puts the envelope into a new one, so that afterwards everything looks the same and is not the same.

:::try numbers
Find some proofs. Then find all of them.
+++ A hint
You may hand over $x$ itself. What else is there?
+++ Ours
What can be handed over at the end? An envelope of the kind $p$ that one has. There are two sources. One has $x$ from the beginning. And $f$ makes such envelopes, if one gives it one. So one hands over $x$, or $f$ of something. This something is an envelope of the kind $p$ again, so it is $x$, or $f$ of something, and so on. So the proofs are
$$x, \quad f(x), \quad f(f(x)), \quad f(f(f(x))), \quad \dots$$
There is one for each whole number: *do it $n$ times*.
:::

So this statement has infinitely many proofs, and we know all of them. They are the whole numbers $0, 1, 2, 3, \dots$ Nobody has put numbers in. A number is *what one can do with a recipe and an envelope if one knows nothing about either*.

If numbers are proofs, then proofs can be calculated with. Let $m$ and $n$ be two of them.

:::try arithmetic
Given "do it $m$ times" and "do it $n$ times", make from them a proof that is "do it $m + n$ times", and one that is "do it $m \cdot n$ times".
+++ A hint
"Do it $m$ times" is a recipe that turns a recipe into a recipe.
+++ Ours
For the sum: use $f$ first $n$ times on $x$, and on what comes out $m$ times.

For the product: give $f$ to the recipe $n$. What comes out is a new recipe $g$, "use $f$ $n$ times". Give this $g$ to $m$. Then $g$ is used $m$ times, so $f$ is used $m \cdot n$ times. This is nothing but one recipe after the other.
:::

And there is a third possibility. One can give the recipe "twice" to the recipe "twice". What is *twice twice*? It means: do *twice* twice. That is, double the doubling, and this is four times. So twice twice is four times. And "twice twice twice" is, if one reads from the left, *four times* given the recipe *twice*: double four times one after the other. That is $2^4 = 16$ times.

:::piece twice
:::

*Add a word, and see what the instruction means if one carries it out.*

:::law One word more
Let $t_1 = 2$ and $t_{k+1} = 2^{t_k}$. Then the word "twice", written $k$ times one behind the other, and read from the left, means: do it $t_k$ times.
:::

*Proof.* Let $n$ times be given the recipe "twice". Then one has to double $n$ times one after the other. From an $f$ one gets "$f$ twice", from this "$f$ four times", and after $n$ doublings "$f$ $2^n$ times". So $n$ followed by "twice" means $2^n$. With $t_1 = 2$ the rest follows step by step. $\square$

So three words make $16$, four words make $65\,536$, and five words make $2^{65\,536}$, a number with $19\,729$ digits. There are not so many atoms in the whole world that we can see. But the instruction is five words long, and a child can read it aloud.

:::try nproofs
For each whole number $n \ge 0$ find a statement that has exactly $n$ proofs. Use only letters and "if".
+++ A hint
How many proofs has $p \to (p \to p)$?
+++ Ours
In $p \to (p \to p)$ one gets two envelopes, one after the other, and hands over one of them. So there are two proofs. With $n$ envelopes,
$$p \to (p \to (\cdots \to (p \to p)))$$
with $n + 1$ letters in all, there are $n$ proofs. For $n = 0$ it is the single letter $p$, and it has no proof.
:::

Numbers are not the only things that turn up like this, without anybody having asked for them.

:::try shapes
Describe all proofs of 1. $(p \to p) \to ((p \to p) \to (p \to p))$, where one gets *two* recipes $f$ and $g$ and an envelope $x$, and 2. $(p \to (p \to p)) \to (p \to p)$, where one gets a recipe $h$ that makes one envelope out of two, and an envelope $x$.
+++ A hint
Ask again what can be handed over at the end, and where it can come from.
+++ Ours
1. One hands over $x$, or $f$ of something, or $g$ of something. So a proof is $f(g(g(f(x))))$ or the like. It is decided by the word $f g g f$. The proofs are all the words that one can write with the two letters $f$ and $g$, and the empty word is one of them.

2. One hands over $x$, or $h(s, t)$, where $s$ and $t$ are again envelopes that one has made in this way. So each proof is either nothing but $x$, or it divides into two smaller proofs, a left one and a right one. The proofs are all the *trees* with two branches at every knot: $x$, $h(x, x)$, $h(h(x, x), x)$, $h(x, h(x, x))$, and so on.
:::

Here is a riddle about them. Somebody has locked a recipe of the kind $(p \to p) \to (p \to p)$ in a machine. You cannot look inside. But this time *you* fill the envelopes, and you may open them afterwards. You choose what an envelope can contain, which $f$ and which $x$ you put in, and you see what comes out.

:::try onetest
How many times do you have to use the machine, until you know which of the infinitely many proofs is in it? And what if it holds a proof of one of the two statements with words and with trees?
+++ A hint
Let the envelopes contain whole numbers.
+++ Another hint
For the trees you need an $h$ that makes one number out of two in such a way that one can get both back.
+++ Ours
Once. Put in the number $0$, and let $f$ add $1$. If the machine holds "do it $n$ times", the number $n$ comes out.

For words: let $f$ make $2m + 1$ out of $m$, and let $g$ make $2m + 2$, and begin with $0$. If $0$ comes out, the word is empty. If an odd number comes out, $f$ was used last, and if an even one, $g$. In both cases one knows $m$ and goes on with it.

For trees: let $h$ make $2^a (2b + 1)$ out of $a$ and $b$, and let $x$ be $0$. This number is never $0$. One gets $a$ back by halving as often as it goes, and then $b$. So from the one number the whole tree can be read.
:::

:::law The machine betrays itself
For each of the three statements with numbers, with words and with trees there is *one* choice of the contents, the same for all its proofs, such that different proofs give different results.
:::

*Proof.* We have given the three choices, and have said how one reads the proof from the result. In each step the number becomes smaller, so one comes to an end. $\square$

One would think that a recipe about which one knows only its kind could do anything. But it has to work for all envelopes, and it may not ask what is in them. So it has so little freedom that a single question betrays it.

Numbers, words, trees: each of them is what one can do with certain recipes if one knows nothing about them. To prove something about all numbers, or all words, or all trees, one goes the same way back, along the possibilities for the last step. That is induction. Remember the trees, as they will come again, in the company of seven.

# Detours
@ When are two proofs the same?

"Two proofs", "four proofs", "one for each whole number". When we counted, we were silent about something. For $p \to p$ one could also do this: make a box with two copies of the envelope, open it, take out the left one, and hand it over. Is that a second proof of $p \to p$?

It is a detour. One has made a box only to open it again. There are exactly three kinds of such nonsense:

> One packs a box with two things, and then takes one of them out.
> One packs a box with a label, and then reads the label in order to decide how to go on.
> One writes a recipe, and then uses it on the spot.

In each case one could do it directly. In the third case one takes the thing for which the recipe is waiting and puts it into the recipe at all the places where it is wanted. We call two proofs *the same* if they become equal when all detours are taken away. (One more agreement is useful: the recipe "take $x$ and give it to $f$" is $f$ itself. And so it is with a box that is opened only to be packed again in the same way.)

Is this sensible? Two things could go wrong. Perhaps one never comes to an end, since in taking away one detour new ones appear. And perhaps the result depends on where one begins.

:::try newdetours
Take the recipe $D$: "take $f$, and give back: take $x$, and hand over $f(f(x))$". Use it on the recipe $N$: "take $x$, and hand over $f(x)$ with some given $f$". Which detours are there, and how do they multiply?
+++ Ours
To use $D$ on $N$ is one detour. Put $N$ into $D$: take $x$, and hand over $N(N(x))$. Now there are *two* detours, since $N$ has been written out twice and is used both times. They go away, and one gets: take $x$, and hand over $f(f(x))$.

So taking away one detour can make others appear. What is put in is copied as often as it is wanted.
:::

Both fears are without reason. One comes to an end, wherever one begins, and always to the same end. For recipes alone this is a [theorem](A:logic.lambda.normalisation), and it stays true with boxes that hold two things. For labels one has to agree on one more thing: it makes no difference whether a label is read early or late. The proof of the theorem is not easy, because the number of the detours can rise on the way.

And from this one sees what cannot be proved.

:::try noproof
Use the theorem to show that $p$ alone has no proof, and that $(p \to q) \to (q \to p)$ has none.
+++ A hint
What could stand at the end of a proof without detours? Which envelopes are there?
+++ Ours
A proof without detours of a statement with "if" on the outside begins: take … And for a letter, one hands over an envelope that one has, or one that a given recipe makes.

For $p$ alone nothing is given. So there is no envelope and no recipe.

For the second statement one gets a recipe from $p$ to $q$ and an envelope of the kind $q$, and one should hand over a $p$. The only envelope one has is of the kind $q$, and the only recipe makes things of the kind $q$. So nothing of the kind $p$ can ever appear.
:::

That is remarkable. To show that something *cannot* be proved seems to need a look at all possible proofs, and there are infinitely many, with all their clever detours. But each can be made straight, and among the straight ones one sees at a glance that there is none.

## What the detour is good for

Then why make detours at all? Think of "twice twice twice twice". As it stands, it is full of detours, and it is four words long. If all are taken away, one gets
$$f(f(f(\cdots f(x) \cdots)))$$
with $65\,536$ times the letter $f$. With one word more, the straight proof cannot be written down by anybody, ever.

This is how mathematics works. One proves something once in general, and uses it at many places. Each use is a detour: one first packs a box for everybody and then takes out what one needs. In logic such a step is called a *cut*. Without detours one would have to prove everything again at each place where it is used, and much would be too long for anybody to write down.

:::law Short with detours, long without
For each $k$ there is a proof of $(p \to p) \to (p \to p)$ that consists of $k$ times the same small recipe and nothing else, and that becomes, when all detours are taken away, a proof in which the given recipe is used $t_k$ times. Here $t_1 = 2$ and $t_{k+1} = 2^{t_k}$.
:::

*Proof.* These are the words "twice", $k$ times one behind the other. What the straight proof is, we have calculated. $\square$

:::answer 1
A proof is a recipe, and two are the same if they differ only by detours. **What is a proof, when it is itself an object?** What does a mathematician do when they shorten a proof?
:::

# Nobody opens the envelope
@ Is there a proof of "$p$ or not $p$"?

There is still a word missing. What is a proof of *not* $p$? It should show that there can be no proof of $p$. So: a recipe that would make something impossible out of a proof of $p$. Let $\bot$ be a statement for which there is no proof by definition. Then *not $p$* means $p \to \bot$. And if one should ever hold a proof of $\bot$ in one's hands, one may hand over whatever is wanted, since this will never happen.

Now take the most harmless sentence of all logic, *$p$ or not $p$*. A proof would be a box with a label. On the label stands "left", and then there is an envelope of the kind $p$ in the box. Or there stands "right", and then there is a recipe in it that refutes $p$. We know nothing about $p$. Which label should we write?

:::try nomiddle
Show that "$p$ or not $p$" has no proof. Use that [a proof without detours of an "or"](A:logic.lambda.disjunction) is a box with a label, if nothing is given.
+++ Ours
The proof without detours would be a box with a label. If there stands "left", there is a proof of $p$ alone in it, and we have seen that there is none. If there stands "right", there is a recipe in it that makes $\bot$ out of an envelope $p$. But from an envelope of the kind $p$ nothing can be made except $p$ itself. So there is no such recipe.
:::

So for these proofs it is not so that each statement has a proof or a refutation. That is not a claim that there is a third possibility. Nobody says "neither $p$ nor not $p$". Only this is said: *there is no recipe that decides every question without looking at it.*

A picture makes it visible. Imagine *states of knowledge*. From each state one can come to later ones, and what one knows is never lost.

> "$A$ and $B$" is known if both are known. "$A$ or $B$" is known if one of them is known, and one knows which.
> "If $A$, then $B$" is known if in this and in every later state in which $A$ is known, $B$ is known as well.
> So "not $A$" is known if $A$ is never going to be known later.

:::piece states
:::

*Press a state to change whether $p$ or $q$ is known there.* What is known stays known, so the later states change with it. Find for each statement a picture in which it is not known at the lowest state, if there is one.

:::try states
Show: what has a proof is known in every state of every such picture. So each picture in which something is not known proves that it has no proof. Find a picture for $((p \to q) \to p) \to p$, and one for "not not $p$, then $p$".
+++ A hint
For the first part go through the three kinds of proofs. For the second part two states are enough.
+++ Ours
We show a little more. Let some statements be known in a state, and let there be a recipe that makes a proof of $B$ out of proofs of them. Then $B$ is known there. This is so for what is given. It is so for packing and opening boxes. If a recipe for $A \to B$ is made, look at any later state in which $A$ is known. What was known before is still known there, so, by what has been shown for the shorter recipe, $B$ is known. If a recipe for $A \to B$ is used on an $A$, then $B$ is known in this state, by the meaning of "if". If a label is read, one knows which side is known, and goes on with it. And $\bot$ is known nowhere, so nothing has to be shown about what one makes from it.

Let there be two states, a lower and a later one. Let $p$ be known in the later one only, and $q$ nowhere. In the lower one $p \to q$ is not known, because of the later one, and there it is not known either. So $(p \to q)$ is known nowhere, and $(p \to q) \to p$ is known everywhere, since it demands nothing. But $p$ is not known below. So the first statement is not known below. In the same picture "not $p$" is known nowhere. So "not not $p$" is known in both states, and $p$ is not known below.
:::

The opposite is true as well: what has no proof is unknown in some state of some finite picture. Saul Kripke found these pictures, and the [theorem](A:logic.lambda.kripke) says that they always suffice.

# A bargain with the devil
@ What would a proof of "$p$ or not $p$" have to be able to do?

Although "$p$ or not $p$" has no proof, it cannot be refuted either.

:::try notnot
Show that *not not ($p$ or not $p$)* has a proof. So you get a recipe $k$ that makes $\bot$ out of any proof of "$p$ or not $p$", and you have to make $\bot$.
+++ A hint
You have nothing to put into $k$, except a box with the label "right". So you need a recipe that refutes $p$.
+++ Another hint
The recipe that refutes $p$ gets an envelope of the kind $p$. What can it do with it? You still have $k$.
+++ Ours
Give $k$ the box with the label "right" and in it this recipe: "Take an envelope $x$ of the kind $p$. Put it into a box with the label 'left', and give this box to $k$." Then $k$ makes $\bot$ out of it. So the recipe does make $\bot$ out of any envelope of the kind $p$, and the box is a proper proof of "$p$ or not $p$" for $k$.
:::

Look at what this proof *does*. It uses $k$ two times. First it says: "$p$ is refuted! Here is the refutation." As long as nobody tries it out, nothing happens. But if somebody comes and puts a proof of $p$ into the refutation, then it goes back to the beginning, to the same $k$, and says: "I have thought it over. $p$ is true! Here is the proof." And it shows the one that has just been brought.

Philip Wadler tells it as a bargain. The devil says: "I give you a thousand million. Or I grant you a wish, if you pay me a thousand million. And I choose which." The devil chooses the second. The poor fellow works for half a lifetime, by fair means and foul, until they have the sum. They bring it. "Here is the money. Now my wish." "Oh," says the devil, "did I say the second? I have changed my mind. I give you a thousand million." And gives back the same money.

The devil has kept the promise, word for word.

So there is a use for proofs that take something back. Allow one more step:

> If one has a recipe that refutes "not $A$", one may hand over $A$.

With it one can prove everything that is true for each choice of true and false. For by [a theorem of Valery Glivenko](A:logic.lambda.glivenko) such a statement $A$ always has a proof of "not not $A$". These are the proofs of ordinary mathematics, in which one argues by cases and by contradiction. So are they no recipes? They are, but recipes that may come back and say something else.

:::try drinker
In every pub in which there is somebody, there is a guest of whom one can say: *if this guest drinks, everybody drinks.* Prove it in the ordinary way. Then play the proof against somebody who doubts it: you name a guest, they show you that it is not so, and you may take back what you said. How often do you have to?
+++ A hint
The ordinary proof distinguishes two cases.
+++ Ours
If everybody drinks, name any guest. If not, name somebody who does not drink. Then "if this guest drinks, …" is kept, since the guest does not drink.

To play it one need not know who drinks. Name any guest, say Ada. The other one has to show that Ada drinks and that somebody, say Ben, does not. Now take it back and name Ben. "If Ben drinks, everybody drinks." To attack this, the other one would have to show that Ben drinks, and has just shown that Ben does not. So one change of mind is enough, in every pub.
:::

Here is a statement in which one may have to take back more often. *Every list of whole numbers $f(0), f(1), f(2), \dots$ without end, all $\ge 0$, has a place where the value is least.* The ordinary proof says: among the values there is a least one, so take a place where it stands. But from the beginning of a list nobody can know the place.

:::piece mind
:::

*The proof names a place. You doubt it: look for a place where the value is smaller.* The list goes on for ever, and only its beginning is drawn.

:::try least
Show that the proof has to change its mind at most $f(0)$ times if it begins with the place $0$. Is there a proof that names the right place at once, after it has looked at finitely many values?
+++ Ours
Each time the other one shows a place with a smaller value, and the proof moves there. The values fall, and they are whole numbers $\ge 0$. This can happen at most $f(0)$ times.

There is no proof that is right at once. Suppose that one looks at finitely many values and then names a place. Let all the values that it sees be $1$. It names some place $m$. Now change the list far outside, where it has not looked: put a $0$ there. If it has not looked at the place $m$ itself, let the value there be $1$. Since the proof sees the same, it names the same place, and is wrong.
:::

So a proof of "there is" can be worth different things. It can hand over the thing. Or it can hand over a *way of searching*, which improves itself each time one finds fault with it, and of which one knows that it comes to an end.

:::answer 2
Some proofs hand over what they promise, and others change their mind. **What is a proof, when it is itself an object?** Are the second ones worse?
:::

# Statements that calculate
@ Why does "and" behave like "times"?

Put finitely many different proofs into the envelopes, and count. If $p$ has $a$ proofs and $q$ has $b$, then "$p$ and $q$" has $a \cdot b$, since for each of the two places one may choose. "$p$ or $q$" has $a + b$. And a map from the proofs of $p$ to the proofs of $q$ has to choose one of $b$ for each of $a$. So there are $b^a$.

So each statement becomes a calculation. And laws of calculating become laws of logic.

:::piece algebra
:::

*Choose how many proofs the letters have.* The two statements always have the same number.

:::try exchange
$c^{a \cdot b} = (c^b)^a$ belongs to: "if $p$ and $q$, then $r$" has the same meaning as "if $p$, then if $q$, then $r$". Give recipes in both directions that undo each other. What belongs to $c^{a + b} = c^a \cdot c^b$?
+++ Ours
From a recipe $h$ for $(p \text{ and } q) \to r$ make: take $x$, then take $y$, pack both into a box, and give it to $h$. From a recipe $g$ for $p \to (q \to r)$ make: take a box, take out the left and the right thing, and give them one after the other to $g$. If one does one after the other, a box is packed and opened again, or opened and packed again. So one gets back what one had.

$((p \text{ or } q) \to r)$ is the same as $((p \to r) \text{ and } (q \to r))$. To be ready for a box with a label is to be ready for both labels. This is what one does when one distinguishes two cases.
:::

## Seven trees in one

Now something that one would not expect. A *tree* is either nothing at all, or a knot with a left tree and a right tree on it. These are the proofs that we met before. Let $T$ be the set of all trees. So $T$ is made of one thing, the empty tree, and of all pairs of trees. In signs
$$T = 1 + T \cdot T .$$
No number satisfies $T = 1 + T^2$, no real one at least. The set of the trees is infinite, so nobody is surprised. But calculate a little, as if it were a number: $T^2 = T - 1$, so $T^3 = T^2 - T = -1$, and $T^6 = 1$, and $T^7 = T$. "Minus one tree to the third" is nonsense. But is the last line nonsense too? It says: *there are as many sevens of trees as trees*, and even that one can turn a tree into seven trees and back by a fixed recipe.

One may not take anything away. All that is allowed is this. Somebody holds $k$ trees in their hands, in a row. They look at the last one. Either it is empty, and then only $k - 1$ are left. Or it is a knot, and then it comes apart into two, and there are $k + 1$. So
$$T^k = T^{k-1} + T^{k+1},$$
for every $k \ge 1$, and one may go in both directions.

Make a game of it. On the squares $0, 1, 2, 3, \dots$ lie coins. A coin on the square $k$ means "$k$ trees". A move takes a coin from the square $k$ and puts one coin on each of the two neighbouring squares. Or the other way round: two coins on the squares $k - 1$ and $k + 1$ become one on the square $k$.

:::piece coins
:::

*One coin lies on the square $1$. Bring it to the square $7$*, so that no other coin is left. It is possible.

:::try sevens
Why does a play that ends like this give a recipe that turns each tree into seven trees, each seven into one tree, and both without loss? And why can one never get from the square $1$ to one of the squares $2, 3, 4, 5, 6$?
+++ A hint
For the second part give each square a weight, such that the weight of each one is the sum of the weights of its neighbours. Begin with $0, 1$ or with $1, 1$.
+++ Ours
In each position the coins describe the cases that one has distinguished: "either I hold so many trees, or so many". At the beginning there is one case, with one tree. A move divides a case into two, by a look at one tree, or puts two cases together that have arisen like this. Each move can be undone, and nothing is lost. At the end there is again one case, and in it one holds seven trees.

Give the square $k$ the weight $w_k$ with $w_{k+1} = w_k - w_{k-1}$. Then no move changes the sum of the weights of all coins. With $w_0 = 1$, $w_1 = 1$ one gets
$$1, \ 1, \ 0, \ -1, \ -1, \ 0, \ 1, \ 1, \ \dots$$
and it repeats itself after six. So from the square $1$ one could at most get to squares with weight $1$, that is $0, 1, 6, 7$, and so on. With $w_0 = 0$, $w_1 = 1$ one gets $0, 1, 1, 0, -1, -1, 0, 1, \dots$ Here $1$, $2$, $7$ have the weight $1$, and $0$ and $6$ have $0$. So of the squares up to $7$ only $1$ and $7$ remain.
:::

:::law Seven trees are one tree
There is a one-to-one map between the set of all trees and the set of all rows of seven trees.
:::

*Proof.* Play the game. Split the coins on $1$, $2$, $3$, $4$, $5$, one after the other. Now one coin lies on each of $0, 1, 2, 3, 4$ and $6$. Put those on $2$ and $4$ together to a second one on $3$. Split the coins on $6$, on $7$, and once more on $6$. Put $1$ and $3$ together on $2$. Split one of the coins on $5$. Now a coin lies on each of $0, 2, 3, 4, 5, 6, 7, 8$. From here on one only puts together: $0$ and $2$ on $1$, then $1$ and $3$ on $2$, and so on, up to $6$ and $8$ on $7$. That was eighteen moves, and one coin is left, on the square $7$. $\square$

So a calculation that made no sense on its way, with "minus one tree", has a true end. William Lawvere noticed it, and Andreas Blass explained it in 1995. It is not an accident. Among the complex numbers $T = 1 + T^2$ does have solutions. They are sixth roots of unity, so the seventh power of each of them is the number itself.

# What is the same?
@ Is there one right answer to "when are two proofs the same"?

We have said: if they agree when all detours are taken away. For envelopes this works very well. For instance, it explains why in some questions nobody ever asks which proof is meant.

:::law When all letters are different
Let two statements be made of the same letters with "and" only, in any order and with any brackets, and let each letter occur exactly once in each. Then there is exactly one proof that the first implies the second.
:::

*Proof.* On each place of the second box an envelope of a certain kind has to lie, and there is exactly one of this kind. $\square$

So it does not matter in which order one moves brackets and exchanges things. From $((p \text{ and } q) \text{ and } r) \text{ and } s$ one can come to $p \text{ and } (q \text{ and } (r \text{ and } s))$ in two steps or in three, and both ways are the same proof. For numbers we learn in school that $(a + b) + c = a + (b + c)$, and nobody is told that there could be a second question. There is one, and here it has a good answer.

But if one allows proofs that take something back, the answer breaks down.

:::try annben
Ann and Ben want to prove $A$ together. Ann has a proof $a$, and Ben has another proof $b$. Ann promises Ben some $C$, and Ben says that he can make an $A$ from every $C$. In truth Ann has no $C$. She thinks: "As soon as he wants to see it, I take it back and give $a$ instead." And Ben thinks: "I take whatever she gives me, do not look at it, and hand over $b$." Which proof of $A$ is this, if one takes the detour over $C$ away?
+++ Ours
It depends on whom one follows first. If one follows Ben, he does not use $C$ at all, so Ann is never asked, and the result is $b$. If one follows Ann, she takes back her promise before anything else happens, and gives $a$.

Both are correct ways of taking the detour away. So if "the same" means "the same without detours", then the joint proof is the same as $a$ and the same as $b$. So $a$ and $b$ would be the same. But they were *any* two proofs of $A$! In the world of proofs that change their mind, this measure makes all proofs of a statement equal.
:::

Yves Lafont pointed this out. One can avoid it by saying exactly who is followed first. But that is a decision, and there are several good ones, and they lead to different answers.

And what about the proofs that people write? There are hundreds of proofs of the theorem of Pythagoras. Some differ only in the letters, others in one clever step, and some have nothing in common except the last line. Everybody who works in mathematics has a feeling for it: "That is really the same proof." Nobody has been able to say exactly what this means. To take away all detours is no help, since what remains is a monster that nobody knows again. And it may be that the detours were the idea.

:::read R:dev.logic.objects.identity.finger-on-the-corner | In how many ways can two things be equal?
If proofs are objects, then the statement "these two are equal" has proofs as well, and one may ask about them too whether they are equal.
:::

# Your turn
@ What can one do with what one is given?

## Four problems

:::try places
**Places and labels.** Write $p^{\times m}$ for "$p$ and $p$ and … and $p$" with $m$ letters, and $p^{+ m}$ for the same with "or". How many proofs have $p^{\times m} \to p^{\times n}$, $p^{+ m} \to p^{+ n}$ and $p^{\times m} \to p^{+ n}$? And $p^{+m} \to p^{\times n}$? Here $m, n \ge 1$.
+++ A hint
For the third one: a label has to be chosen *and* an envelope.
+++ Ours
In the first case for each of $n$ places one of $m$ envelopes is chosen. That makes $m^n$. In the second case for each of the $m$ labels that may come one of $n$ labels is chosen. That makes $n^m$. In the third case one chooses a label and an envelope, $m \cdot n$ ways. In the last one there is one envelope for all places, whatever the label says. So there is one proof.

With $m = n$ the first two are equal, and with $m = 2$, $n = 3$ they are $8$ and $9$.
:::

:::try triple
**Three times not.** Show that "not not not $p$" and "not $p$" are as good as each other: give recipes in both directions. Why does this not work for "not not $p$" and $p$?
+++ A hint
First make a recipe that turns each $p$ into a proof of "not not $p$".
+++ Ours
From an envelope $x$ of the kind $p$ one gets a proof of "not not $p$": take a recipe $h$ that refutes $p$, and give it $x$. Call this recipe $d$. In the same way from "not $p$" one gets "not not (not $p$)".

Now let $t$ be a proof of "not not not $p$", so it makes $\bot$ out of each proof of "not not $p$". To refute $p$: take $x$, make $d(x)$ from it, and give this to $t$.

For "not not $p$" one would have to get an envelope of the kind $p$ out of a recipe that only ever makes $\bot$. The two states of knowledge above show that it is not possible. So one can take two "not" away, but only if one "not" stays.
:::

:::try kays
**How often?** You get a recipe $k$ of the kind $(p \to p) \to p$, which makes an envelope out of each recipe $p \to p$. You have to hand over a $p$. So the statement is $((p \to p) \to p) \to p$. How many straight proofs are there in which $k$ is used exactly $n$ times?
+++ A hint
At the beginning you have no envelope. So you have to use $k$, and for this write a recipe $p \to p$. While you write it, you have an envelope.
+++ Ours
One begins with $k$, and has to give it a recipe: take $y_1$, and hand over … a $p$. Now one has $y_1$, and can hand it over. Or one uses $k$ again: take $y_2$, and hand over … Now one has $y_1$ and $y_2$. So a straight proof uses $k$ some number of times, $n \ge 1$, each time inside the one before, and at the end it hands over one of the envelopes $y_1, \dots, y_n$. So there are exactly $n$ proofs with $n$ uses.
:::

:::piece coinsthree
:::

*The coins for another kind of tree*, in the next problem.

:::try fives
**Another kind of tree.** Now a tree is either empty, or a knot with one tree, or a knot with two trees. So $M = 1 + M + M^2$. A coin on the square $k \ge 1$ may be exchanged for three coins, on $k - 1$, $k$ and $k + 1$, and back. To which square can you bring the coin from the square $1$?
+++ A hint
Calculate as if $M$ were a number. What is $M^2$?
+++ Another hint
Look for weights again.
+++ Ours
From $M = 1 + M + M^2$ one gets $M^2 = -1$, so $M^4 = 1$ and $M^5 = M$. And it is so: one can get from the square $1$ to the square $5$, in twelve moves. So there are recipes that turn one tree of this kind into five, and back.

Weights: now it must be that $w_{k-1} + w_{k+1} = 0$. So $1, 0, -1, 0, 1, 0, \dots$ and $0, 1, 0, -1, 0, 1, \dots$ are two possibilities. They show that from $1$ one can get at most to $1, 5, 9, \dots$
:::

## Still open

David Hilbert had one more problem in his notebook than the twenty-three that he made famous. It was found there only in the year 2000, by Rüdiger Thiele. Hilbert wanted a measure for the simplicity of proofs, and a theory with which one can show of a proof that it is the simplest possible. For this one would have to know when two proofs are the same. There is no answer on which all agree.

A second question can be stated exactly. Take the statements made of letters with "and", "or", "if" and "not" that are true for every choice of true and false. Is there a way of writing proofs, whatever it may look like, in which *each of them has a short proof*, and in which a machine can check quickly whether something is a proof? "Short" means: not longer than some fixed power of the length of the statement. Stephen Cook and Robert Reckhow asked this in the 1970s. Nobody knows.

:::answer 3
**What is a proof, when it is itself an object?** Answer once more. What has become of your first answer?
:::

:::ours
**Our answer.** A proof is a thing with which one can do something. A proof of "and" holds two things, a proof of "or" holds one and tells which, and a proof of "if" is a recipe. The letters are envelopes that nobody opens, so a recipe has to work whatever is in them.

If proofs are things, they can be counted. "If $p$ and $p$, then $p$" has two of them, and "if one can get from $p$ to $p$, then one can get from $p$ to $p$" has one for each whole number. They can be used on each other, and then five words are enough for a number that nobody can write out. They can be made straight, and then one sees what cannot be proved. But the detours are not superfluous. They make proofs short, and they carry the ideas.

Proofs that hand over what they promise cannot decide each question without looking. If one allows a proof to take back what it has said, one gets all of ordinary logic. Then a proof that something exists is a search that gets better with every objection. Only then one must not ask too strictly which proof is which.

So the question has two halves. What a proof is can be said well. When two of them are the same can be said for envelopes, and not yet for the proofs that we love.
:::

:::found
- Statements with one, two, four and infinitely many proofs, and with none
- The whole numbers as the proofs of a single statement, and one question that tells them apart
- Five words that mean a number with $19\,729$ digits
- Detours, why one can take them away, and why one needs them
- States of knowledge, in which "$p$ or not $p$" is not known
- Proofs that change their mind, and a bound for how often
- One tree and seven trees, by a game with coins
- A reason why it is hard to say when two proofs are the same
:::
