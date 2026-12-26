---
id: dev.chem.shapes.third-change.three-bottles
title: Which of three bottles holds which molecule?
status: draft
commission: the reading "third-change" of the inquiry "count-isomers" in docs/proposals/levels
checks: dev.chem.shapes.third-change.three-bottles/checks/
mathematics: dev.chem.shapes.third-change.three-bottles/mathematics.yaml
assumes: []
---

Three bottles stand on a shelf. In the first are colourless crystals, which melt at $89$ degrees. In the second is a liquid, nearly twice as heavy as water, which turns solid in the cold and melts again at $-1$ degree. In the third is another heavy liquid, which is still liquid at $-20$ degrees. Take them apart into their elements, and you get [the same from all three][^same]: for every six atoms of carbon there are four of hydrogen and two of bromine.

[^same]: *Measured,* and read in the original: Wilhelm Körner's paper on the places in the aromatic compounds, 1874, in [the reprint of 1910](https://archive.org/details/KoernerLaDeterminazione), pages 152 to 154. The substances are the three dibromobenzenes.

So the molecules in the three bottles are made of the same atoms, but the atoms must sit differently. Nobody could see a molecule then. And yet in 1874 it was known, for each of the three bottles, where the two atoms of bromine sit.

:::write guess short | A guess
How could one find out such a thing with flasks, a thermometer and patience? Write down your first idea, even if it seems hopeless.
:::

It was done by counting bottles.

## Six equal places

Benzene has six atoms of carbon and six of hydrogen. One can take away a hydrogen and put a bromine in its place. Whoever does this gets [always the same substance][^equal], and never two different ones. So we assume that the six places of the hydrogens are equal: from each of them the molecule looks the same.

[^equal]: This is a claim about all ways to make it, and it is not obvious. Körner said that it had to be proved before anything else, and referred to his own experiments of 1869.

The simplest picture with this property is a regular hexagon, with one place at each corner. We take this picture as a trial and see how far it carries.

:::pause
Now change two of the six places in the same way. How many different molecules can come out, if one may turn the hexagon and turn it over?
+++
Three. The two places are neighbours, or there is one place between them, or they are opposite. Any two neighbours can be turned into any other two, and so with the other kinds.
:::

[Three pairs][^pairs], and three bottles on the shelf. That fits well. But which bottle holds which pair? The melting points do not tell.

[^pairs]: ![pairs]
  Neighbours, one between, opposite. Today they are called *ortho*, *meta* and *para*. In Körner's paper the same words stand for other pairs: his *para* has one place between, his *meta* are the neighbours, his *ortho* are opposite.

## Change a third place

Körner's idea was to go one step further. Take one of the bottles, and put a third atom of bromine into the molecule. There are four places left for it. Do they all lead to the same substance?

:::pause
Let the first two be at the places $1$ and $3$ of the ring, with the place $2$ between them. The third can go to $2$, $4$, $5$ or $6$. Which of these give the same molecule?
+++
Only $4$ and $6$. Fold the ring over along the line [through $2$ and $5$][^left]. This exchanges $1$ with $3$ and $4$ with $6$. The place $2$ lies between the two bromines, the place $5$ is far from both, and $4$ and $6$ have one bromine as a neighbour. So there are three products.
:::

[^left]: ![left]
  The two filled places are taken. The letters show which of the others lead to the same product.

Do the same for the two other pairs, and you have the whole method.

:::atom chem.shapes.third-change | What a third change tells
Six equal places stand round a ring. Change two of them equally, and then one more. From the neighbours come two different products, from the pair with one place between three, and from the opposite pair one. It makes no difference whether the third change is equal to the first two or not.
:::

:::atom chem.shapes.third-change.proof | Look at the places that are left
Which ways to turn the ring, or to turn it over, take the pair to itself? For the neighbours $1$ and $2$ there is one, beside doing nothing: it exchanges $1$ with $2$, $3$ with $6$ and $4$ with $5$. So there are two kinds of places left. For $1$ and $3$ it is the fold through $2$ and $5$, with three kinds. For the opposite places $1$ and $4$ there are three such ways, and they take any of the four other places to any other.

Three equal bromines could still make two of these products the same. They do not. Go once round the ring and count the steps between the bromines: $1,1,4$ or $1,2,3$ or $2,2,2$. The products from one pair always have different steps.
:::

So one has only to count what comes out. The bottle that gives three products holds the pair with one place between. Two mean neighbours, and one means opposite.

::drills kinds

Is it really so easy?

## What comes out and what one finds

Out of the flask comes a mixture. The products in it are not equally frequent: at some places the new atom goes in readily, at others hardly ever. The chemist separates the mixture, and what is there in very small amounts is easily lost in the washing water.

:::pause no
From one bottle you have found two products. Does this show that it holds the neighbours?
+++
It shows that it does not hold the opposite pair, because that can give only one. But it may be the pair with one place between, and you have overlooked the third product.
:::

This is the point on which the whole argument turns. *What was found, exists. What was not found, may have been overlooked.* The numbers $2$, $3$, $1$ say how many products are possible, and an experiment says only how many there are at least. Can one still be sure?

:::atom chem.shapes.found | What was found decides, what is missing does not
The three bottles hold the three pairs, one each. From each bottle at least one product was found, and some may have been overlooked. Then the findings leave only one way to name the bottles exactly if three products were found from one of them and two from another.
:::

:::write enough short | Why is this enough?
Three products were found from the bottle $A$, two from $B$ and one from $C$. Why are now all three known, although a product of $C$ could have been overlooked?
+++
Only the pair with one place between gives three products, so $A$ is this pair. Of the two pairs that are left only the neighbours give two, so $B$ holds them. And the third pair must be in $C$, because each pair is in one bottle. Nothing was concluded from what is missing.
:::

::drills findings

## On the bench

Here are three bottles, filled at random for you. Names of substances you will not find on them. You have fourteen portions to spend. For each test you choose a bottle and how finely you separate what comes out. You then get a list of the products that were found, with their melting points. Your thermometer is not perfect, and products that come in small amounts are hard to clean. An impure substance [melts too low][^mixed].

[^mixed]: This was the way to recognise a substance for more than a century. Mix a little of each of two samples and melt the mixture. If both are the same substance, it melts as before. If not, it melts lower than either of them.

Plan first. Strike out a line if you do not trust it, but say why. When you have written down your result, the case opens and shows what was in the bottles. "Not yet" is an honest answer, and sometimes the only right one.

::live bottles

:::write lab short | After the bench
How did you spend the portions? On which finding does each of your three names rest: on something that you found, or on something that you did not find?
:::

## What Körner found

Körner used the nitro group as the third change. That is a different label from the bromine, and we know that the numbers stay the same. [This is what he had][^table].

| the bottle | with nitric acid | another way |
|---|---|---|
| crystals, $89.3°$ | one product, melting at $85.4°$ | |
| liquid, melts at $-1°$ | two products, the main one melting at $57.8°$ | |
| still liquid at $-20°$ | two products, $61.6°$ and $82.6°$ | a third, $104.5°$ |

[^table]: *Measured,* read in the original, page 154. He could not yet give a melting point for the second product in the second line. A footnote says that it was separated and described later.

The third line is the interesting one. Whoever only counts what nitric acid gives finds two and two, and cannot tell the liquids apart. The third product does not form in this way in an amount that he could find. But Körner had made a nitro compound by a detour, which melts at $104.5$ degrees, and he [took the nitro group out again][^back]. What remained was the third liquid, with the same boiling point, the same weight, and the same behaviour towards nitric acid. So this product belongs to the third bottle too, although the direct way does not lead to it.

[^back]: He assumed that a group that goes in takes the place of the one that comes out, and that the others stay where they are. In reactions like these he found that this holds. It is not true of every reaction.

:::pause
Three from the third bottle, two from the second, one from the first. Which molecule is in which bottle?
+++
The third holds the pair with one place between, the second the neighbours. So the crystals must be the molecules with the two bromines opposite each other. This is still what we say today.
:::

He did not stop there. He made the three substances with three bromines as well, and asked from which bottles each of them [can be made][^reverse]. All ways led to the same names. In this work he described more than a hundred new substances.

[^reverse]: The product with the steps $1,2,3$ can be made from all three pairs, the one with the steps $1,1,4$ from two of them, and the one with the steps $2,2,2$ from one only. So the number tells the places here too.

:::recall guess
This was your first idea.
:::

## Where this ends

:::write whole-proof proof | When is it enough? With nothing in front of you
Three bottles hold the three pairs, one each. They can give two, three and one products. From the bottles $a$, $b$ and $c$ products were found, at least one from each. Prove that only one way to name the bottles fits exactly if $a$, $b$, $c$ are $3$, $2$ and $1$ in some order.
+++ hint
If the numbers are not these, two names can be exchanged. Which two?
+++
No bottle can have given more products than its pair allows. So one of the numbers is at most $1$, another at most $2$ and the third at most $3$.

Let them be $3$, $2$ and $1$. Only the pair with one place between allows three, so the first bottle is known. Of the two others only the neighbours allow two, so the second is known, and the third is what is left.

Now let them be different. If no number is $3$, the bottle with the neighbours and the one with the pair with one place between have given at most two each. Their names can be exchanged, and it still fits. If one number is $3$ and the others are $1$, the names of these other two can be exchanged. So at least two ways fit.
:::

We used the hexagon only for one thing: to say which places can be taken to which. Would another shape with six equal places have given other numbers? [This question](/read/dev.chem.shapes.six-alike.ladenburgs-prism) was asked at once.

## What this rests on

| | |
|---|---|
| **Assumed** | The six places of benzene are equal, and they can be exchanged as the corners of a hexagon can. A new group takes the place of the one that leaves. Each bottle holds one kind of molecule, and the three are different. |
| **Follows** | The numbers two, three and one, and that three and two found are enough. |
| **Measured** | The melting and boiling points, and that the products are different substances. |
| **Calculated** | On the bench only the counting is chemistry. The amounts and the melting points are invented. |
| **Ends where** | places are not equal, or atoms move to another place during a reaction. |

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- If two things cannot be told apart by looking, do the same to both and count what comes out.
- Count places up to symmetry: what leaves the pair as it is sorts the places that are left.
- What was found is a lower bound. Build the argument so that it needs nothing else.
- If the direct way gives too little, go backwards from the product.
:::

## Problems

:::write cups short | Seven places
Suppose that a molecule had a ring of seven equal places. How many pairs are there, and how many products does each give after a third change? Could Körner's method have told the pairs apart?
+++ hint
The distance along the ring is $1$, $2$ or $3$. Each pair is left unchanged by exactly one fold.
+++
There are three pairs, with the distances $1$, $2$ and $3$. In a ring of seven every fold fixes one place and exchanges the six others in pairs. The fold that exchanges the two changed places fixes one of the five others and exchanges the other four in two pairs. So there are three kinds of places left, for each of the three pairs. Every bottle gives three products if the third change is different from the first two. The method tells nothing apart. For a ring of six it works because the three pairs have different symmetries.
:::

::problem x.chem.shapes.nitro
