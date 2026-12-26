import { Source, Story, To } from "../Story";

export default function PairStory() {
  return (
    <Story
      of="pair"
      title="“I see it, but I don’t believe it”"
      lead="Two numbers can hide in one without losing anything. The trick on this page is a hundred and fifty years old. It led its inventor to something that he himself could hardly believe, and it leaves a question that nobody can answer."
      sources={
        <p>
          The letter: <Source href="https://en.wikipedia.org/wiki/Georg_Cantor">Georg Cantor</Source>. The code: <Source href="https://en.wikipedia.org/wiki/Pairing_function">pairing functions</Source>. The two professors in Zürich, and what nobody knows: <Source href="https://en.wikipedia.org/wiki/Fueter%E2%80%93P%C3%B3lya_theorem">the theorem of Fueter and Pólya</Source>. Dimension: <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Brouwer/">Brouwer’s life</Source>. Sentences as numbers: <Source href="https://en.wikipedia.org/wiki/G%C3%B6del_numbering">Gödel numbering</Source>. The list that is never complete: <Source href="https://en.wikipedia.org/wiki/Cantor%27s_diagonal_argument">Cantor’s diagonal argument</Source>.
        </p>
      }
      trust="Told here without proof: Brouwer’s theorem on dimension, the theorem of Fueter and Pólya, and what Gödel showed."
    >
      <p>You thought of two numbers, did a small sum, and gave away one number. From this one the page read both. There is no magic in it, and no guessing. Every whole number stands for one pair, and every pair has a number of its own.</p>
      <p>To see it, put the pairs on a board: the first number says how far to go to the right, the second how far to go up. The board has no end on two sides. You can’t count it row by row, since you would never come back from the first row. But you can go along the slanting lines. Start in the corner, (0, 0). Then take the two pairs with the sum 1, then the three with the sum 2, then four, then five. Each line is finite, so every pair has its turn.</p>
      <p>How many pairs come before the line with the sum 5? They are 1 + 2 + 3 + 4 + 5, which is 15. The pair (2, 3) lies on this line, two places after its beginning. So its number is 17. And whoever hears 17 finds the largest such sum that fits, 15, sees 2 left over, and knows the pair. This is all that the conjuror does.</p>

      <h3>As many as before</h3>
      <p>Whoever finds this harmless should look at what has been shown. The board seems to hold endlessly many times as many pairs as there are numbers. And one can hand out the numbers so that no pair goes without and no number is left over. There are <To id="dev.comb.tally.rules.same-number">exactly as many</To>.</p>
      <p>Fractions are pairs too, a number above the line and one below. So all fractions can be put on one list, though between any two of them there are endlessly many others.</p>

      <h3>The letter of 1877</h3>
      <p>Georg Cantor, in Halle, went on to ask about points. A point of a square is given by two numbers as well: how far to the right, how far up. These are numbers with endlessly many digits, 0.3701… and 0.9425… Can such a pair hide in one number, in a single point of a line?</p>
      <p>Weave them. Take the first digit of the one, the first of the other, the second of the one, and so on: 0.39742015… From this the two can be pulled apart again. The method needs a small repair, because some numbers can be written in two ways, as 0.5 and as 0.4999…, but it can be repaired. So a square has no more points than one of its sides. A cube has no more, and neither has a space of any number of dimensions.</p>
      <p>Cantor had been looking for the opposite. In 1877 he sent the proof to his friend Richard Dedekind and wrote, in French: “Je le vois, mais je ne le crois pas.” I see it, but I don’t believe it.</p>
      <p>What was in danger was the word “dimension”. If one number does for two, why do we say that the square has two dimensions? The answer took more than thirty years. Weaving tears neighbours apart: 0.4999 and 0.5000 are close together, and the points that they stand for need not be. Around 1910 L. E. J. Brouwer proved that it can’t be otherwise. No such exchange between spaces of different dimension keeps neighbours together in both directions. Dimension doesn’t count the points. It says how they hang together.</p>

      <h3>What two professors could not find</h3>
      <p>Back to the whole numbers. For the pair <i>x</i>, <i>y</i> the trick calculates half of (<i>x</i> + <i>y</i>)(<i>x</i> + <i>y</i> + 1) and adds <i>x</i>. One may exchange <i>x</i> and <i>y</i>. Is there another formula that gives every pair a number of its own and leaves none out?</p>
      <p>In Zürich, Rudolf Fueter and George Pólya proved in 1923 that among formulas of this kind, in which at most two unknowns are multiplied, there is no other. Their proof needs a deep theorem, a relative of the one that says that no ruler and compass will ever square the circle. For such a simple question that is astonishing, and an easier proof was found only in 2002. And if one allows three, four or more factors? The conjecture is that there is still no other. Nobody has been able to prove it.</p>

      <h3>Everything is a number</h3>
      <p>If two go into one, then so do three: put two into one, and that one with the third into another. So does any list. Give a number to each letter, and a sentence is a list, and so a number. In 1931 Kurt Gödel did it with the sentences of mathematics itself. He used prime numbers for it, but any code would do. Then a statement about numbers could speak about statements, and even about itself. With this he showed that no sensible list of rules is enough to prove all that is true of the whole numbers.</p>
      <p>Your telephone does nothing else all day. A photograph, a song, this page: each is one number, a very long one, together with an agreement on how to read it. <To id="dev.cat.pairing.cantor.one-number-two-answers">What one can and can’t hide in a number</To> is a subject of its own.</p>
      <p>Does everything fit, then? No. Cantor also found what doesn’t. Suppose somebody hands you a list of numbers with endlessly many digits, and says that it is complete. Write down a number whose first digit differs from the first digit of the first, whose second digit differs from the second digit of the second, and so on. Use only threes and sevens, to be safe. This number is not on the list. So there are more such numbers than there are whole numbers, and more than there are sentences. All texts that anybody could ever write fit on one list, and they are too few to give every number a name.</p>
      <p>Two numbers are no secret, once you have told me one. But most numbers will never be told to anybody.</p>
    </Story>
  );
}
