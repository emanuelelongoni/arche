import { Board, Boxes, NotOnTheList, Torn, Weaving } from "../pictures/Pair";
import { Source, Story, To } from "../Story";

export default function PairStory() {
  return (
    <Story
      of="pair"
      title="“I see it, but I don’t believe it”"
      lead="Two numbers can hide in one without losing anything. The trick is about a hundred and fifty years old. Its inventor asked the same about the points of a square, and could hardly believe the answer. And one question about the trick is still open."
      sources={
        <p>
          The letter: <Source href="https://en.wikipedia.org/wiki/Georg_Cantor">Georg Cantor</Source>. The code: <Source href="https://en.wikipedia.org/wiki/Pairing_function">pairing functions</Source>. The two professors in Zürich, and what nobody knows: <Source href="https://en.wikipedia.org/wiki/Fueter%E2%80%93P%C3%B3lya_theorem">the theorem of Fueter and Pólya</Source>. Dimension: <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Brouwer/">Brouwer’s life</Source>. Sentences as numbers: <Source href="https://en.wikipedia.org/wiki/G%C3%B6del_numbering">Gödel numbering</Source>. The list that is never complete: <Source href="https://en.wikipedia.org/wiki/Cantor%27s_diagonal_argument">Cantor’s diagonal argument</Source>.
        </p>
      }
      trust="Told here without proof: Brouwer’s theorem on dimension, the theorem of Fueter and Pólya with the theorem of Lindemann and Weierstrass that they used, that the circle can’t be squared, and what Gödel showed."
    >
      <p>You thought of two numbers, did a small sum, and gave away one number. From this one the page read both. There is no magic in it, and no guessing. Every whole number stands for one pair, and every pair has a number of its own.</p>
      <p>To see it, put the pairs on a board: the first number says how far to go to the right, the second how far to go up. The board has no end on two sides. You can’t count it row by row, since you would never come back from the first row. But you can go along the slanting lines. Start in the corner, (0, 0). Then take the two pairs with the sum 1, then the three with the sum 2, then four, then five. On each line begin at the top left, where the first number is 0, and go one step to the right and one down at a time. Each line is finite, so every pair has its turn.</p>

      <Board />

      <p>How many pairs come before the line with the sum 5? They are 1 + 2 + 3 + 4 + 5, which is 15. The pair (2, 3) lies on this line, two places after its beginning. So its number is 17. And whoever hears 17 finds the largest such sum that fits, 15, sees 2 left over, and knows the pair. This is all that the conjuror does.</p>

      <h3>As many as before</h3>
      <p>Whoever finds this harmless should look at what has been shown. The board seems to hold endlessly many times as many pairs as there are numbers. And one can hand out the numbers so that no pair goes without and no number is left over. There are <To id="dev.comb.tally.rules.same-number">exactly as many</To>.</p>
      <p>A fraction is given by a pair too, a number above the line and one below. Go through all pairs, leave out those with a zero below, take each fraction with plus and with minus, and skip what you have had before, such as 2/4 after 1/2. So all fractions can be put on one list, though between any two different ones there are endlessly many others.</p>

      <h3>The letter of 1877</h3>
      <p>Georg Cantor, in Halle, asked the same about points. A point of a square is given by two numbers as well: how far to the right, how far up. These are numbers with endlessly many digits, 0.3701… and 0.9425… Can such a pair hide in one number, in a single point of a line?</p>
      <p>Weave them. Take the first digit of the one, the first of the other, the second of the one, and so on: 0.39742015… From this the two can be pulled apart again. Two things need care. Some numbers can be written in two ways, as 0.5000… and as 0.4999…; then always take the one with the zeros. And at the far edges of the square a number is 1, which has no place behind the point; if you want the edges too, halve both numbers before you weave, and double them after you have pulled them apart. Now different points of the square always go to different points of the side. So a square has no more points than one of its sides. A cube has no more either, and one can go on in this way to four dimensions, five, or any finite number.</p>

      <Weaving />

      <p>In 1877 Cantor wrote to his friend Richard Dedekind that the points of such figures and those of a line can be matched one to one. He said of it, in French: “Je le vois, mais je ne le crois pas.” I see it, but I don’t believe it.</p>
      <p>What was in danger was the word “dimension”. If one number does for two, why do we say that the square has two dimensions? Weaving tears neighbours apart. Leave the far edges out again, so that nothing is halved. The number 0.4999 is woven from 0.49 and 0.99, the number 0.499999 from 0.499 and 0.999, and so on. These numbers come as close to 0.5 as you like, and their second threads come close to 1. But the second thread of 0.5 itself is 0. For a line and a square one sees quickly that no one-to-one exchange can keep neighbours together in both directions. Take one inner point away, and the line falls into two pieces, while the square without a point still hangs together. For all dimensions the answer took more than thirty years. Around 1910 L. E. J. Brouwer proved that no such exchange exists between any two spaces of different finite dimensions. Dimension doesn’t count the points. It says how they hang together.</p>

      <Torn />

      <h3>What two professors could not find</h3>
      <p>Back to the whole numbers. For the pair <i>x</i>, <i>y</i> the trick calculates half of (<i>x</i> + <i>y</i>)(<i>x</i> + <i>y</i> + 1) and adds <i>x</i>. One may exchange <i>x</i> and <i>y</i>. Is there another formula of this simple kind that gives every pair a number of its own and leaves none out?</p>
      <p>In Zürich, Rudolf Fueter and George Pólya answered this in 1923 for all formulas that are built from <i>x</i>, <i>y</i>, <i>x</i>², <i>xy</i>, <i>y</i>² and fixed numbers by adding and by multiplying with fixed numbers. There are these two and no more. Their proof uses a deep theorem, from which it also follows that ruler and compass will never square the circle. For such a simple question that is astonishing. Maxim Vsemirnov published elementary proofs in 2001. And if one allows <i>x</i>³, <i>x</i>²<i>y</i> and higher powers? The conjecture is that there is still no other. As far as we know, nobody has been able to prove it.</p>

      <h3>Everything is a number</h3>
      <p>If two go into one, then so does any finite list. Let the empty list have the number 0. To put a number in front of a list, pair it with the number of the list, and add 1. To read the list again, take 1 away, undo the pair, and go on until you come to 0. Take an alphabet that is finite, or whose letters can be put on a list, and give each letter a number of its own. Then a sentence is a list, and so a number. In 1931 Kurt Gödel did it with the sentences of mathematics itself. He used prime numbers for it. Other codes do as well, if one can calculate with them what is done to the signs. Then a statement about numbers could speak about statements, and even about itself. This is the way to a famous result. Take any system of rules that proves nothing false, that is strong enough for simple arithmetic, and in which a machine could check whether something is a proof. Then something is true of the whole numbers that the system can’t prove.</p>

      <Boxes />

      <p>Your telephone does nothing else all day. A photograph, a song, this page: each is one number, a very long one, together with an agreement on how to read it. <To id="dev.cat.pairing.cantor.one-number-two-answers">What one can and can’t hide in a number</To> is a subject of its own.</p>
      <p>Does everything fit, then? No. Cantor also found what doesn’t. Suppose somebody hands you a list of numbers with endlessly many digits, and says that it is complete. Write down a number whose first digit differs from the first digit of the first, whose second digit differs from the second digit of the second, and so on. Use only threes and sevens, to be safe. This number is not on the list. So there are more such numbers than there are whole numbers, and more than there are sentences. All finite texts in such an alphabet fit on one list. So whatever language of this kind you agree on, it has too few names to give one to every such number.</p>

      <NotOnTheList />

      <p>Two numbers are no secret, once you have told me one. But most numbers will never be told to anybody.</p>
    </Story>
  );
}
