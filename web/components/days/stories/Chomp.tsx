import { Divisors, Endless, FromTheEnd, Mirror, NoPattern, OneBite, Stolen } from "../pictures/Chomp";
import { Source, Story, To } from "../Story";

export default function ChompStory() {
  return (
    <Story
      of="chomp"
      title="The stolen answer"
      lead="A bar of chocolate, two players, one poisoned piece. A few lines prove that whoever begins can win. What they should eat first, the proof doesn’t say, and for a bar of any size no short way to find it is known."
      sources={
        <p>
          The game, its inventors and what is known: <Source href="https://www.win.tue.nl/~aeb/games/chomp.html">Andries Brouwer’s page</Source>, <Source href="https://mathworld.wolfram.com/Chomp.html">MathWorld</Source> and <Source href="https://en.wikipedia.org/wiki/Chomp">Chomp</Source>. The bars with three rows: <Source href="https://arxiv.org/abs/2605.23837">Erez Sheiner, 2026</Source>. The board of hexagons, with Hein’s words: <Source href="https://en.wikipedia.org/wiki/Hex_(board_game)">Hex</Source>, <Source href="https://www.rand.org/content/dam/rand/pubs/documents/2015/D1164.pdf">Nash’s report</Source> and <Source href="https://webdocs.cs.ualberta.ca/~hayward/hex/">the solved boards</Source>. The argument and its history: <Source href="https://en.wikipedia.org/wiki/Strategy-stealing_argument">stealing a strategy</Source>. Ken Thompson: <Source href="https://en.wikipedia.org/wiki/Ken_Thompson">his life</Source>.
        </p>
      }
      trust="Taken on trust here: that a full board of hexagons has exactly one winner, Sheiner’s theorem on bars with three rows, which is a preprint, and what is said of the boards of hexagons that computers have settled. The first bites in the pictures, and the two on the bars of eight by ten and six by thirteen, were computed by going through all the shapes that can be left."
    >
      <p>Two people share a bar of chocolate in an unfriendly way. They take turns. Whoever has the turn chooses a piece. They eat it, the rest of its row to the right, and everything below these pieces. The piece in the top left corner is poisoned. Whoever has to take it has lost.</p>

      <OneBite />

      <p>The mathematician David Gale published this in 1974, and Martin Gardner, who had told the readers of his column about it a year before, named it Chomp. You may have played a round above. If you did well, you won, and if you did not, it was your own doing: the page lets you begin, and whoever begins can win. This is so for every whole bar that has at least two pieces, with three rows or with three million.</p>

      <h3>Reading from the end</h3>
      <p>First, why must one of the two be able to win at all? Look at the end of the game. If only the poisoned piece is left, that is bad for whoever has the turn. Now go backwards. A shape is good for whoever has the turn if some bite turns it into a bad one, for then the other player gets the bad one. If every bite leads to a good shape, it is bad.</p>

      <FromTheEnd />

      <p>A bite makes the bar smaller. So when the turn comes to a shape, all the shapes that can follow it have been judged already, and none is left in doubt. There is no luck in this game and no draw. Each bar is either good for whoever has the turn, or bad, and it was so before anybody sat down.</p>
      <p>That is a method too, for somebody with patience. A bar of eight rows of ten can be bitten into 43,757 shapes, counting the whole bar and the poisoned piece alone. A computer judges them all in a moment. With twenty rows of twenty there are more than a hundred thousand million.</p>

      <h3>A theft</h3>
      <p>And yet one can say who wins on a bar with twenty rows of twenty, or of any size, without judging a single shape. Begin with the smallest bite there is: eat only the piece in the corner opposite to the poison. Then one of two things is true.</p>
      <p>Perhaps what is left is bad for me. Then you have begun well, and you will win.</p>
      <p>Or it is good for me. Then I have an answer, a bite that leaves you with a bad shape. But look at my answer. Wherever I bite, everything to the right and below goes with it, and this always includes the corner that you ate before. If the corner had still been there, my bite would have taken it, and the same shape would have been left. So you could have made my bite yourself, at the very beginning.</p>

      <Stolen />

      <p>In both cases there is a first bite that wins. In the first it is the corner, in the second it is the answer that you stole from me. The argument is over, and it is complete. It has not told you which of the two cases you are in, and in the second case it has not told you my answer.</p>

      <h3>A board of hexagons</h3>
      <p>The trick is older than the chocolate. On 26 December 1942 the Danish newspaper <i>Politiken</i> printed a new game by Piet Hein, a poet and mathematician. Two players put stones on a board of hexagons in the shape of a rhombus. Each has two opposite sides and tries to join them by a chain of stones. When the board is full, exactly one of them has succeeded. Today the game is called Hex.</p>
      <p>In 1943 Hein gave a lecture about it, and in his notes one reads that “in contrast to most other games, it can be proved that the first player in theory always can win, that is, if she could see to the end of all possible lines of play”. The proof that people tell today goes back to John Nash, who found the game again at Princeton a few years later, and indicated it in a report of 1952. Suppose that the second player had a sure way to win. Then the first puts a stone anywhere, forgets about it, and from then on plays as if they were the second. (They have to join the other two sides, but the board is symmetrical. Reflected across a diagonal, the sure way of the second player becomes one for the first.) If their plan asks for the very place where the forgotten stone lies, they put another one anywhere and forget that. A stone too many can only help. So both would be sure to win, which is impossible. The second player has no sure way, and in a finite game without draws the first must have one.</p>
      <p>For Hex the search has gone as far as boards with nine rows of nine, where computers have settled for each first stone who wins. With ten rows of ten they have done it for a first stone in the centre. Hein’s own board had eleven rows.</p>

      <h3>Where to bite</h3>
      <p>Some bars give up their secret. If the bar is a square, bite at the piece that touches the poison corner to corner. Two arms of the same length are left, one to the right and one downwards. From now on copy the other player: whatever they eat from one arm, eat as much from the other. You always have an answer, and so it is they who have to take the poison in the end.</p>

      <Mirror />

      <p>With two rows it is easy as well. Always leave the upper row one piece longer than the lower one. Your first bite is then the corner. If the other player shortens the lower row, you shorten the upper one to match. If they bite in the upper row so that both rows have the same length, you take the last piece of the lower one. The bar shrinks with every bite, and one day you leave an upper row of one piece and nothing below. That is the poison.</p>
      <p>With three rows the order ends.</p>

      <NoPattern />

      <p>Gale had looked at all bars with three rows, up to 100 pieces long. Each time exactly one first bite was right, and he asked whether there is ever more than one. There is. Ken Thompson of Bell Laboratories, known for the operating system Unix, and M. Beeler of M.I.T. let computers search, and on a bar with eight rows of ten they found two. A search through other bars finds one with six rows of thirteen, two pieces fewer, that has two as well.</p>
      <p>For three rows Gale’s guess held, and it had to wait for its proof. In May 2026 Erez Sheiner put a paper on the internet that shows, for three rows of any length, that exactly one first bite wins, and that it is never in the top row. It says still more about the pattern in the picture. But a short rule, one that names the bite for a bar of any size as quickly as the mirror does for a square, is not known.</p>

      <h3>The same game with numbers</h3>
      <p>Chomp had been played before Gale, only nobody had seen the chocolate. In 1952 the Dutch mathematician Frederik Schuh described a game of divisors. Take a number, 72 for example. In turn the players name a divisor of it, but not one that is a multiple of a number already named. Whoever has to say 1 has lost.</p>

      <Divisors />

      <p>The number 72 is 2 · 2 · 2 · 3 · 3, so a divisor has up to three twos and up to two threes. That makes four columns and three rows. A number with three different primes would give a block of chocolate instead of a bar, and one with four has no picture that would fit into a room. The theft still works. The number itself is a multiple of each of its divisors, so whatever you name, it goes as well. Whoever begins can win with every number greater than 1.</p>

      <h3>Without a last corner</h3>
      <p>What the theft needs is that corner, the piece that every bite takes along. Let us see what happens without one. Take a bar with two rows that go on to the right for ever. A game on it still ends. The first bite in the upper row leaves a finite bar, and as long as nobody bites there, the lower row only gets shorter.</p>

      <Endless />

      <p>Here the first player loses. A bite in the lower row leaves it with some number of pieces, and the answer cuts the upper row to one piece more. A bite in the upper row leaves two rows of the same length, and the answer takes the last piece of the lower one, or if only one piece is left in each row, that single one below the poison. Each time the upper row is one longer than the lower one, and we know whom that is bad for.</p>
      <p>Give the bar endlessly many rows as well, and the first player wins again, with the mirror. Give it a third direction, a block that fills a corner of space and goes on for ever in three directions, and nobody knows who wins. Gale offered a prize for the answer.</p>
      <p>Mathematicians have argued for more than a century about what it means that something exists. If you want to be <To id="dev.logic.objects.evidence.name-the-numbers">given the thing itself</To>, the theft leaves you with empty hands. You can always find a bite by working backwards from the end of the game, but that can take a long time. If it is enough for you to know that it is there, you know it now for all bars at once. In front of the chocolate both kinds of people have the same trouble. They are to begin, they can win, and they are looking for the bite.</p>
    </Story>
  );
}
