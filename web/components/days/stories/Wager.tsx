import { BallsAndCubes, Books, Salt, TwoPurses } from "../pictures/Wager";
import { Source, Story, To } from "../Story";
import { Target } from "../Target";

export default function WagerStory() {
  return (
    <Story
      of="wager"
      title="The debt that is never paid"
      lead="Two people receive the same payments and end up with different amounts. Nobody has cheated. The money comes from something that every child knows about sums, and that stops being true."
      sources={
        <p>
          Cauchy, Dirichlet and Riemann, with Riemann’s own words: <Source href="https://en.wikipedia.org/wiki/Riemann_series_theorem">the rearrangement theorem</Source>. His thesis: <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Riemann/">Riemann’s life</Source>. The crystal: <Source href="https://en.wikipedia.org/wiki/Madelung_constant">Madelung constant</Source>.
        </p>
      }
      trust="Told here without proof: that your purse tends to the natural logarithm of 2, about 0.693, and that the odd parts alone, and the even parts alone, grow beyond every bound. The reading on the head start explains why the friend gets one and a half times as much, and how one steers. Also without proof: that the order can’t matter when the total of all amounts is finite, and what is said of the crystal."
    >
      <p>You are given a euro. You give back half a euro. You are given a third, and give back a quarter, and so on for ever. The amounts get as small as you like, and your purse settles down at a little more than 69 cents.</p>
      <p>Your friend is given and gives back exactly the same amounts. Only, the friend is always given two before giving back one: a euro and a third, then back a half, then a fifth and a seventh, then back a quarter. Nothing is left out. Choose any payment you like, and you can say when each of you will have had it. And yet the friend ends up with almost 1.04 euros, one and a half times as much as you.</p>

      <TwoPurses />

      <h3>Where the money comes from</h3>
      <p>Stop the clock when your friend has given back ten times, and look at both books. To compare them fairly, let you too have given back ten times. All that the friend has given away, you have given away as well. But the friend has received twenty payments, and you only ten. The friend is ahead by the next ten.</p>

      <Books />

      <p>You will get these ten, of course. By then, though, the friend will have had another advance. The later one looks, the smaller are the payments in it, and the more of them there are. After ten rounds the advance has ten payments, and each is more than a fortieth. After a thousand rounds it has a thousand, and each is more than a four-thousandth. So the advance is always worth more than a quarter of a euro. If one calculates it exactly, it comes closer and closer to half of what you end up with, about 34.66 cents. That is the difference.</p>
      <p>Each single debt is paid. The debt as a whole never is. It is handed on for ever, like the head start of somebody who is always the same distance in front.</p>

      <h3>Any amount you like</h3>
      <p>Augustin-Louis Cauchy had pointed at such sums in 1833. Bernhard Riemann, in the thesis with which he became a lecturer at Göttingen, saw how far it goes. What you receive, 1 + ⅓ + ⅕ and so on, would on its own grow beyond every bound. So would what you give back. Between two such supplies you can steer to wherever you want.</p>

      <Target />

      <p>You may never hit your number exactly. But once you have passed it for the first time, you never miss it by more than the last payment that took you across, and the payments of each kind shrink towards nothing. You can never run out of either kind, and every single one has its turn, for you have to change over again and again. So every number is the sum of these same payments, in a suitable order. There is an order too in which your purse grows without end: before each debt that you pay, wait until you have at least a whole euro more than you had before the last. And there is one in which it never settles at all: aim above one euro, then below nothing, and again above one.</p>

      <h3>When the order can’t matter</h3>
      <p>We learn as children that the order of a sum makes no difference. That is true of five numbers and of five million. For a sum without end there is no last term at which one could look back and count everything. There is only a purse, looked at again and again, and what it comes to. Such a sum is a journey, and a journey can depend on the way.</p>
      <p>It doesn’t always. Peter Gustav Lejeune Dirichlet saw in 1837 what makes the difference. Forget who gives and who receives, and add up all amounts that change hands. If that total is finite, no order can do any harm, because sooner or later all the payments still to come, whichever they are, together weigh next to nothing. If it is not finite, although the purse does settle down in the order in which you began, then you are in Riemann’s hands. With ½, ¼, ⅛ and so on you may shuffle as you please. With today’s payments you must <To id="dev.ana.series.rearrangement.the-head-start">look at who gets a head start</To>.</p>

      <h3>A pinch of salt</h3>
      <p>This is not only a game with purses. In a crystal of kitchen salt, sodium and chlorine take turns in all three directions, like the fields of a chessboard with one more dimension. Each has an electric charge, the one kind plus, the other minus. Imagine the crystal without end, and every charge as a point that stays in its place. How much work would it take to pull one of them out and carry it far away, while all the others stay where they are? The six nearest are of the other kind and add to the work. The twelve behind them are of its own kind and take away from it. The next eight add again, and so on through the crystal. The farther away they are, the weaker is each, but on the whole there are more of them.</p>

      <Salt />

      <p>It is a sum of the bad kind, and somebody has to choose an order. Nothing seems more natural than to begin at the middle and take in everything up to a certain distance, in larger and larger balls. In textbooks one can find it done like that. But in 1951 Otto Emersleben showed that these sums never settle. All charges at the same distance are of the same kind. However large the ball has become, there are still layers to come that push the sum up or down by an amount that doesn’t become small.</p>
      <p>If one lets cubes grow in the place of balls, with the chosen charge in the middle and with edges along the rows of the crystal, the sum does settle. If one counts what a single nearest neighbour contributes as 1, it comes to about 1.7476. This number goes into the calculation of the electric part of the energy that holds the salt together.</p>

      <BallsAndCubes />

      <p>The salt has not done any sum. It is we who have to ask in the right order.</p>
      <p>So back to the account book. Before you accept the same payments as your friend, ask one more question. Not how much, and not how many: in what order?</p>
    </Story>
  );
}
