import { EightBoxes, Letters, MorePeople, OneExchange, TwoKindsOfLuck, TwoPeople } from "../pictures/Boxes";
import { Source, Story, To } from "../Story";

export default function BoxesStory() {
  return (
    <Story
      of="boxes"
      title="The longest loop"
      lead="A hundred people may not speak to each other, and yet they can arrange to be lucky together. How they do it was found by accident, and something like it had once opened a cipher machine."
      sources={
        <p>
          The game, its history and what is known: <Source href="https://en.wikipedia.org/wiki/100_prisoners_problem">The hundred prisoners</Source>. The best plan: E. Curtin and M. Warshauer, <Source href="https://doi.org/10.1007/BF02986999">The locker puzzle</Source>, 2006, as told there. The game of the colours: <Source href="https://www.cs.utexas.edu/~panni/icalp.ps">A. Gál and P. B. Miltersen</Source>, 2003, page 10, and <Source href="https://www.cs.utexas.edu/~panni/list.html">its prize</Source>. Poland and the Enigma: <Source href="https://en.wikipedia.org/wiki/Marian_Rejewski">Marian Rejewski</Source> and <Source href="https://en.wikipedia.org/wiki/Cyclometer">the cyclometer</Source>.
        </p>
      }
      trust="Taken on trust here: that no plan is better than this one, that the chance stays above 30.6 in a hundred for every even number of people who may each open half of the boxes, and what is known about boxes that are empty. The first two are treated in the readings and papers named here."
    >
      <p>A hundred people have the numbers from 1 to 100. In a room stand a hundred closed boxes, numbered too, and in each of them lies a slip with one of the numbers, each number once. Every order of the slips is equally likely. The people go in one by one. Each may open fifty boxes, one after the other, leaves the room exactly as it was, and goes out by another door, without a word or a sign to anybody else. If every single person has seen their own number, all have won. If even one has not, all have lost.</p>
      <p>They may talk before it begins. But what is there to talk about? Whoever opens fifty of a hundred boxes finds their number with the chance ½. If each of them chooses fifty boxes at random, without regard to the others, everybody must be lucky at once, a hundred tosses of a coin and heads each time. That happens in one game out of 1,<wbr />267,<wbr />650,<wbr />600,<wbr />228,<wbr />229,<wbr />401,<wbr />496,<wbr />703,<wbr />205,<wbr />376.</p>
      <p>With a plan they win about three games out of ten.</p>

      <h3>What can’t be improved</h3>
      <p>One part of the pessimism is right. No plan can help anybody to find their own number more often. As long as I have not found my number, it is equally likely to lie in any of the boxes that I have not opened. After fifty different boxes my chance is ½, however cleverly I have chosen.</p>
      <p>What a plan can change is <i>when</i> people are lucky. Take two people and two boxes, and let each open one. If each chooses at random, without regard to the other, they win one game out of four. Now let each open the box with their own number. Either both slips lie at home, or both lie in the other box.</p>

      <TwoPeople />

      <p>So they win every second game. Each of them still fails half of the time, but now they fail together. Nobody has become luckier. The bad luck has been put into the same games, and that makes room for others in which there is none.</p>

      <h3>Let the slips lead you</h3>
      <p>For a hundred people the plan is hardly longer. Open the box with your own number. If there is another number in it, go to the box with that number, and so on.</p>

      <EightBoxes />

      <p>Number 1 in the picture opens box 1 and finds 3, opens box 3 and finds 4, opens box 4 and finds 2, opens box 2 and finds 1. It had to end like this. No number lies in two boxes, so nobody can walk into the middle of their own way. The only box to which a way can return is the one where it began, and what leads there is the slip that this person is looking for.</p>
      <p>The boxes fall into <To id="dev.grp.permutations.cycle-decomposition.eight-shuffles">loops</To>, and everybody walks round their own. You need as many boxes as your loop is long. So the game is decided before the first person has entered: they win if no loop has more than fifty boxes.</p>

      <TwoKindsOfLuck />

      <p>In both halves of the picture, fifty people find their number on average. But look at what never happens with the plan. There is no game in which only two or three fail. If anybody does, there is a loop of at least fifty-one, and all who walk on it fail with them.</p>

      <h3>How long is the longest?</h3>
      <p>How likely is a loop of, say, sixty boxes? Think of one person first. In the first box they find their own number with the chance 1/100. The chance that it happens in the second is 99/100, that they get so far, times 1/99, since 99 boxes are left: again 1/100. So it goes on, and a person’s loop has any length from 1 to 100 with the same chance.</p>
      <p>So on average, over many games, one of the hundred people walks on a loop of sixty. But such people never come alone. They come sixty at a time. So a loop of sixty appears only in one game out of sixty. In a game with a loop of sixty there is no room for a second one, or for any other loop of more than fifty. So the chances of all the long loops can simply be added: 1/51 + 1/52 + … + 1/100, which is a little less than 0.69. In the other games, a little more than 31 in a hundred, everybody wins.</p>
      <p>With more people it hardly gets worse.</p>

      <MorePeople />

      <p>If a million people play with a million boxes, and each may open half of them, they win with a chance of about 0.30685. If each chose at random, they would have to wait for their first win, on average, through a number of games that has 301,030 digits.</p>

      <h3>An exercise for the reader</h3>
      <p>Anna Gál and Peter Bro Miltersen did not set out to invent a riddle. They wanted to know how tightly a computer can pack its data and still find things in it quickly, and in 2003 they showed at a conference that some hopes are vain. On the way there was a game with boxes. Each slip in it is red or blue, by the toss of a coin. The members of a team open boxes, alone, and in the end each must say which colour their own slip has. Whoever has not found it has to guess. At first the two expected that a large team has practically no chance. Then Sven Skyum, a colleague at Aarhus, came to them with the loops, which help whenever there is a slip in every box. They printed the game, and left the plan to their readers as an exercise. The paper was named the best in its part of the conference.</p>
      <p>Three years later Eugene Curtin and Max Warshauer proved that for our game, in which everybody must see their own number, nothing better can be found. But the two had cared about another case, the game of the colours with twice as many boxes as people. Half of the boxes are then empty, and each person may open half of them all. Now a way can end at an empty box, so the loops need no longer take in everybody. Is there still a plan with which the chance that every colour is right doesn’t sink towards zero as the team grows? As far as we know, nobody has decided it.</p>

      <h3>Loops in the ether</h3>
      <p>Seventy years earlier, loops had been a secret of state. In the autumn of 1932 Marian Rejewski, a mathematician of twenty-seven, sat alone in an office of the Polish general staff in Warsaw with messages from the German army. They came from the Enigma, a machine that exchanged letters by means of wheels, and with cables that could be plugged in a hundred thousand million ways. His colleagues were not to know what he was working on.</p>
      <p>At the beginning of each message three letters were sent twice, enciphered differently. So the first letter and the fourth belonged together, though nobody knew what they meant. If a message of the day began with B and had T in the fourth place, Rejewski wrote down that B leads to T. Another gave him the way from T to E, then from E to L, and one from L back to B. With enough messages the whole alphabet fell into loops.</p>

      <Letters />

      <p>Now the cables. They seemed to be the strength of the machine. But all they can do to these loops is <To id="dev.grp.permutations.conjugacy-is-cycle-type.other-names">give other names to the letters</To>. The lengths stay as they are, and they depend on nothing but the wheels. The wheels have 105,456 positions to begin from. Rejewski and his colleagues Jerzy Różycki and Henryk Zygalski had a device built that lit up the letters of a loop, and with its help the lengths for all the positions were written on cards. It took more than a year. From about 1935 they needed only twelve to twenty minutes to find the settings of a day, until the Germans changed a part of the machine in November 1937, and the cards had to be made again.</p>
      <p>Rejewski did not decide how long the loops were, and neither do the hundred people. But there is somebody who can.</p>

      <h3>A friend with two hands</h3>
      <p>Suppose that a friend may go into the room before all others, look into every box, and exchange the slips of two of them, or leave everything as it is. After that the friend may tell nobody anything. How much can two slips do for a hundred people?</p>

      <OneExchange />

      <p>If there is no loop of more than fifty boxes, the friend goes home. If there is one, it is the only one. The friend chooses two boxes on it, the second fifty steps after the first, and exchanges what lies in them. Where two ways used to go on, each now goes on where the other did, and the loop falls into two: one with fifty boxes, and one with the rest, which is fifty at most. Then the hundred go in and follow their slips, and every one of them wins, every time.</p>
      <p>The friend need not tell them which slips it was, or whether any were exchanged at all. But they can work out how often the friend saves them: on average more than twice in three games.</p>
    </Story>
  );
}
