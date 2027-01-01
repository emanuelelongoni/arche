import { HowLong, OneNailLess, Rings, RingsAreNails, ThreeNails, TwoWays } from "../pictures/Nails";
import { Source, Story, To } from "../Story";

export default function NailsStory() {
  return (
    <Story
      of="nails"
      title="There and back"
      lead="Two nails hold a picture, and neither of them can do it without the other. The cord that does this is written with four signs, and it has relatives on a coat of arms and among molecules."
      sources={
        <p>
          The puzzle, its history and all its solutions: E. Demaine, M. Demaine, Y. Minsky, J. Mitchell, R. Rivest and M. Pătraşcu, <Source href="https://arxiv.org/abs/1203.3602">Picture-Hanging Puzzles</Source>. The rings, the coat of arms, the manuscript and the molecules: <Source href="https://en.wikipedia.org/wiki/Borromean_rings">Borromean rings</Source>. The four steps in general: <Source href="https://en.wikipedia.org/wiki/Commutator">Commutator</Source>.
        </p>
      }
      trust="Taken on trust here: that a cord whose row of signs can’t be shortened to nothing doesn’t come off the nails, that the three rings can’t be parted while all three are there, that perfectly round ones can’t be linked in this way, that the last drawing shows these same rings, which was checked by computer, and, about the falling of a picture, that each of the rules described has its cord and that some need very long ones. The wall is an ideal one: the cord slides along itself without catching, and it can’t get over the ends of the nails."
    >
      <p>“If you hang a picture with string looped around two nails, and then remove one of the nails, the picture still hangs around the other nail. Right?” So begins a paper by six computer scientists and mathematicians, and the reader nods. Two nails are safer than one. That is why one uses two.</p>
      <p>In 1997 A. Spivak asked for the opposite: hang the picture on two nails so that it falls as soon as either of them is taken away. The puzzle went from hand to hand, and even reached the newspaper column of Marilyn vos Savant, who was famous for having an answer to every riddle. If you have wound your own cord above, you know that it takes some patience. If you have not, stop here and try.</p>

      <TwoWays />

      <h3>Spelling a cord</h3>
      <p>What makes the right-hand cord so different? It is easier to see if one writes it down. Follow the cord from the left hook of the picture. When it goes over the left nail clockwise, write <i>a</i>. When it goes over it the other way, write <i>a</i><sup>−1</sup>, read “a back”. For the right nail take <i>b</i> and <i>b</i><sup>−1</sup>. The usual cord is spelled <i>a b</i>. The other one is <i>a b a</i><sup>−1</sup> <i>b</i><sup>−1</sup>: over the left, over the right, back over the left, back over the right.</p>
      <p>The spelling forgets how long the loops are and how they lie. It keeps what matters. If a cord goes over a nail and then at once back over the same nail, one can pull that loop off, and nothing has changed for the rest. So <i>a a</i><sup>−1</sup> may be left out wherever it stands, and <i>a</i><sup>−1</sup> <i>a</i> too, and the same goes for <i>b</i>. Nothing else may. If signs are left when nothing more can be taken out, the picture hangs. If none are left, it falls.</p>
      <p>And to pull out a nail is to strike its letter from the row wherever it stands, there and back.</p>

      <OneNailLess />

      <p>With both nails in the wall, no two neighbours in the row undo each other, and the picture hangs. Each letter stands between the other one and its way back, and keeps the two apart. Take one of the letters out, both there and back, and the two signs that are left meet.</p>

      <h3>When the order matters</h3>
      <p>Everything here rests on the order. If one could exchange <i>b</i> and <i>a</i><sup>−1</sup> in the middle of the row, it would become <i>a a</i><sup>−1</sup> <i>b b</i><sup>−1</sup>, and the picture would be on the floor. For many things in life such an exchange is allowed. Walk a hundred steps north and a hundred steps east on a level field, then a hundred south and a hundred west: you are back, and the order was of no importance. With shoes and socks it is of some importance. With a cord round nails there is no rule that lets two neighbours change places.</p>
      <p>Mathematicians have a name for doing one thing, then another, then the first back, then the second back. They call it a commutator, and use it as a measuring instrument. Whatever is left at the end tells how far the two things are from <To id="dev.grp.actions.orbit-counting.commuting">not caring about their order</To>. On the field nothing is left. On the wall the whole picture is.</p>

      <h3>Three nails, and a hundred</h3>
      <p>Once the trick has been spelled, it can be repeated without looking at the wall. Is there a cord for three nails that falls when any one of them is pulled? Treat the whole trick with <i>a</i> and <i>b</i> as if it were a single step, call it <i>x</i>, and play the same game with <i>x</i> and the third nail: <i>x c x</i><sup>−1</sup> <i>c</i><sup>−1</sup>. To go back along <i>x</i> one takes its signs in the opposite order, each of them back.</p>

      <ThreeNails />

      <p>In the same way one gets from three nails to four, and so on. But each new nail more than doubles the cord. For ten nails it goes round 1,534 times. Chris Lusby Taylor saw how to do better: don’t add one nail at a time, but join two halves of the same size. Two nails for the left step and two for the right one need 16 turns, and four and four need 64.</p>

      <HowLong />

      <p>In this way twice the nails take four times as many turns. For 128 nails this gives 16,384 turns, which somebody might manage in a long afternoon. The first method would ask for a number of turns with 39 digits.</p>
      <p>Erik Demaine, the first author of the paper, performs such cords in public. Volunteers stretch out their arms as nails, he winds a rope round them, the audience chooses who is to step back, and the rope falls to the floor. For a lecture in Menomonie, Wisconsin, in 2011 he had forgotten his rope, and did it with a hose of the local fire department.</p>

      <h3>The rings of the Borromei</h3>
      <p>The trick is older than the puzzle. It is carved in stone.</p>

      <Rings />

      <p>The Borromeo family in northern Italy had three rings like these in their coat of arms, and the rings have been called after them. The figure is much older. Three triangles linked in the same way stand on Norse stones of the seventh century, and a shrine in Japan is decorated with the rings. In a French manuscript of the thirteenth century they were an image of the Trinity, inscribed as unity in trinity. The manuscript was lost in a fire in the 1940s, and we know the drawing from a book printed a hundred years before.</p>
      <p>Take away any ring, and the other two lie loosely on each other. No ring is linked with any other one, and all three together can’t be parted. That sounds like the picture on the wall, and it is the same thing. Werner Schwärzler noticed it.</p>

      <RingsAreNails />

      <p>A nail can be thought of as a piece of a very large ring that closes somewhere behind the wall. And the ends of the cord can be tied together, since the picture only kept them in place. One thing the signs don’t tell: where the cord crosses itself, which part lies in front? In the drawing each new stretch lies in front of the earlier ones, as when one winds it by hand. What one has then is three closed loops, of which any two come apart when the third is gone. Read from right to left, the drawing makes a cord for the wall out of three rings.</p>
      <p>There is a surprise in the coat of arms. Michael Freedman and Richard Skora proved in 1987 that rings which hold together in this way can’t all be perfect circles. Whoever makes them of wire has to bend at least one a little, up here and down there. On paper this doesn’t show.</p>
      <p>Chemists have made them as well, where nobody can bend anything by hand. In 1997 a group at New York University built the three rings from strands of DNA, and a few years later a group around Fraser Stoddart in Los Angeles let eighteen parts find each other in a flask and close to three rings in a single step.</p>

      <h3>Any rule you like</h3>
      <p>The six authors went further than anybody had asked. Choose for some nails which groups of them are to bring the picture down when they are pulled together. (With all nails in the wall it hangs, and with none it falls.) With three nails, say, the picture falls when any two are pulled, and not when only one is. Or there are two red and two blue ones, and it falls when both red or both blue ones are out. For every such rule there is a cord. Only one thing has to be respected, and the wall sees to that: if the picture has fallen, pulling another nail doesn’t bring it back.</p>
      <p>For some rules, they also show, every cord is hopelessly long. For the two nails of the beginning four signs are enough. The picture above hangs quietly, on nails that need each other, by a cord that goes there and back.</p>
    </Story>
  );
}
