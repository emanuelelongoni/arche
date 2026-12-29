import { Corner } from "../Corner";
import { Eighth, Football, Net, Pizza, TwoDiscs } from "../pictures/Solid";
import { Source, Story, To } from "../Story";

export default function SolidStory() {
  return (
    <Story
      of="solid"
      title="Two full turns"
      lead="A box, a football of flat pieces and a cage of carbon atoms have something in common. Add up what is missing to a full turn at their corners, and the answer is always 720 degrees. A philosopher found it, and a shipwreck nearly lost it."
      sources={
        <p>
          The manuscript in the river: <Source href="https://en.wikipedia.org/wiki/Descartes_on_Polyhedra">Descartes on polyhedra</Source>. The rule: <Source href="https://en.wikipedia.org/wiki/Angular_defect">Angular defect</Source>. Dürer’s cut-outs and the open question: <Source href="https://en.wikipedia.org/wiki/Net_(polyhedron)">Nets</Source>. The ball of carbon: <Source href="https://en.wikipedia.org/wiki/Buckminsterfullerene">Buckminsterfullerene</Source>. The shells of viruses: <Source href="https://en.wikipedia.org/wiki/Capsid">Capsid</Source>. Gauss and the pizza: <Source href="https://en.wikipedia.org/wiki/Theorema_Egregium">Theorema egregium</Source>.
        </p>
      }
      trust="Told here without proof: that for every solid without dents, and for every net of faces drawn on a ball, corners less edges plus faces are two; that the angles at a corner of a solid without dents are less than a full turn; that each of the five solids can be built, and in one way only, apart from its size; that triangles, squares and hexagons tile the plane; Gauss’s theorem; and that a round ball is curved by two full turns in all, of which a triangle takes the part by which its angles exceed two right angles."
    >
      <p>Put three equal regular pentagons round a point on the table. Each has corners of 108 degrees, so together they fill 324, and 36 are missing to a full turn. Now close the gap. The cards have to leave the table, and a corner of a solid stands up.</p>
      <p>The gap knows more than one would think. Suppose that you go on, and make every corner like the first. Divide 720 by 36, and you get 20. The solid will have twenty corners, and you know it when you have built only one. Try it with a cube: three squares, 270 degrees, a gap of 90. And 720 divided by 90 is 8.</p>

      <Corner />

      <p>At least three cards must meet at a corner, and they must leave a gap. The smallest angle that a regular card can have is 60 degrees, so there are never more than five. Three hexagons leave no gap, and with anything larger it is worse. So there are only five kinds of corner, and each belongs to one solid. These five are all the solids without dents of which all faces are the same regular polygon, and all corners alike.</p>

      <TwoDiscs />

      <h3>Three days in the Seine</h3>
      <p>Around 1630 René Descartes made some notes on solids. He never printed them. When he died in Stockholm in 1650, his papers were sent home to France. The ship was wrecked on the Seine, and the papers lay in the river for three days. They were fished out and dried. In 1676 the young Leibniz was allowed to copy some of them, and then the original disappeared for good. So did the copy. It was found again in Hanover around 1860.</p>
      <p>In these notes stands the rule. Take any solid without dents, a box, a pyramid, a cut diamond. At each corner add up the angles of the faces, and write down what is missing to a full turn. All that is missing, taken together, is two full turns: 720 degrees.</p>

      <h3>Why it is always two</h3>
      <p>Count in full turns. If a face has <i>n</i> sides, its angles add up to <i>n</i> half turns less one full turn: a triangle has three halves less one, which is a half, and that is 180 degrees. Now add this up over all faces. Every edge belongs to two faces, so the half turns make one full turn for each edge. Then one is taken off for each face. All angles together are therefore as many full turns as there are edges, less the faces.</p>
      <p>To have no gap anywhere, one would need a full turn for each corner. So what is missing is: corners, less edges, plus faces. For the cube that is 8 − 12 + 6 = 2. And it is 2 for every such solid. More than a hundred years after Descartes, Leonhard Euler stated this in so many words. It follows easily from what Descartes had written, and people still argue about how much of it he saw. <To id="dev.geo.motions.solids.three-pentagons">Both ways of seeing it, and the five solids,</To> have a reading of their own.</p>

      <h3>Always twelve</h3>
      <p>The classic football is sewn from black pentagons and white hexagons. Blown up, its pieces are curved. Build it from flat regular pieces instead. At each corner there meet a pentagon and two hexagons: 108 + 120 + 120 is 348. The gap is 12 degrees, and 720 divided by 12 is 60. This football has sixty corners.</p>

      <Football />

      <p>In 1985 Harold Kroto, James Heath, Sean O’Brien, Robert Curl and Richard Smalley shot at carbon with a laser, and among the clusters of atoms that came out there were strikingly many with exactly sixty. How could sixty atoms sit together? They proposed a cage in the shape of the football, and they were right.</p>
      <p>Balls of this kind can be larger. Suppose that a ball is covered with pentagons and hexagons, three at every corner. They may be bent and uneven, for we only count. Give each corner of a pentagon 108 degrees and each corner of a hexagon 120, as if they were regular. Euler’s rule makes the count come out at 720 all the same. Three hexagons leave no gap. Each corner of a pentagon adds 12 degrees, and a pentagon has five corners, which makes 60. To come to 720 one needs twelve pentagons. Not eleven, not thirteen. The number of hexagons drops out. The shells of many viruses follow the same plan, with twelve groups of five among groups of six. Nature has not counted. With fives and sixes, three at a corner, there is no other way to close.</p>

      <h3>Spread out evenly</h3>
      <p>And a perfectly round ball, without corners? It has the same two full turns, only spread out evenly. Walk from the North Pole to the equator, along it for a quarter of its length, and back to the Pole. You have walked round a triangle with three right angles. That is 270 degrees, 90 more than on the table. And 90 is an eighth of 720, just as your triangle covers an eighth of the globe.</p>

      <Eighth />

      <p>So the Earth can’t be drawn on a flat sheet without being pulled about, and an orange skin won’t lie flat. Carl Friedrich Gauss proved in 1827 that one can bend a smooth surface, and as long as one doesn’t stretch or squeeze it, this curvature stays the same at every place. He called the theorem remarkable. It helps with a slice of pizza. The slice was flat, and dough doesn’t like to be stretched. Bend it gently, like a piece of a pipe that runs from the crust to the tip. Across the pipe it is curved, and along the pipe it is straight. As long as the bend across is the strongest one, the direction square to it has to stay straight. That helps to hold up the tip.</p>

      <Pizza />

      <h3>What the cardboard doesn’t know</h3>
      <p>Albrecht Dürer showed in 1525 how solids can be cut open along their edges and laid flat, as one still does with cardboard boxes. The pieces should hang together in one sheet, and none should lie on top of another. No solid without dents is known for which this can’t be done. Is it always possible? Geoffrey Shephard asked this in 1975. Five hundred years after Dürer, the question is still open.</p>

      <Net />

      <p>The sheet of twelve pentagons at the top of the page will close, though. You may count its corners. You knew the answer after the first.</p>
    </Story>
  );
}
