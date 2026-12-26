import { Corner } from "../Corner";
import { Source, Story, To } from "../Story";

export default function SolidStory() {
  return (
    <Story
      of="solid"
      title="Two full turns"
      lead="A box, a football and a molecule of carbon have something in common. Add up what is missing at their corners, and the answer is always 720 degrees. A philosopher found it, and a shipwreck nearly lost it."
      sources={
        <p>
          The manuscript in the river: <Source href="https://en.wikipedia.org/wiki/Descartes_on_Polyhedra">Descartes on polyhedra</Source>. The rule: <Source href="https://en.wikipedia.org/wiki/Angular_defect">Angular defect</Source>. Dürer’s cut-outs and the open question: <Source href="https://en.wikipedia.org/wiki/Net_(polyhedron)">Nets</Source>. The ball of carbon: <Source href="https://en.wikipedia.org/wiki/Buckminsterfullerene">Buckminsterfullerene</Source>. The shells of viruses: <Source href="https://en.wikipedia.org/wiki/Capsid">Capsid</Source>. Gauss and the pizza: <Source href="https://en.wikipedia.org/wiki/Theorema_Egregium">Theorema egregium</Source>.
        </p>
      }
      trust="Told here without proof: that corners, edges and faces always give two, that the five solids can really be built, and Gauss’s theorem."
    >
      <p>Put three pentagons round a point on the table. Each has a corner of 108 degrees, so together they fill 324, and 36 are missing to a full turn. Now close the gap. The cards have to leave the table, and a corner of a solid stands up.</p>
      <p>The gap knows more than one would think. Divide 720 by 36, and you get 20. The solid will have twenty corners, no matter that you have only built the first. Try it with a cube: three squares, 270 degrees, a gap of 90. And 720 divided by 90 is 8.</p>

      <Corner />

      <p>So there can be only five solids of which all faces are the same regular polygon, and all corners alike. With hexagons there is never a gap, and with anything larger, still less.</p>

      <h3>Three days in the Seine</h3>
      <p>Around 1630 René Descartes made some notes on solids. He never printed them. When he died in Stockholm in 1650, his papers were sent home to France. The ship was wrecked on the Seine, and the papers lay in the river for three days. They were fished out and dried. In 1676 the young Leibniz was allowed to copy some of them, and then the original disappeared for good. So did the copy. It was found again in Hanover around 1860.</p>
      <p>In these notes stands the rule. Take any solid without dents, a box, a pyramid, a cut diamond. At each corner add up the angles of the faces, and write down what is missing to a full turn. All that is missing, taken together, is two full turns: 720 degrees.</p>

      <h3>Why it is always two</h3>
      <p>Count in full turns. If a face has <i>n</i> sides, its angles add up to <i>n</i> half turns less one full turn: a triangle has three halves less one, which is a half, and that is 180 degrees. Now add this up over all faces. Every edge belongs to two faces, so the half turns make one full turn for each edge. Then one is taken off for each face. All angles together are therefore as many full turns as there are edges, less the faces.</p>
      <p>To have no gap anywhere, one would need a full turn for each corner. So what is missing is: corners, less edges, plus faces. For the cube that is 8 − 12 + 6 = 2. And it is 2 for every such solid. That was found by Leonhard Euler a hundred years after Descartes, and it seems that Descartes had held it in his hand without looking at it from this side. <To id="dev.geo.motions.solids.three-pentagons">Both ways of seeing it, and the five solids,</To> have a reading of their own.</p>

      <h3>Always twelve</h3>
      <p>An old football is sewn from black pentagons and white hexagons. At each corner there meet a pentagon and two hexagons: 108 + 120 + 120 is 348. The gap is 12 degrees, and 720 divided by 12 is 60. A football has sixty corners.</p>
      <p>In 1985 Harold Kroto, Robert Curl and Richard Smalley, with their students James Heath and Sean O’Brien, shot at carbon with a laser and got a molecule of exactly sixty atoms, much more stable than its neighbours. They asked how sixty atoms could sit together so contentedly, and the answer was the football.</p>
      <p>Balls of this kind can be larger. Suppose that pentagons and hexagons are sewn together, three at every corner. The hexagons may be as many as you like. A corner at which only hexagons meet has no gap. Each corner of a pentagon adds 12 degrees to the gap at its place, and a pentagon has five corners, which makes 60. To come to 720 one needs twelve pentagons. Not eleven, not thirteen. The shells of many viruses follow the same plan, with twelve places of fives among the sixes. Nature has not counted. With fives and sixes there is no other way to close.</p>

      <h3>Spread out evenly</h3>
      <p>And a ball without corners? It has the same two full turns, only spread out evenly. Walk from the North Pole to the equator, along it for a quarter of its length, and back to the Pole. You have walked round a triangle with three right angles. That is 270 degrees, 90 more than on the table. And 90 is an eighth of 720, just as your triangle covers an eighth of the globe.</p>
      <p>So the Earth can’t be drawn on a flat sheet without being pulled about, and an orange skin won’t lie flat. Carl Friedrich Gauss proved in 1827 that one can bend a surface as one likes and never change this quantity at any place. He called the theorem remarkable, and he didn’t say that often. A slice of pizza obeys it: fold it a little along the middle, and its tip can no longer droop, for then it would have to be curved in two directions at once.</p>

      <h3>What the cardboard doesn’t know</h3>
      <p>Albrecht Dürer showed in 1525 how solids can be cut open along their edges and laid flat, as one still does with cardboard boxes. For every solid that anybody has tried, one can choose the cuts so that the pieces hang together in one sheet and nothing lies on top of anything else. Is that always possible, for every solid without dents? Geoffrey Shephard asked this in 1975. Five hundred years after Dürer, nobody knows.</p>
      <p>The sheet above will close, though. You may count the corners. You knew the answer after the first.</p>
    </Story>
  );
}
