import { Cosine } from "../Cosine";
import { Source, Story, To } from "../Story";

export default function IsleStory() {
  return (
    <Story
      of="isle"
      title="The one point that stays"
      lead="Repeat a step often enough, and you may forget where you began. On this a painter stumbled, a search engine grew rich, and a young man found on a park bench made a theorem of it."
      sources={
        <p>
          Banach: <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Banach/">his life</Source> and <Source href="https://en.wikipedia.org/wiki/Banach_fixed-point_theorem">his theorem</Source>. The picture: <Source href="https://en.wikipedia.org/wiki/Print_Gallery_(M._C._Escher)">Escher’s <i>Print Gallery</i></Source>. The ranking of pages: <Source href="https://en.wikipedia.org/wiki/PageRank">PageRank</Source>.
        </p>
      }
    >
      <p>Unfold a map of a town somewhere in that town, on a bench or on the pavement. One point of the paper now lies exactly on the place that it shows. It is so however you turn the map, and there is never a second point like it.</p>
      <p>To see why, look at the picture above. The small map lies on the island, so it shows itself, lying on the island. And this map in the map shows another one, and so on. Each lies inside the one before and is smaller by the same factor. They leave room for one point in the end, and this point is in the same place on all of them.</p>

      <h3>A key pressed again and again</h3>
      <p>So one finds the point by repeating a step: go to the place on the map that shows where you are now, and then do it again. It makes no difference where one begins. Here is the same thing without a map.</p>

      <Cosine />

      <p>After sixty presses or so you come to 0.739085133, from every start, and stay there. Two people who begin with different numbers get closer to each other with every press, and in the long run by about a third each time. So they can’t end in different places. The number at the end knows nothing of the number at the start. It belongs to the key.</p>

      <h3>The bench in Kraków</h3>
      <p>On a spring evening in 1916 the mathematician Hugo Steinhaus was walking through a park in Kraków when he heard two words that one doesn’t expect there: “Lebesgue measure”. On a bench sat two young men, Stefan Banach and Otto Nikodym, talking about mathematics. Steinhaus joined them, and told Banach of a problem on which he had been stuck. Some days later Banach had the answer.</p>
      <p>Four years after that, Banach handed in his thesis. It was about spaces in which a point may be a whole function, a curve, say, or a film of something that moves, and in which one can still speak of how far two points are apart. In 1922 it was printed, and in it stands the theorem of the map. If a step brings any two points closer together by at least a fixed factor, and if the space has no holes, then the step leaves exactly one point where it is, and repeating it leads there from everywhere.</p>
      <p>In such a space the step can be: take a guess at the whole future of a planet, and correct it by the law of motion. What stays the same under this step is a future that obeys the law. That is why, when the law is tame enough, <To id="dev.ana.contract.picard.one-future">the present allows only one future</To>.</p>

      <h3>Shrinking a little is not enough</h3>
      <p>“By a fixed factor” sounds like small print. It isn’t. Let two walkers on an endless road stand at different places beyond the first milestone. Whoever is at mile <i>x</i> goes on by one part in <i>x</i> of a mile: from 2 to 2½, from 10 to 10⅒. With every step the two come closer together, and yet neither ever arrives. Their steps get shorter without end, and still add up to any distance you like.</p>
      <p>The other half of the small print is about holes. On a map with a pinhole at just the wrong place, the smaller and smaller maps would close in on nothing at all.</p>

      <h3>The white spot</h3>
      <p>In 1956 M. C. Escher drew a young man in a gallery, looking at a print. The print shows a harbour town, and in the town there is a gallery, and in it stands the young man. In the middle of the sheet Escher left a white spot and put his signature on it.</p>
      <p>Nearly fifty years later two mathematicians in Leiden, Bart de Smit and Hendrik Lenstra, asked what belongs there. The picture, drawn out to the end, has to contain itself, turned by about 157.6 degrees and about 22.6 times smaller, and in that copy another one, and so on. They had the spot filled by a computer. One point is left that no pen can draw, since around it everything goes on repeating. It is the point that stays, and Escher had signed beside it.</p>

      <h3>How important is a page?</h3>
      <p>In the 1990s Sergey Brin and Larry Page wanted to know which pages of the web are important. A page is important, they said, if important pages point to it. That is a circle. How can one begin, if one has to know the answer first?</p>
      <p>One begins anywhere. Call all pages equally important. Now let every page hand its importance on to the pages it points to, and mix in a small equal share for everybody. This makes a new list. Do it again with the new list. Two different lists come closer to each other with each round, because at most 85 percent of any difference is handed on. So there is one list that stays as it is, and one gets there from any start.</p>
      <p>For 322 million links it took them 52 rounds. By then, less than three ten-thousandths of the first guess can still be felt. The circle had been harmless all along: the answer was not something to know beforehand, but the only thing that the question leaves alone.</p>

      <h3>Without directions</h3>
      <p>Crumple the map, as long as you don’t tear it, and drop it on another copy of the same map, so that it doesn’t stick out. Still some point lies exactly over itself. That was proved by the Dutchman L. E. J. Brouwer, some years before Banach. But now there may be several such points, and repeating a step need not lead to any of them. The theorem says that there is a point, and doesn’t say where.</p>
      <p>That is the difference between the two, and it goes through all of mathematics: to know that something exists, and to have a way there. The small map on the island has both. Move it wherever you like.</p>
    </Story>
  );
}
