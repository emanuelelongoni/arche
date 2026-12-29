import { Cosine } from "../Cosine";
import { Source, Story, To } from "../Story";

export default function IsleStory() {
  return (
    <Story
      of="isle"
      title="The one point that stays"
      lead="Repeat a step often enough, and you may forget where you began. On this a printmaker stumbled, a search engine grew rich, and a young man found on a park bench made a theorem of it."
      sources={
        <p>
          Banach: <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Banach/">his life</Source> and <Source href="https://en.wikipedia.org/wiki/Banach_fixed-point_theorem">his theorem</Source>. The picture: <Source href="https://en.wikipedia.org/wiki/Print_Gallery_(M._C._Escher)">Escher’s <i>Print Gallery</i></Source>. The ranking of pages: <Source href="https://en.wikipedia.org/wiki/PageRank">PageRank</Source>.
        </p>
      }
      trust="Banach’s theorem is proved in the reading on repeating a step. Taken on trust here are Brouwer’s theorem, the conditions under which the step for the planet works, the speed with which the key “cos” closes in, the reconstruction of Escher’s print, and the 52 rounds that Brin and Page reported."
    >
      <p>Unfold a map of a town on a bench in that town. Let the map be a true copy at a smaller scale, let it lie flat, and let the whole sheet lie inside the area that it shows. Then one point of the paper lies exactly on the place that it stands for. It is so however you turn the map, and there is never a second point like it.</p>
      <p>To see why, look at the picture above. A small map lies on a large one that shows the same island, and it doesn’t stick out. Everything on the large map is on the small one too, so draw there a still smaller map in the same position, and on that one another, and so on. Each lies inside the one before and is smaller by the same factor. They leave room for one point in the end, and this point is in the same place on all of them.</p>

      <h3>A key pressed again and again</h3>
      <p>So one finds the point by repeating a step: from a point of the large map go to the same point of the small one, look what the large map shows there, and do it again. It makes no difference where one begins. Here is the same thing without a map.</p>

      <Cosine />

      <p>After sixty presses or so the display shows 0.739085133, from every start, and keeps showing it. Think of two people who press the key with different numbers, and leave the rounding aside. As long as their numbers differ, the gap between them gets smaller with every press, and in the long run by about a third each time. So they can’t end in different places. The number at the end knows nothing of the number at the start. It belongs to the key.</p>

      <h3>The bench in Kraków</h3>
      <p>On a spring evening in 1916 the mathematician Hugo Steinhaus was walking through a park in Kraków when he heard two words that one doesn’t expect there: “Lebesgue measure”. On a bench sat two young men, Stefan Banach and Otto Nikodym, talking about mathematics. Steinhaus joined them, and told Banach of a problem on which he had been stuck. A few days later Banach had the main idea.</p>
      <p>Four years after that, Banach handed in his thesis. It was about spaces in which a point may be a whole function, a curve, say, or a film of something that moves, and in which one can still speak of how far two points are apart. In 1922 it was printed, and in it stands the theorem of the map. It asks two things. The step has to stay in the space and bring any two points closer together by at least a fixed factor. And the space, which must not be empty, has to be without gaps: whenever points crowd together more and more closely, there is a point of the space that they close in on. Then the step leaves exactly one point where it is, and repeating it leads there from everywhere.</p>
      <p>In such a space the step can be: take a guess at the path of a planet for a short time from now, and correct it by the law of motion. We know where the planet is now, how fast it moves and in which direction, and nothing is about to collide. What stays the same under this step is a path that obeys the law. That is why, when the law is tame enough, <To id="dev.ana.contract.picard.one-future">the present allows only one future</To>.</p>

      <h3>Shrinking a little is not enough</h3>
      <p>“By a fixed factor” sounds like small print. It isn’t. Let two walkers on an endless road stand at different places beyond the first milestone. Whoever is at mile <i>x</i> goes on by one part in <i>x</i> of a mile: from 2 to 2½, from 10 to 10⅒. With every step the two come closer together, and yet neither ever arrives. Their steps get shorter without end, and still add up to any distance you like.</p>
      <p>The other half of the small print is about gaps. Take a disc from which the centre has been removed, and let the step move every point halfway along the straight line to the missing centre. The step never leaves the disc, and any two points come closer by half. But they all close in on the one point that isn’t there.</p>

      <h3>The white spot</h3>
      <p>In 1956 M. C. Escher drew a young man in a gallery, looking at a print. The print shows a harbour town, and in the town there is a gallery, and in it stands the young man. In the middle of the sheet Escher left a white spot and put his signature on it.</p>
      <p>Nearly fifty years later two mathematicians in Leiden, Bart de Smit and Hendrik Lenstra, asked what belongs there. In their reconstruction, in which Escher’s twist is made exact, the picture contains itself, turned by about 157.6 degrees and about 22.6 times smaller, and in that copy another one, and so on. They had the spot filled by a computer. One point is left of which the copies say nothing, since around it everything goes on repeating, smaller and smaller. It is the point that stays, and Escher had put his signature there.</p>

      <h3>How important is a page?</h3>
      <p>In the 1990s Sergey Brin and Larry Page wanted to know which pages of the web are important. A page is important, they said, if important pages point to it. That is a circle. How can one begin, if one has to know the answer first?</p>
      <p>One begins anywhere. Call all pages equally important, and let their shares add up to one. Now let every page divide its share equally among the pages it points to, or among all pages if it points to none. Of what each page receives take 85 percent, and hand out the other 15 percent in equal parts to everybody. This makes a new list. Do it again with the new list. Take any two lists and add up by how much they differ, page by page: after a round this sum is at most 85 percent of what it was. So there is one list that stays as it is, and one gets there from any start.</p>
      <p>For 322 million links they reported 52 rounds. By our reckoning, with 85 percent, the distance from the final list is then at most about two ten-thousandths of what it was at the beginning. The circle had been harmless all along: the answer was not something to know beforehand, but the only thing that the question leaves alone.</p>

      <h3>Without directions</h3>
      <p>Crumple the small map, without tearing it, and drop it on the large one, so that it doesn’t stick out. Nothing changes: folds in the paper only bring its points closer together, so there is still one point that lies above its own place, and one still finds it by repeating the step.</p>
      <p>Now print the small map on rubber. Bend it and stretch it as you like, without a tear, and only see to it that it doesn’t stick out. Still some point of it lies exactly above the same point of the large map. That follows from a theorem that the Dutchman L. E. J. Brouwer proved some years before Banach. But now there may be many such points: stretch the rubber evenly until it is as large as the large map, lay every feature on its counterpart, and all points stay. And repeating a step need not lead to any. Turn this full-size sheet halfway round. Only the centre stays, and every other point jumps to the opposite side and back again, for ever. The theorem says that there is a point, and doesn’t say where.</p>
      <p>That is the difference between the two, and one meets it all over mathematics: to know that something exists, and to have a way there. The small flat copy on the large map has both. Move it wherever you like.</p>
    </Story>
  );
}
