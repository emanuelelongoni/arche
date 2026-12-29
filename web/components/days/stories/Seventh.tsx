import { Source, Story, To } from "../Story";

export default function SeventhStory() {
  return (
    <Story
      of="seventh"
      title="Where the seven comes from"
      lead="Go round a triangle, marking each side a third of the way along, and join the marks to the opposite corners. How large is the triangle left in the middle? It has puzzled a Nobel laureate at dinner. Whoever puts weights on the corners can read it off."
      sources={
        <p>
          Feynman’s dinner, and four proofs: <Source href="https://en.wikipedia.org/wiki/One-seventh_area_triangle">the one-seventh area triangle</Source>. Where it was printed first: <Source href="https://en.wikipedia.org/wiki/Routh%27s_theorem">Routh’s theorem</Source>. The king and the engineer: <Source href="https://en.wikipedia.org/wiki/Ceva%27s_theorem">Ceva’s theorem</Source>. The letter: <Source href="https://en.wikipedia.org/wiki/The_Method_of_Mechanical_Theorems">Archimedes’ <i>Method</i></Source> and <Source href="https://en.wikipedia.org/wiki/Archimedes_Palimpsest">its parchment</Source>. Points as mixtures: <Source href="https://en.wikipedia.org/wiki/Barycentric_coordinate_system">Möbius, 1827</Source>. The coloured Euclid: <Source href="https://en.wikipedia.org/wiki/Oliver_Byrne_(mathematician)">Oliver Byrne</Source>.
        </p>
      }
      trust="Archimedes’ law of the lever is taken for granted here. That such a pull changes all areas by the same factor is made plain with the grid, not proved in full. That each pair of weights may be joined first, and Ceva’s theorem for cuts inside the triangle, are proved in the reading on masses and in those that it links to."
    >
      <p>Go round a triangle in one direction. Mark each side a third of the way along, and join each mark to the opposite corner. It is tempting to guess that the triangle in the middle is a ninth of the whole, for a third of a third is a ninth. It is a seventh. The physicist Richard Feynman was given this over dinner once, and it is told that it puzzled him.</p>
      <p>It is odd in two ways. Nobody has divided anything by seven. And if you pull the corners of the picture above about, the triangle becomes long or thin or lopsided, and the seventh stays a seventh. Only when all three corners lie on one line is there nothing left to compare.</p>

      <h3>Why pulling does no harm</h3>
      <p>Draw the figure on a window and let the sun throw its shadow on the floor. The sun is so far away that its rays are as good as parallel. The shadow is another triangle, longer perhaps, and leaning. But parallel lines throw parallel shadows, and the third of a line throws a shadow a third as long as that of the whole line. Areas change, and yet all of them by the same factor. Lay a grid of tiny equal squares over the figure: every square has the same shadow, and what the squares miss at the edges is as little as you like, if they are small enough. So a seventh goes over into a seventh.</p>
      <p>The same holds for every pull that you can give to three corners, as long as they don’t end up on one line. <To id="dev.geo.affine.determined.three-points">What happens to them settles everything else.</To> There is only one triangle here, seen from many sides.</p>

      <h3>Weights in the corners</h3>
      <p>In one of his letters Archimedes told Eratosthenes, the librarian of Alexandria, how he found his theorems. He didn’t begin with a proof. He put figures on an imagined balance and asked what would keep level. The letter was lost for centuries. In 1906 it was found again on a parchment that a scribe had washed and written over with prayers.</p>
      <p>Let us weigh. Call the corners <i>A</i>, <i>B</i> and <i>C</i>. The first cut goes from <i>A</i> to the point of the side <i>BC</i> that is a third of the way from <i>B</i>. If this point is to be where a rod from <i>B</i> to <i>C</i> balances, then <i>B</i>, which is twice as near, needs twice the weight. So <i>B</i> has to weigh 2 for every 1 of <i>C</i>. The second cut goes from <i>B</i> to the point a third of the way from <i>C</i> to <i>A</i>. It asks in the same way that <i>C</i> weigh 2 for every 1 of <i>A</i>.</p>
      <p>Both can be had at once: 1 in <i>A</i>, 2 in <i>C</i>, 4 in <i>B</i>. Now the whole triangle, cut out of cardboard that weighs nothing, balances on a point of the first cut and on a point of the second. It has only one point on which it balances. So this is where the two cuts cross.</p>
      <p>And the total weight is 1 + 2 + 4. There is the seven.</p>

      <h3>From weights to areas</h3>
      <p>If a corner carries four sevenths of the weight, then the balancing point has gone four sevenths of the way towards it, away from the opposite side. So the triangle that this point makes with the opposite side has four sevenths of the full height, and four sevenths of the area. The weights are areas.</p>
      <p>For the crossing point that we have found, the triangle over the side <i>AB</i> belongs to the weight in <i>C</i>. It is two sevenths of the whole. By the same reasoning, one step further round, there are two more such triangles, over <i>BC</i> and over <i>CA</i>, with two sevenths each. The three lie side by side like the sails of a windmill and never overlap. They cover six sevenths. In the middle one seventh is left.</p>
      <p>Cut at a quarter instead of a third, and the weights are 1, 3 and 9. The sum is 13, each sail has three thirteenths, and four thirteenths remain. Cut in the middle, and the weights are 1, 1, 1. Each sail is a third, nothing remains, and the three cuts meet in one point. <To id="dev.geo.affine.ceva.masses-and-water">The full story of the weights</To> has a page of its own, in which the triangle is also dipped into water.</p>

      <h3>A king, an engineer and an examination</h3>
      <p>When do three such cuts meet in one point? Exactly when weights can be found that suit all three. This is called Ceva’s theorem, after the Italian Giovanni Ceva, who printed it in 1678. Six centuries earlier it had been proved by Yusuf al-Mu’taman, who was king of Zaragoza. His book was forgotten, and came to light again only in 1985.</p>
      <p>The seventh itself is a question in a school edition of Euclid from 1859. The rule for any three cuts was set in an examination at Cambridge in 1878. It is named after Edward Routh, who trained students for this examination, and who put it into a textbook of mechanics.</p>
      <p>And in 1827 August Möbius, now better known for a strip of paper, had turned the thing round. Why look for the weights that belong to a point? Let the weights be the point. Three numbers, of which only the proportions count, name every place in the triangle: so much of <i>A</i>, so much of <i>B</i>, so much of <i>C</i>. A screen does the same with its red, green and blue light. Leave out black, forget how bright a colour is, and ask only for the shares of the three lights. Then every colour of the screen has its place in a triangle, as a mixture of three corners.</p>

      <h3>Colours in the place of letters</h3>
      <p>The look of today’s page comes from a book of 1847. Oliver Byrne printed Euclid in red, blue and yellow, so that a proof says “this angle” and shows it, where others say <i>ABC</i>. It is easy to follow and was hard to print.</p>
      <p>Still, a picture has its limits. In the one above you can see that the black triangle is small. That it is a seventh, in every such picture that anybody will ever draw, you have now understood with your eyes shut.</p>
    </Story>
  );
}
