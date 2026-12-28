import { Clocks } from "../Clocks";
import { Source, Story, To } from "../Story";

export default function WholeStory() {
  return (
    <Story
      of="whole"
      title="Right everywhere, wrong as a whole"
      lead="A staircase that only climbs, sailors who lost a day, clocks that cannot agree, and an equation without a solution. One question runs through them all: when do answers that are right place by place fit together into a whole?"
      sources={
        <p>
          The staircase: <Source href="https://en.wikipedia.org/wiki/Penrose_stairs">its history</Source> and Roger Penrose’s <Source href="https://core.ac.uk/download/41786216.pdf">On the Cohomology of Impossible Figures</Source>. The lost day:{" "}
          <Source href="https://webspace.science.uu.nl/~gent0113/idl/idl_discovery.htm">Robert van Gent on Pigafetta and others</Source>. The clocks: <Source href="https://arxiv.org/pdf/gr-qc/0507121">J.-F. Pascual-Sánchez on relativity in navigation by satellite</Source>. The equation: <Source href="https://doi.org/10.1007/BF02395746">Ernst Selmer’s paper of 1951</Source>, and{" "}
          <Source href="https://arxiv.org/pdf/1402.1131">Manjul Bhargava on cubics like Selmer’s</Source>. The proofs announced in December 2026: <Source href="https://github.com/openai/math/blob/main/lean/docs/386.md">what they claim</Source>, <Source href="https://math.mit.edu/~drew/openai-bsd/">Andrew Sutherland’s checks of the formal proofs</Source> and <Source href="https://www.claymath.org/millennium-problems/">the list of the Clay Mathematics Institute</Source>. The camp: <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Leray/">a life of Jean Leray</Source>.
        </p>
      }
      trust="Why differences have to add up to zero round every trip is shown here in full. Taken on trust are the 207 billionths of a second, that Selmer’s equation passes every test and has no solution, the theorem on equations with squares, what is said of the group of Tate and Shafarevich and of the proofs announced in December 2026, and what cohomology does beyond the staircase."
    >
      <p>Look at any corner of the staircase above. Nothing is wrong with it. A mason could build it. Look at the next corner, and at the one after that. Each part is possible, and each fits its neighbours. Only the whole is impossible.</p>
      <p>So where is the mistake? You may search as long as you like. There is no step at which it happens.</p>
      <p>
        At the end of the 1950s the geneticist Lionel Penrose and his son Roger, a mathematician, described this staircase in a journal of psychology. M. C. Escher read their article, and in 1960 he drew two rows of monks who climb and descend it for ever. The Swedish artist Oscar Reutersvärd had been drawing such figures long before. For most people that was the end of the joke. Roger Penrose came back to it thirty years later. Such figures, he had noticed, are pictures of an idea that turns up in nearly every part of mathematics.
      </p>

      <h3>The gap that has no place</h3>
      <p>Walk round the tower, and the secret is out. It is an ordinary staircase that never closes. Where it should close it is sixteen steps too high, and nearer to you by just as much as is needed to hide it. From one side only, the two ends seem to touch.</p>
      <p>But now have it broken somewhere else. The gap is in another place, and from the front the steps lie in exactly the same places as before. You can put the gap here or there. You can’t get rid of it, and it always has the same size. The mistake is real, then, although it has no place. It belongs to the round trip.</p>

      <h3>A Wednesday that was a Thursday</h3>
      <p>
        On 9 July 1522 the <i>Victoria</i>, the last ship of Magellan’s fleet, lay off Santiago in the Cape Verde Islands. After almost three years she was nearly home. Antonio Pigafetta, who was on board, had written in his diary on every single day. For the ship it was Wednesday, the 9th. The men who went ashore for food came back with strange news: on the island it was Thursday.
      </p>
      <p>Nobody had miscounted. The ship had sailed westward round the Earth, along with the sun, and so her days, from one noon to the next, had on the whole been a little longer than the days on land. It came to little more than a minute a day. In almost three years these minutes had added up to one whole day, and the crew had seen one sunrise fewer.</p>
      <p>Today we know what to do. Somewhere on the way round the date has to jump, and by agreement it does so in the Pacific. Could one do without the jump, if one set the clocks more cleverly? Try it.</p>

      <Clocks />

      <h3>One number for the whole round</h3>
      <p>Set a clock forward by three hours, and look at the numbers on its two sides. One goes up by three, and the other goes down by three. So the sum of all the numbers stays what it was: 24 hours. You can push it into one place, as the date line does, or give everybody a share. It never becomes zero.</p>
      <p>This is the whole idea, and it is worth saying once in general. Suppose that somebody tells you, for any two neighbouring places, how much higher the second one is than the first. (Seen from the second, the first is lower by just as much.) Is there a landscape with these differences? There is, exactly when the differences add up to zero on every round trip.</p>
      <p>
        One half is clear: whoever comes home has gone down as much as up. For the other half, choose any place, call its height zero, and walk. Adding up the differences on your way, you find a height for every place you can reach. (If some places are left that no way leads to, begin afresh with one of them.) If two ways to the same place gave two heights, then going there by one and back by the other would be a round trip that doesn’t add up to zero. (<To id="dev.comb.heights.loops.which-sign-is-wrong">How many round trips must one test?</To> Fewer than you might fear.) Where you put the zero, by the way, makes no difference. That is <To id="dev.grp.actions.torsor.points-without-origin">a story of its own</To>.
      </p>
      <p>Money changers know the rule with multiplication in the place of addition. If euros turned into dollars, dollars into yen and yen into euros leave you with more than you had, then the three rates don’t come from any prices. Somebody will walk that circle until they do.</p>

      <h3>Small rounds and large ones</h3>
      <p>On the staircase every single step is in order, and the long way round is not. How is that possible? Suppose the courtyard of the tower were filled with small paving stones, and the heights were right around each single stone. Go round all the stones, one after another. Every edge between two stones is walked twice, once in each direction, and cancels. What remains is the walk round the whole courtyard, and it comes out as zero.</p>
      <p>So an impossible staircase needs a courtyard. The date needs the axis of the Earth, a line on which the sun has no hour. Wherever all small rounds close and a large one doesn’t, there is a hole in between.</p>
      <p>Mathematicians read this backwards as well. If one can’t see a space, because it has seven dimensions or because it was made from a formula, one asks which differences on it are right everywhere near by and wrong as a whole. In the simplest case the answer counts holes that nobody has ever seen, and in others it tells more than a number can. Its name is cohomology. How it begins can be seen with <To id="dev.top.sheaves.exact.around-the-lamp">three friends and a lamp</To>.</p>

      <h3>Clocks that are too good</h3>
      <p>Now let the clocks be perfect. Put a great many of them round the equator, close together, and pass the time on eastward: each is set by a flash of light from the one before, and one allows for the travel time as if light took equally long in both directions between two neighbours. When the row is closed, and the first clock would have to be set by the last, the two differ by 207 billionths of a second.</p>
      <p>No clock is at fault, and no pair. It comes from the turning of the Earth, and one can’t repair it by setting anything again. This time there is no hole either. Even a small round can miss. To a close approximation it does so in proportion to the area that it encloses when seen from above the pole, where parts that one goes round in opposite directions count with opposite signs. In 207 billionths of a second light travels some sixty metres, and satellite navigation finds your place from the travel times of signals. So the engineers keep the time of a frame that doesn’t turn with the Earth, and there the round trip closes.</p>

      <h3>An equation that passes every test</h3>
      <p>The strangest staircase is made of numbers alone.</p>
      <p className="story__formula">
        3<i>x</i>³ + 4<i>y</i>³ + 5<i>z</i>³ = 0
      </p>
      <p>
        Are there whole numbers <i>x</i>, <i>y</i> and <i>z</i>, positive, negative or zero, but not all of them zero, for which this is true? One can’t try them all, but one can test. Ask only for the last digit to be right. That can be done, and not just by taking multiples of ten. Ask for the last hundred digits: it can be done. Do the same with remainders after division by 7, by 1,000, by any number at all, and it can always be done, with <i>x</i>, <i>y</i> and <i>z</i> that have no common divisor larger than 1. If one allows all numbers of the line, there are solutions in plenty. Whatever one can check from one side says yes.
      </p>
      <p>In 1951 the Norwegian Ernst Selmer published a proof that there is no solution, apart from the three zeros. For equations of this form with squares in the place of cubes this can’t happen: there, if every such test is passed, the one with all numbers of the line included, a solution exists. With cubes there can be an answer to every test, and nothing that they all come from.</p>
      <p>And again there is something to measure. Equations like this one and their relatives, as far as they pass every test, are sorted into families. Each family belongs to one curve, called elliptic, which does have a solution, and the members of the family, counted in the right way, form a group. It is named after John Tate and Igor Shafarevich. Selmer’s equation is one element of such a group, and it has no solution just because this element is not zero. Is the group finite for every elliptic curve with rational coefficients? For a long time nobody knew. The question is closely tied to the conjecture of Birch and Swinnerton-Dyer, for which a million dollars have been waiting since the year 2000.</p>
      <p>In papers dated 19 December 2026 the company OpenAI announced proofs of both: that the group is always finite, and that the conjecture is true in the form in which the prize asks for it. Beside each paper there is a formal proof, written so that a computer can go through it step by step. The mathematician Andrew Sutherland reports that he had both formal proofs checked by several programs on 20 December, and again on the 24th, and that they passed each time. These checks were about the formal proofs. Whether the papers are right as well, they don’t say. On 28 December the Clay Mathematics Institute, which offers the million, listed the conjecture under “Active problems”.</p>

      <h3>A theory from a prison camp</h3>
      <p>
        The language in which all this is one subject was begun in captivity. Jean Leray, a French officer and an expert on the flow of liquids, was a prisoner of war in Austria from 1940 to 1945. He hid what he was good at, since it might have been useful for the war, and returned to topology, on which he had worked before. For the university that the prisoners had founded in the camp he worked out a way to keep account of what is known place by place, and of what prevents it from fitting together.
      </p>
      <p>Out of it grew the theory of sheaves. Since then it has been used for equations and for the shapes of space, and lately for networks of sensors, none of which sees everything. The question is always the same one. Here is something that is right everywhere. Is it right?</p>

      <h3>Where to begin</h3>
      <p>There is a comfort in it. The day has to begin somewhere, and nothing on the Earth says where. So people have drawn a line, for the most part through empty water, and have agreed to begin there. It could have been another line. It couldn’t have been none.</p>
      <p>The Greeks had a word for a beginning, <i>archē</i>. This is the first page of the day. The next one begins at midnight, wherever you are.</p>
    </Story>
  );
}
