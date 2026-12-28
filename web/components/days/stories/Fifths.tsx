import { Frets, NearMisses, Strings, TwoLadders, WhatItCosts, WhereItGoes } from "../pictures/Fifths";
import { Source, Story, To } from "../Story";

export default function FifthsStory() {
  return (
    <Story
      of="fifths"
      title="A quarter of a semitone"
      lead="On a keyboard with twelve notes to the octave no tuner can make all the fifths pure. The reason is that threes, multiplied together, never give what twos give."
      sources={
        <>
          <p>
            The gap and who knew it: <Source href="https://en.wikipedia.org/wiki/Pythagorean_comma">The Pythagorean comma</Source>. The wolf: <Source href="https://en.wikipedia.org/wiki/Wolf_interval">Wolf interval</Source>. The prince, the engineer and the lute: <Source href="https://en.wikipedia.org/wiki/Zhu_Zaiyu">Zhu Zaiyu</Source> and <Source href="https://en.wikipedia.org/wiki/Equal_temperament">Equal temperament</Source>, where his words are quoted. Bach: <Source href="https://en.wikipedia.org/wiki/The_Well-Tempered_Clavier">The Well-Tempered Clavier</Source>. Fifty-three notes: <Source href="https://en.wikipedia.org/wiki/53_equal_temperament">53 equal temperament</Source>.
          </p>
          <p>The strings here are ideal ones: such a string, kept at the same tension, swings faster in the same measure as it is made shorter. Real ones come close to it. That simple ratios sound well together is what listeners have reported since antiquity, and how much they like them is a matter of habit and taste as well. Octaves are exactly 2 to 1 here. On real pianos they are often tuned a little wider.</p>
        </>
      }
    >
      <p>Pluck a string, then stop it in the middle and pluck again. The second note is so like the first that people who sing together, high voices and low ones, take the two for the same. It is an octave higher, and the string swings twice as fast. Now let two thirds of the string sound. This note is a different one, but the two go together well, with hardly any roughness. It swings three times while the first swings twice. Musicians call the step a fifth, and a violinist tunes the four strings by it.</p>

      <Strings />

      <p>Give notes that are an octave apart the same name, as musicians do. Then fifths alone lead to all twelve names. Go up a fifth from C and you are at G, then at D, then at A. After twelve steps every name has come up once, those of the white keys and those of the black ones, and one is at C again, seven octaves above the beginning. So it is on the piano. On strings that are tuned by ear, each a pure fifth from the last, one arrives at a note that is not C. It is too high, by about a quarter of a semitone. You can hear it above, if you play the first note and the last together. There the last one is brought down by seven octaves, next to the first, and they beat against each other three or four times a second.</p>

      <h3>Odd and even</h3>
      <p>It is nobody’s fault. A fifth multiplies the speed of the string by 3/2, so twelve fifths multiply it by 3/2 twelve times. An octave multiplies it by 2. For the circle to close, twelve fifths would have to be seven octaves, and that means that 3 multiplied by itself twelve times is 2 multiplied by itself nineteen times. The first number is 531,441. The second is 524,288.</p>

      <TwoLadders />

      <p>Could one go on, and close the circle after more steps? Threes multiplied together always give an odd number. Twos always give an even one. So however many fifths you go up, you never arrive at an octave of the note where you began. (That a number <To id="dev.nt.division.exponents.one-factorisation">can’t be made of primes in two ways</To> is the general reason. By it no step whose ratio is a fraction ever leads to an octave of the first note, unless the step itself is made of whole octaves.)</p>
      <p>The two numbers are old acquaintances. A short Greek treatise that has come down to us under Euclid’s name takes 262,144 for the first note, goes up by six whole tones, each of them two fifths less an octave, and reaches 531,441. An octave would have led to 524,288. In China the gap was known by 122 BC. Some seventy years later the music theorist Jing Fang went on beyond the twelfth fifth, to see how close one can come.</p>

      <NearMisses />

      <p>He found that after 53 fifths the last note is almost right. The gap has shrunk to about a sixth of what it was, to less than four hundredths of a semitone. In the seventeenth century Nicholas Mercator found this again in Europe. <To id="dev.nt.approx.convergents.name-for-every-number">How one finds such numbers</To> without trying them all, 12 and 41 and 53, is a piece of number theory with a long life of its own.</p>

      <h3>The wolf</h3>
      <p>Fifty-three keys to an octave are too many for ten fingers. Whoever stays with twelve has a gap on their hands and must put it somewhere. The simplest way is to tune eleven fifths pure and let the twelfth take what is left. That one is then too narrow by the whole gap, and it howls. Musicians called such a fifth a wolf. They put it between two notes that were seldom played together, and kept away from it.</p>

      <WhereItGoes />

      <p>This is how one gives up a part of the keyboard to save the rest. In the sixteenth and seventeenth centuries another tuning was common, made for the sake of sweet thirds, and it had an even worse wolf, on the wide side. As long as a piece stayed near home all was well. But composers wanted to travel.</p>
      <p>In 1722 Johann Sebastian Bach wrote on a title page <i>Das Wohltemperirte Clavier</i>, the well-tempered keyboard. In it are preludes and fugues in all twenty-four keys, major and minor, “for the profit and use of musical youth desirous of learning, and especially for the pastime of those already skilled in this study”. To play it through there must be no wolf anywhere. For a long time people took it for granted that Bach had shared out the gap equally. He doesn’t say so. There were many good tunings in his day in which every key could be used and each had a colour of its own. At the top of the title page he drew a row of loops, and some have read them as his instructions for the tuner, each reader in a different way.</p>

      <h3>Twelve equal steps</h3>
      <p>The even solution takes from each fifth the same small amount, a twelfth of the gap. Musicians measure such distances in cents, 1,200 to the octave, so that equal ratios count as equal steps. A pure fifth has about 702 cents, and the narrowed one has 8,400 divided by 12, exactly 700. So all notes come to lie on whole hundreds, and since 7 and 12 have no common divisor but 1, all twelve hundreds of the octave are reached. Now all semitones are alike, and each multiplies the speed of the string by the same number. Twelve of them make an octave, so this number, multiplied by itself twelve times, must be 2. It is 1.059463…, and no fraction is exactly right.</p>
      <p>Who found it first? Zhu Zaiyu, a prince of the Ming dynasty, who later left the title of Prince of Zheng to his cousin, published in 1584 the string lengths that one needs. “I have founded a new system,” he wrote. “I establish one foot as the number from which the others are to be extracted, and using proportions I extract them. Altogether one has to find the exact figures for the pitch-pipers in twelve operations.” He needed nine abacuses for his figures. A year later the Flemish engineer Simon Stevin showed how to extract the same root, and then he worked out the lengths for himself, less exactly. There is no evidence that either knew of the other.</p>

      <Frets />

      <p>Players of the lute had been doing something of the kind with their fingers. On their instrument one fret runs under all the strings, so that a semitone has to serve in many keys at once. In the 1580s Vincenzo Galilei, the father of the astronomer, set his frets by the ratio 18 to 17. Twelve such steps fall a little short of an octave, and one has to help with the finger.</p>

      <h3>The price</h3>
      <p>When the octave is divided into twelve equal steps, no fifth is pure and no third. The fifths have hardly suffered. A major third, which singers left to themselves like to take as 5 to 4, is too wide by about a seventh of a semitone. We have grown up with it.</p>

      <WhatItCosts />

      <p>In return the keyboard has no home that one must stay near. On the clock of the twelve notes a fifth is a step of <To id="dev.grp.foundations.order-of-power.come-back">seven hours</To>. With steps of seven one visits all twelve hours and returns, exactly, to where one began. The arithmetic of the clock is perfect. It was bought by making every fifth a little false.</p>
      <p>Pull the slider above to its end and the star closes. Listen to one fifth before and after. The difference is about a fiftieth of a semitone, and you may not hear it at all. That is what twelve small lies sound like, and they are the reason why one can play a whole evening without meeting the wolf.</p>
    </Story>
  );
}
