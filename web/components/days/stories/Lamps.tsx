import { Seven } from "../Seven";
import { Source, Story, To } from "../Story";

export default function LampsStory() {
  return (
    <Story
      of="lamps"
      title="One and one is nothing"
      lead="There is an arithmetic with only two numbers, in which doing a thing twice is the same as not doing it. It lights houses, keeps secrets, and lets a damaged message find its own mistake."
      sources={
        <p>
          Hamming’s weekends: <Source href="https://en.wikipedia.org/wiki/Hamming_code">Hamming code</Source> and <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Hamming/">his life</Source>. The secret tape: <Source href="https://en.wikipedia.org/wiki/Gilbert_Vernam">Gilbert Vernam</Source>. The toy: <Source href="https://en.wikipedia.org/wiki/Lights_Out_(game)">Lights Out</Source>. The theorem on lamps: <Source href="https://doi.org/10.1007/BF03023823">K. Sutner, 1989</Source>, as told in <Source href="https://arxiv.org/abs/2108.03059">a later paper</Source>. The squares: <Source href="https://en.wikipedia.org/wiki/QR_code">QR code</Source>.
        </p>
      }
    >
      <p>Press a window of the house above, and press it again. Everything is as before. Press two windows, and it makes no difference which came first. So a plan for the house is not a long list of moves. It only says of each window: press it, or leave it alone.</p>
      <p>In 1995 the American company Tiger Electronics sold this as a toy, with five rows of five lights, and called it Lights Out. The player gets a pattern and has to put it out. If one lit the lamps of the toy at random, three times out of four nobody could do it. And yet there is one pattern that never fails, on this toy or on any other: all lamps lit.</p>

      <h3>A party at which it can’t fail</h3>
      <p>It holds for a house of any size and any shape, and the neighbours may be anyone you like, even windows at opposite ends of the house, as long as being neighbours is mutual. From the dark, there is always a plan that lights every window. Klaus Sutner published this in 1989. Here is why it is true.</p>
      <p>Suppose that there is no plan. In this arithmetic a thing can be impossible for one kind of reason only: somewhere there is a conspiracy. It is a group of windows of which every press, wherever it is made, changes an even number. From the dark, the number of lights in the group then stays even for ever. If the group itself has an odd number of windows, they can never all be lit.</p>
      <p>Now let the windows of such a group shake hands, each with all of its neighbours in the group. Pressing one of them changes this window and those whose hands it shakes, and that is an even number together. So each of them shakes an odd number of hands. But at any party in the world, the number of guests who shake an odd number of hands is even, since every handshake is counted by two people. So the group has an even number of windows, and is no obstacle at all. (Why there is <To id="dev.lin.dual.transpose.all-lamps-on">no other kind of reason</To> is a story of its own.)</p>
      <p>Nobody has pressed anything, and we know that it can be done.</p>

      <h3>A key that undoes itself</h3>
      <p>In 1917 the engineer Gilbert Vernam had a similar thought about telegrams. A letter went over the wire as five marks, each a plus or a minus. Vernam took a second tape, the key, and let the machine combine the two, mark by mark: if they are alike, write one sign, and if they differ, the other. What comes out looks like noise. The receiver, who has the same key, does exactly the same thing again. Twice is nothing, the key is gone, and there stands the message.</p>
      <p>An army captain, Joseph Mauborgne, added that the key should be pure chance. Then the noise fits every message of the same length equally well, and whoever hears it learns nothing but the length. Claude Shannon proved it during the Second World War. No computer will ever break such a message, provided that the key is as long as the message, stays secret and is never used again.</p>

      <h3>A lost weekend</h3>
      <p>In 1947 Richard Hamming was allowed to use the big computer at Bell Laboratories on weekends. It worked with relays, small switches that click, and it was clever enough to notice when one of them had gone wrong. During the week it then called for help. On weekends nobody was there, so it dropped the job and took the next one. Hamming came in on Monday and found nothing. “Damn it,” he remembered saying to himself, “if the machine can detect an error, why can’t it locate the position of the error and correct it?”</p>
      <p>Noticing is easy: add one more light, so that the number of lights is always even. If one light goes wrong, the number is odd. But which one was it? Hamming’s answer fits into three circles.</p>

      <Seven />

      <p>Each circle answers one question with yes or no: are you odd? Three such answers make eight cases. One of them says that all is well, and the other seven name the seven lamps, one each. Nothing is wasted. And the three outer lamps, which watch over the message, are watched as well: if one of them is wrong, only its own circle is odd.</p>
      <p>There is a price. If two lamps go wrong, the circles will accuse a third one, which is innocent. Nobody can save everything with three lamps. How much one can save, and with how little, has been a science since Hamming’s paper of 1950.</p>

      <h3>The dirty square</h3>
      <p>You carry its grandchildren about. In 1994 the engineer Masahiro Hara and his team at Denso Wave in Japan made a square of black and white fields with which to follow car parts through a factory, and the stones of the game of Go had shown them how it might look. In a factory things get dirty. So the square, which we now call a QR code, was given lights that watch over other lights. In its strongest form, nearly a third of it may be spoilt and it can still be read. It uses more numbers than two, but the idea is Hamming’s: spend a few more signs, and let the message say where it is hurt.</p>
      <p>The house above knows only even and odd. With no more than that you can hide a message, and heal one, and prove that a house can be lit before anybody has touched a switch. Whether you find the plan yourself is another matter. The house is still dark.</p>
    </Story>
  );
}
