import { Seven } from "../Seven";
import { Source, Story, To } from "../Story";

export default function LampsStory() {
  return (
    <Story
      of="lamps"
      title="One and one is nothing"
      lead="There is an arithmetic with only two numbers. Whatever you add twice in it is gone again. It lights houses, keeps secrets, and lets a damaged message find its own mistake."
      sources={
        <p>
          Hamming’s weekends: <Source href="https://en.wikipedia.org/wiki/Hamming_code">Hamming code</Source> and <Source href="https://mathshistory.st-andrews.ac.uk/Biographies/Hamming/">his life</Source>. The secret tape: <Source href="https://en.wikipedia.org/wiki/Gilbert_Vernam">Gilbert Vernam</Source> and <Source href="https://en.wikipedia.org/wiki/One-time_pad">the key that is used once</Source>. The toy: <Source href="https://en.wikipedia.org/wiki/Lights_Out_(game)">Lights Out</Source>. The theorem on lamps: <Source href="https://doi.org/10.1007/BF03023823">K. Sutner, 1989</Source>, as told in <Source href="https://arxiv.org/abs/2108.03059">a later paper</Source>. The squares: <Source href="https://www.qrcode.com/en/history/">their history</Source>, <Source href="https://www.qrcode.com/en/about/error_correction.html">what they can make good</Source>, and <Source href="https://www.en.hosei.ac.jp/LUC2HOSEI/cdata/luc2hosei_12907_jaen.html">Masahiro Hara on Go</Source>.
        </p>
      }
      trust="That there is no other kind of reason is proved in the reading on lamps. Taken on trust here are the count of the patterns that the toy can put out, Shannon’s theorem, and how much damage a QR code can bear."
    >
      <p>Press a window of the house above, and press it again. The lights are as before. Press two windows, and it makes no difference which came first. So a plan for the house is not a long list of moves. It only says of each window: press it, or leave it alone.</p>
      <p>In 1995 the American company Tiger Electronics sold this as a toy, with five rows of five lights, and called it Lights Out. The player gets a pattern and has to put it out. If one tossed a fair coin for each of the 25 lamps, lit or dark, then three times out of four nobody could do it. And yet there is one pattern that never fails, on this toy or on a larger one with the same rule: all lamps lit.</p>

      <h3>A party at which it can’t fail</h3>
      <p>It holds for a house of any shape with any finite number of windows. A press switches the window itself and its neighbours, and the neighbours may be any you like, even windows at opposite ends of the house, as long as being neighbours is mutual. From the dark, there is always a plan that lights every window. Klaus Sutner published this in 1989. Here is why it is true.</p>
      <p>Suppose that there is no plan. In this arithmetic that can have one kind of reason only: somewhere there is a conspiracy. It is a group with an odd number of windows, of which every press, wherever it is made, changes an even number. From the dark, the number of lights in the group then stays even for ever. So the windows of the group can never all be lit.</p>
      <p>Now let the windows of such a group shake hands, each with all of its neighbours in the group. Pressing one of them changes this window and those whose hands it shakes, and that is an even number together. So each of them shakes an odd number of hands. But at any party in the world, the number of guests who shake an odd number of hands is even, since every handshake is counted by two people. So the group has an even number of windows, and an odd one at the same time. There is no such group. (Why there is <To id="dev.lin.dual.transpose.all-lamps-on">no other kind of reason</To> is a story of its own.)</p>
      <p>We haven’t looked for a plan, and we know that there is one.</p>

      <h3>A key that undoes itself</h3>
      <p>In 1917 the engineer Gilbert Vernam had a similar thought about telegrams. A letter went over the wire as five marks, each a plus or a minus. Vernam took a second tape, the key, and let the machine combine the two, mark by mark: if they are alike, write one sign, and if they differ, the other. The receiver, who has the same key, does exactly the same thing again. Twice is nothing, the key is gone, and there stands the message.</p>
      <p>How much a listener learns depends on the key. It should be pure chance, an idea for which an army captain, Joseph Mauborgne, is usually given the credit. So toss a fair coin for every mark of the key, whatever the message says. Then every row of marks is equally likely to go over the wire, for each message of the same length, and whoever hears it learns nothing but the length. Claude Shannon proved this in a secret report of 1945, and in print in 1949. As long as such a key covers the whole message, stays secret and is never used again, the marks are of no help to any computer. It can only guess, as it could have done without them.</p>

      <h3>A lost weekend</h3>
      <p>In 1947 Richard Hamming was allowed to use the big computer at Bell Laboratories on weekends. It worked with relays, small switches that click, and it was clever enough to notice when one of them had gone wrong. During the week it then called for help. On weekends nobody was there, so it dropped the job and took the next one. Hamming came in on Monday and found nothing. “Damn it,” he remembered saying to himself, “if the machine can detect an error, why can’t it locate the position of the error and correct it?”</p>
      <p>Noticing one mistake is easy: add one more light, so that the number of lights is always even. If one light goes wrong, the number is odd. But which one was it? Hamming’s answer fits into three circles.</p>

      <Seven />

      <p>Each circle answers one question with yes or no: are you odd? Three such answers make eight cases, and as long as no more than one lamp goes wrong, there are eight things to tell apart: that all is well, or that it was this one of the seven lamps. Each has a case of its own. Nothing is wasted. And the three outer lamps, which watch over the message, are watched as well: if one of them is wrong, only its own circle is odd.</p>
      <p>There is a price. If two lamps go wrong, the circles will accuse a third one, which is innocent. Nobody can save everything with three lamps. How much one can save, and with how little, has been a science since Hamming’s paper of 1950.</p>

      <h3>The dirty square</h3>
      <p>You carry its grandchildren about. In 1994 the engineer Masahiro Hara and a small team at the Japanese company Denso brought out a square of black and white fields with which to follow car parts through a factory. Blots of ink made it hard to read, and Hara has told that a game he had loved as a child helped him, Go, in which a stone may lie a little out of place and everybody still sees where it belongs. And for the dirt the square, which we now call a QR code, was given signs that watch over other signs. In its strongest form it can make good about thirty in a hundred of the small groups of fields that carry the message and its checks. It depends on where the damage falls, and the camera still has to find the square. The rule is a later one, by Irving Reed and Gustave Solomon, and uses more numbers than two. But the principle is Hamming’s: spend a few more signs, and let the message say where it is hurt.</p>
      <p>The house above knows only even and odd. With no more than that you can hide a message, and heal one, and prove that a house can be lit before anybody has found out how. Finding the plan yourself is another matter. How does your house look now?</p>
    </Story>
  );
}
