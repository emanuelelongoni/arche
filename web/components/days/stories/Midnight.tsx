import { Averages, Jewel, LampDay, RollOver, TwoBalls, WalkerAndLamp } from "../pictures/Midnight";
import { Source, Story, To } from "../Story";

export default function MidnightStory() {
  return (
    <Story
      of="midnight"
      title="Half on"
      lead="A lamp is switched endlessly often before midnight. Is it on at midnight, or off? For nearly two hundred years mathematicians had the same trouble with a sum, until they asked what they meant by its value."
      sources={
        <p>
          The lamp, in Thomson’s words: <Source href="https://en.wikipedia.org/wiki/Thomson%27s_lamp">Thomson’s lamp</Source>. The bouncing balls, and what Paul Benacerraf answered: <Source href="https://plato.stanford.edu/entries/spacetime-supertasks/">supertasks</Source>. Grandi, the jewel and Leibniz: <Source href="https://en.wikipedia.org/wiki/History_of_Grandi%27s_series">the history of Grandi’s series</Source>. Callet’s objection and Cesàro’s averages: <Source href="https://en.wikipedia.org/wiki/Grandi%27s_series">Grandi’s series</Source>. How a computer writes −1: <Source href="https://en.wikipedia.org/wiki/Two%27s_complement">two’s complement</Source>.
        </p>
      }
      trust="Told here without proof: that averages leave alone every sum that has a value already, which the reading on fading weights proves, and that there are rules which give a value where averages give none, and that the formula 1 ÷ (1 + x) is the sum that Grandi used, for x between 0 and 1."
    >
      <p>The lamp above was switched on when the day began. At noon it was switched off, at six on again, at nine off. Each time, half of what is left of the day goes by. In the last second before midnight it is still switched again and again, and no press is the last.</p>
      <LampDay />

      <p>The British philosopher James Thomson thought of such a lamp in 1954. “It cannot be on,” he wrote, “because I did not ever turn it on without at once turning it off. It cannot be off, because I did in the first place turn it on, and thereafter I never turned it off without at once turning it on.” And yet a lamp is either on or off.</p>
      <p>“At once” sounds stronger than it is. The lamp shines for twelve hours, later for three, later for less than a second, but always for some time. What is true is this: each time it goes on before midnight, it goes off again before midnight, and each time it goes off, it goes on again. So no state is the last one. Thomson concluded that the lamp can be in no state at midnight either. Does that follow?</p>

      <h3>Nobody has said</h3>
      <p>Compare it with a walker who has a mile to go. After half a mile there is half a mile left, then a quarter, then an eighth. He too has endlessly many stretches before him. But we know where he is at the end: a mile away. All the places that he passes close in on this one, and since walkers don’t jump, he must be there.</p>

      <WalkerAndLamp />

      <p>The states of the lamp close in on nothing. On, off, on, off: that is a complete account of every moment before midnight, and it says no word about midnight itself. If the lamp is on then, nothing in the account is broken. If it is off, nothing either. Thomson’s argument speaks of moments that have another press after them. Midnight has none. The philosopher Paul Benacerraf made this objection in 1962.</p>
      <p>One can even think of machines that come to an end, though they don’t keep the hours of our lamp. A metal ball bounces on a metal plate, and each bounce takes seven tenths of the time of the one before. Like the walker’s stretches, these times add up to something finite. Suppose that the ball lies still from then on. Now connect ball and plate with a lamp, so that it shines whenever they touch. At the end they touch for good, and the lamp is on. Or connect it so that the touch puts it out. Then it is off at the end. Each of them has been switched on and off endlessly often in a finite time, and what it shows afterwards comes from the machine, not from the switching. The puzzle doesn’t show that something impossible happens. It shows that a rule for every step need not be a rule for the end.</p>

      <TwoBalls />

      <h3>A jewel for two</h3>
      <p>Write 1 for switching on and −1 for switching off. Then the lamp is the sum 1 − 1 + 1 − 1 and so on. Guido Grandi, a monk and mathematician in Pisa, wrote about it in 1703. Put brackets round every two, (1 − 1) + (1 − 1) + …, and you have nothing at all. Move the brackets by one, 1 + (−1 + 1) + (−1 + 1) + …, and you have 1. Grandi settled for neither. He knew that 1 − <i>x</i> + <i>x</i>² − <i>x</i>³ and so on is 1 ÷ (1 + <i>x</i>), as long as <i>x</i> lies between 0 and 1. Put 1 for <i>x</i> all the same, and the one side is our sum, and the other is ½.</p>
      <p>How can whole numbers, added and taken away, make a half? In 1710 he explained it with a story. Two brothers inherit a jewel which they may not sell. They agree that each shall keep it for a year in turn, and their children after them, for ever. What does each family own? Half a jewel.</p>

      <Jewel />

      <p>Leibniz was asked for his opinion, and he agreed with the half, though not with the brothers. If one stops somewhere, one has 0 or 1, and he saw no reason to favour either. So the just value lies in the middle. He admitted that this was more metaphysics than mathematics.</p>

      <h3>Which half?</h3>
      <p>The half is a good answer. But to which question? Ask how long the lamp has been on by midnight. From the beginning of the day until noon: twelve hours. From six to nine: three. From half past ten to a quarter past eleven: three quarters of an hour. And so on, each lit stretch a quarter as long as the one before. All of them together last sixteen hours, for if one takes a quarter of sixteen away, twelve are left, the first stretch. The lamp has been on for two thirds of the day, and not for half of it.</p>
      <p>If one counts by presses, it is a half. If one counts by the clock, it is two thirds. Both are honest averages, and they differ, because each lit stretch is twice as long as the dark one that follows.</p>
      <p>The Frenchman Jean-Charles Callet made the same objection shortly before 1800, in the language of formulas. He had another formula that leads to 1 − 1 + 1 − 1 and so on, and its value is two thirds. Joseph-Louis Lagrange defended the half. In Callet’s formula, he replied, some terms are zero, and one should write them down: 1 + 0 − 1 + 1 + 0 − 1 and so on. How can zeros make a difference? They are moments at which nothing happens. But an average counts them.</p>

      <h3>Not a sum, but a rule</h3>
      <p>The way out was found when mathematicians stopped asking what the sum <i>is</i>. They said what they would do with it. In 1890 Ernesto Cesàro proposed: write down the sum after each term, and count a zero as a term too. For the lamp that is its state after each press. Take the average of the first two of these numbers, of the first three, the first four, and so on, without leaving out any. If these averages settle down to a limit, call that the value. For the lamp it is ½, for Callet’s sum ⅔, and there is no quarrel, because the rule is applied to a list, and these are two lists.</p>

      <Averages />

      <p>A rule of this kind has to pass one test. If a sum has a value in the ordinary sense, the new rule must give the same. This one does. It forgives, but it doesn’t change what was right already. There are other such rules, some of which forgive more, such as taking averages of the averages, and <To id="dev.ana.series.abel.fading-weights">weights that fade away</To> are one of the most useful.</p>
      <p>How far can one go? Take 1 + 2 + 4 + 8 and so on. Averages of this kind don’t help here, for they grow without end like the sum itself. But call it <i>s</i> for a moment, as if it were a number. Twice <i>s</i> is 2 + 4 + 8 + …, which is <i>s</i> without its first term. So 2<i>s</i> = <i>s</i> − 1, and <i>s</i> would be −1. That looks like nonsense, and in our usual sense of size it is. But your computer does something very like it. It writes whole numbers with ones and zeros, in a fixed number of places, say eight. Eight ones stand for 1 + 2 + 4 and so on up to 128. Add 1, and every place rolls over to zero, and the one that is carried has no place left and is lost. What gives 0 when one adds 1 deserves the name −1, and that is how computers usually write it. It is the same with sixteen places, or with sixty-four. <To id="dev.ana.tauberian.methods.doubling-for-ever">What lies behind it</To> is no accident.</p>

      <RollOver />

      <h3>At midnight</h3>
      <p>So is the lamp on or off? You are free to choose, and you will contradict nobody. What you may not do is to say that the story has told you.</p>
      <p>Somebody has described endlessly many steps with great care, and has not said what the end should have to do with them. For the walker we never noticed that something had to be said. The lamp makes one notice.</p>
    </Story>
  );
}
