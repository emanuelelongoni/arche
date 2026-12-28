import { Bridge, FalseDay, February, Jumps, Ruler, SameSteps } from "../pictures/Names";
import { Source, Story, To } from "../Story";

export default function NamesStory() {
  return (
    <Story
      of="names"
      title="The thirtieth of February"
      lead="Days have had many names, and some names have had no day. In Sweden there was once a date that never came again. What stays the same, whatever one calls a day, is a number that belongs to two of them."
      sources={
        <p>
          Sweden: <Source href="https://en.wikipedia.org/wiki/February_30">30 February</Source>. Rome: <Source href="https://en.wikipedia.org/wiki/Adoption_of_the_Gregorian_calendar">the adoption of the Gregorian calendar</Source>. London, and the story of the riots: <Source href="https://en.wikipedia.org/wiki/Calendar_(New_Style)_Act_1750">the Act of 1750</Source>. Scaliger, the astronomers and Sputnik: <Source href="https://en.wikipedia.org/wiki/Julian_day">Julian day</Source>. The day in the spreadsheet: <Source href="https://en.wikipedia.org/wiki/Leap_year_problem">Leap year problem</Source>. The bridge: <Source href="https://en.wikipedia.org/wiki/Laufenburg,_Germany">Laufenburg</Source> and <Source href="https://de.wikipedia.org/wiki/Hochrheinbr%C3%BCcke">its Hochrheinbrücke</Source>, in German.
        </p>
      }
    >
      <p>In 1712 the Swedes had a 30th of February. It was a Friday, and it was meant to mend a mistake. Twelve years before, they had wanted to pass gently from the old calendar to the new one, by leaving out all leap days for forty years. They left out the first. Then there was war, everybody had other things in mind, and the next two were kept by oversight. Now the Swedish calendar agreed with nobody’s. The King gave up. To get back to the old calendar, he put in one day more.</p>

      <February />

      <p>Others did it at one stroke. In Rome, Thursday, 4 October 1582 was followed by Friday, 15 October. In London, Wednesday, 2 September 1752 was followed by Thursday, 14 September. It is often told that people rioted there and shouted for their eleven days. There is no good evidence for such riots. The story seems to go back to satire, above all to a picture by Hogarth that mocks an election, with a placard on the floor.</p>
      <p>What would they have rioted about? Nobody had lost a day. On that Thursday everybody was exactly one day older than on that Wednesday. Only the names had jumped.</p>

      <Jumps />

      <h3>What a name can’t tell you</h3>
      <p>Of two days one can say which came later. But how much is 25 December plus 2 January? That is not a hard question. It is not a question at all. A day is not a quantity.</p>
      <p>But the way from one day to another is. Take two days, and hold them fast, each at noon, since not every calendar begins its days at midnight. In the Hebrew, the Persian and the Ethiopian calendar they have quite different names. But the number of days from the first to the second is the same in all of them. It has a direction too: forwards it counts plus, backwards minus. And you can add a number to a day: in a hundred days it will be the day that it will be, whatever it is called.</p>

      <SameSteps />

      <p>So there are two kinds of thing. Days, and steps between days. A day and a day make a step, a day and a step make a day, a step and a step make a step. The steps have a zero: stay where you are. The days have none. Mathematicians call such a thing a torsor. It is like a ruler that goes on for ever on both sides, with marks at equal distances, from which somebody has rubbed off all numbers. From any mark to any other there is exactly one step. <To id="dev.grp.actions.torsor.points-without-origin">One can do a surprising amount with it</To> without ever choosing where to begin.</p>

      <Ruler />

      <h3>A day before all others</h3>
      <p>To give every day a number, one needs a beginning all the same, and any will do. In 1583, a year after the reform in Rome, the scholar Joseph Scaliger looked for one that lay before everything that has been handed down in writing, so that historians might be spared negative numbers. From the cycles by which people counted he worked out the year 4713 before Christ, in the old calendar carried back to a time when nobody used it.</p>
      <p>Astronomers still count from there, from noon on the first of January of that year, day after day, without months and years. The day that began in Greenwich at noon on 2 January 2027 has the number 2,461,408. If a star flares up twice, one subtracts.</p>
      <p>When the first Sputnik flew, in 1957, people at the Smithsonian observatory followed it with a computer, and wanted to fit the count of days into half of one of its memory cells. So they took off two million four hundred thousand days, and half a day to boot, which moved the beginning from noon to midnight. Not one interval was changed by it. A new beginning costs one subtraction, and it is a subtraction that cancels.</p>

      <h3>A day that never was</h3>
      <p>Spreadsheets count days too, and that is why one can calculate with dates in them. But if you ask Excel for day 60 of the calendar that begins with 1900, it answers: 29 February 1900. There was no such day. By the rule of 1582, a year that ends in two zeros is a leap year only if it can be divided by 400, and 1900 can’t. The error came from an older program. The makers of Excel knew about it and copied it on purpose, so that old tables would go on working.</p>
      <p>If two real days lie on the same side of the false one, their difference is right. If one lies before it and the other after, it is one day too many. That is the kindness of differences: an error that is made in both places drops out.</p>

      <FalseDay />

      <h3>Twice is worse than not at all</h3>
      <p>Unless one takes it off in the wrong direction. At Laufenburg on the Rhine, Germans and Swiss built a bridge, each from their own bank. Heights are like days. There is a difference between two heights, but where zero is, somebody has to say, and the Germans measure from the North Sea, the Swiss from the Mediterranean. For this bridge the engineers used the old German zero, and worked out a difference of 27 centimetres. They corrected it, with the wrong sign. The two halves would have missed each other by 54 centimetres. In December 2003, while the bridge was still being built, somebody noticed on an inspection. The heights were put right, and a year later the bridge was opened.</p>

      <Bridge />

      <p>Temperatures are like that too. Yesterday it was ten degrees and today it is twenty. Is it twice as warm? The number has doubled, but ask somebody who counts in Fahrenheit: from 50 to 68. The step from yesterday to today can be compared with other steps, and this both will do in the same way. Whether a temperature has doubled depends on where one puts the zero, and neither of these two scales has it at the coldest cold.</p>

      <h3>What the calendars agree on</h3>
      <p>Look once more at Rome and London. Ten dates were skipped in the one city, and eleven in the other. No day of the week was. After Thursday came Friday, and after Wednesday, Thursday. The week is not a name that is handed out from above. It is a step, seven days long, that is taken over and over again, and it went on underneath, while popes, kings and parliaments argued about what to call the days.</p>
      <p>Choose a day on the page above, one that matters to you. Turn it from one calendar into the next. It is fine that nobody agrees on its name. The number in the middle doesn’t move.</p>
    </Story>
  );
}
