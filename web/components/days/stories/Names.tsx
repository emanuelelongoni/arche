import { Source, Story, To } from "../Story";

export default function NamesStory() {
  return (
    <Story
      of="names"
      title="The thirtieth of February"
      lead="Days have had many names, and some names have had no day. In Sweden there was once a date that never came again. What stays the same, whatever one calls a day, is a number that belongs to two of them."
      sources={
        <p>
          Sweden: <Source href="https://en.wikipedia.org/wiki/February_30">30 February</Source>. Rome: <Source href="https://en.wikipedia.org/wiki/Adoption_of_the_Gregorian_calendar">the adoption of the Gregorian calendar</Source>. London, and the riots that weren’t: <Source href="https://en.wikipedia.org/wiki/Calendar_(New_Style)_Act_1750">the Act of 1750</Source>. Scaliger, the astronomers and Sputnik: <Source href="https://en.wikipedia.org/wiki/Julian_day">Julian day</Source>. The day in the spreadsheet: <Source href="https://en.wikipedia.org/wiki/Leap_year_problem">Leap year problem</Source>. The bridge: <Source href="https://en.wikipedia.org/wiki/Laufenburg,_Germany">Laufenburg</Source>.
        </p>
      }
    >
      <p>In 1712 the Swedes had a 30th of February. It was a Friday, and it was meant to mend a mistake. Twelve years before, they had wanted to pass gently from the old calendar to the new one, by leaving out all leap days for forty years. They left out the first. Then there was war, everybody had other things in mind, and the next two were kept by oversight. Now the Swedish calendar agreed with nobody’s. The King gave up. To get back to the old calendar, he put in one day more.</p>
      <p>Others did it at one stroke. In Rome, Thursday, 4 October 1582 was followed by Friday, 15 October. In London, Wednesday, 2 September 1752 was followed by Thursday, 14 September. It is often told that people rioted there and shouted for their eleven days. Historians have found no such riots, only a picture by Hogarth with a placard on the floor.</p>
      <p>What would they have rioted about? Nobody had lost a day. On that Thursday everybody was exactly one day older than on that Wednesday. Only the names had jumped.</p>

      <h3>What a name can’t tell you</h3>
      <p>Which of two days is larger? How much is 25 December plus 2 January? These are not hard questions. They are not questions at all. A day is not a quantity.</p>
      <p>But the way from one day to another is. You can say how many days lie between your birthday and today, and this number is the same in Jerusalem, Tehran and Addis Ababa, though the two days have quite different names there. And you can add a number to a day: in a hundred days it will be the day that it will be, whatever it is called.</p>
      <p>So there are two kinds of thing. Days, and steps between days. A day and a day make a step, a day and a step make a day, a step and a step make a step. The steps have a zero: stay where you are. The days have none. Mathematicians call such a thing a torsor. It is a ruler from which somebody has rubbed off all numbers and left the marks. <To id="dev.grp.actions.torsor.points-without-origin">One can do a surprising amount with it</To> without ever choosing where to begin.</p>

      <h3>A day before all others</h3>
      <p>Whoever calculates needs a beginning all the same, and any will do. In 1583, a year after the reform in Rome, the scholar Joseph Scaliger looked for one that lay before everything that has been handed down in writing, so that historians might be spared negative numbers. From the cycles by which people counted he worked out the year 4713 before Christ.</p>
      <p>Astronomers still count from there, from noon on the first of January of that year, day after day, without months and years. The day that began in Greenwich at noon on 2 January 2027 has the number 2,461,408. If a star flares up twice, one subtracts.</p>
      <p>When the first Sputnik flew, in 1957, these numbers were too long for the memory of the computer that was to follow it. So people at the Smithsonian observatory took off two million four hundred thousand days, and half a day to boot, since they preferred to begin at midnight. Not one interval was changed by it. A new beginning costs one subtraction, and it is a subtraction that cancels.</p>

      <h3>A day that never was</h3>
      <p>Spreadsheets count days too. Yesterday is one less than today there, and that is why one can calculate with dates. But if you ask Excel for the 60th day of its calendar, it answers: 29 February 1900. There was no such day. By the rule of 1582, a year that ends in two zeros is a leap year only if it can be divided by 400, and 1900 can’t. The error came from an older program. The makers of Excel knew about it and copied it on purpose, so that old tables would go on working.</p>
      <p>As long as both days lie on the same side of the gap, nobody notices. That is the kindness of differences. An error that is made in both places is no error.</p>

      <h3>Twice is worse than not at all</h3>
      <p>Unless one takes it off in the wrong direction. At Laufenburg on the Rhine, Germans and Swiss built a bridge, each from their own bank. Heights are like days. There is a difference between two heights, but where zero is, somebody has to say, and the Germans measure from the North Sea, the Swiss from the Mediterranean. The two zeros are 27 centimetres apart. The engineers knew that, and corrected it, with the wrong sign. The two halves came towards each other with 54 centimetres between them. The bridge was opened in December 2004, after one side had been put right.</p>
      <p>Temperatures are like that too. Yesterday it was ten degrees and today it is twenty. Is it twice as warm? Ask somebody who counts in Fahrenheit: from 50 to 68. The step from yesterday to today can be compared with other steps, and this both will do in the same way. The temperature itself, so counted, can’t be doubled.</p>

      <h3>What the calendars agree on</h3>
      <p>Look once more at Rome and London. The date jumped by ten days, and by eleven. The day of the week did not. After Thursday came Friday, and after Wednesday, Thursday. The week is not a name that is handed out from above. It is a step, seven days long, that is taken over and over again, and it went on underneath, while popes, kings and parliaments argued about what to call the days.</p>
      <p>Choose a day on the page above, one that matters to you. Turn it from one calendar into the next. It is fine that nobody agrees on its name. The number in the middle doesn’t move.</p>
    </Story>
  );
}
