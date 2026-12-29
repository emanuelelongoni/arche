# Mistakes

The mark `belief` of a [drill](../drills/README.md) says in a sentence of its own what somebody may think who gets it wrong. Nearly every sentence is different, so nothing can be counted or followed up. Here the mistakes that come back are named once, one file for each subject, with the wrong answers that show them.

When a reader gives such an answer, the page says which mistake it fits and offers a question about just that. If the question goes wrong too, the page leads to the reading where the idea behind it is built up. No model runs, and nothing about it is kept except the answers.

Each mistake has

- `id`;
- `says`, the mistaken rule as somebody might say it. The page calls it a wrong rule. Its counterexample stands in the explanations of the questions;
- `signs`, the drills in which a wrong answer shows it, and which answer. A list names places of wrong options, counted from 0, any of which is a sign. `{exactly: [4]}` means that these options were marked and no others. For numbers `{1: 2}` means that the second number was given as 2. `true` and `false` are the wrong answer to a question for yes or no;
- `ask`, the questions about just this mistake, the easiest first. Each of them is among the `signs`, so somebody who still makes the mistake gets it wrong in a way that shows;
- `later`, those of them that use an idea of their own page, such as cosets. They are asked only of a reader whose page stands on that one, or who has answered something from it. The others can be understood wherever the mistake is made;
- `earlier`, the readings where the right idea is built up, the best first. A page leads back, and never on to a reading that comes after it.

Rules:

1. **A sign follows from the mistake.** Work the question out as somebody would who believes the rule. If that gives the listed answer, it is a sign. That an answer is wrong is not enough.
2. **Three signs or a separating question.** A mistake that shows in one drill only is told by the explanation of that drill, and has no place here.
3. **The page says "fits", never "you believe".** The same answer can come from a slip.

`python3 tools/mistakes.py` checks the form, that no sign is a right answer, and that every name exists. It cannot check rule 1.
