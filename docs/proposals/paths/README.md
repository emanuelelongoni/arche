# The order of a path

Written by Opus 5.6 on 2 January 2027, after a question from the owner: should a path not begin with the subject, go down to the treatise and the inquiry, and only then arrive at the first reading? **Nothing here is decided, and the site does not use it yet.** [order.mjs](order.mjs) is the algorithm, tried on the real plan.

## The answer in short

1. **Yes, begin at the top.** Whoever chooses *Groups* first meets the subject, then a treatise, then an inquiry, then a reading. Today the path consists of readings only.
2. **But the top is opened twice.** On the way down a unit shows one screen: its question, and nothing that needs its readings. On the way up, when its readings are done, comes the whole page.
3. **The first reading seldom lies in the inquiry one is going to.** This holds for 11 of our 95 inquiries. For 30 it lies in the same treatise, and for 51 in the same subject. So there are two descents: first to the goal, as a view, and then to the place where one begins.
4. **Stay until it is done.** Finish the inquiry, then the treatise, then the subject, as far as the prerequisites allow.

## What the reader chooses

A goal at any level, and nothing else has to be chosen.

| Level | Goal | The path holds |
|---|---|---|
| 0, 1 | an entry, a reading | everything it needs |
| 2 | an inquiry | the spine of the inquiry, and what it needs |
| 3 | a treatise (cannot be chosen today) | the spines of its inquiries, and what they need |
| 4 | a subject | the same for its treatises |
| 5 | an arc | its stations, and what they need |
| 6 | everything | some weeks at a time |

Most people should be offered an inquiry or a treatise. A whole subject is a long way: 76 readings for *Groups* today, and more with each one we write.

**The length follows from the goal, and one may stop at any closing.** A closing is the end of an inquiry or a treatise. Something whole is finished there. Whoever has little time gets a nearer closing and not a thinner path.

## The algorithm

### 1. Collect

Take the readings of the goal and all they need, directly or through others. Leave out what the reader has shown that they know. Tangents are not on the path. They are offered where an inquiry closes.

### 2. Order

A reading comes after everything it needs. Among all such orders take the one with the least moving about:

- going on in another inquiry costs 1, in another treatise 2, in another subject 4;
- if two orders cost the same, take the one in which things are used sooner after they were learned.

A search finds a very good order in less than a second, though not provably the best. The order depends on the goal and not on the reader, so it stays the same while they walk it.

### 3. Open, on the way down

Show the units of the goal first, from the subject down. Then, before each reading, open every unit around it that is not open yet, again from the top.

- **A screen**, if at least three readings of the unit lie ahead: its question, one thing to see or try, and where it leads. It gives no answer, and it needs no reading.
- **One line** otherwise: "For this you need something about permutations."
- **At most three screens before one reads.** What does not fit becomes a line.
- Each unit is opened once. Whoever comes back sees its question above the reading.

### 4. Read

After a reading come its exercises. A hard problem is offered as soon as all readings it follows are done. It never blocks the path.

### 5. Close, on the way up

A unit closes when the last reading of its spine is done. If the path only borrowed a few of its readings, nothing closes.

| Level | At the closing |
|---|---|
| Inquiry | Its question again. Now the reader answers it, and then sees our answer. Mixed review. |
| Treatise | The whole page, which shows what none of its parts says. First moves, review, its hard problems. A week later a paper: 30 minutes from five readings on, 90 from ten. |
| Subject | The whole page once more, and a paper of 180 minutes a week later |

### 6. Come back

Each day begins with what is due: an old question, or an open problem. Then the path goes on. If a paper shows that something is missing, its reading comes back before the next one that needs it. The order of the others does not change.

## Where each kind of question stands

| Kind | Place |
|---|---|
| Questions inside a reading | Every few paragraphs |
| Exercises | Foot of the reading, without hints |
| Hard problem | Linked under the reading that prepares it |
| Review questions | End of each inquiry, after the reader has answered its opening question |
| First moves, list of hard problems | End of each treatise, and end of the path |
| Paper | A week after a treatise or a subject |
| Old questions and open problems | First thing each day |

Only sums of squares has its review questions, first moves and paper so far.

## *Groups*, as the algorithm gives it

The beginning:

1. Open the subject *Groups*, the treatise *First words* and the inquiry *The laws of a group*.
2. Read its three readings. Close the inquiry.
3. Open *The order of an element* and read four. Here one needs *Subgroups*: one line, two readings, and that inquiry closes. Then the last reading on orders.
4. Open *One generator* and read four. It closes, and so does the treatise *First words*: 14 readings, so a paper of 90 minutes a week later.
5. Open the treatise *The same number over every point*, and so on.

And if the goal is the inquiry *Sylow subgroups*, with 29 readings: open *Groups* and *Sylow subgroups*, which says where one is going. Then open *First words* and begin with the laws of a group. The five readings on Sylow come last.

## What it gains

Measured for 107 goals, our 95 inquiries and 12 subjects, on 2 January. An average goal:

| | Today | Proposed |
|---|---:|---:|
| Times one comes back to a subject one had left | 1.42 | 0.13 |
| to a treatise | 2.36 | 0.72 |
| to an inquiry | 0.64 | 0.35 |
| Readings between a thing and its use | 3.80 | 3.12 |

For *Groups* one leaves and re-enters a treatise three times and not eleven. It cannot be never. In *One prime at a time*, the question which groups are the product of their Sylow subgroups needs direct products, from *Putting together*. And there, the question when two twists give the same group needs Sylow's theorem. So the nesting is a strong preference and no law.

## Where the first idea had to be changed

- **The whole pages cannot all stand at the beginning.** The page of a treatise uses what its readings teach. *The same number over every point* gathers cosets, actions and the index. Read first, it would teach little. Read last, it gathers everything.
- **The page of an inquiry gives its answer at once.** As an opening it should only ask. The answer belongs to the closing.
- **Going down each time from the subject would be tiring.** Hence one opening for each unit, and single lines for small ones.

Research, as far as I know it from summaries and search results only: an overview before a text has a small effect. A question before a text clearly helps with what it asked, and hardly with the rest. So an opening should ask exactly what its readings will answer. I found no study of an order through levels like ours.

## What is missing

- **Openings.** 37 treatises and 12 subjects have readings. Nine of the treatises and two of the subjects have a page. The others need at least a screen. *Groups* and its seven treatises would be the first trial, and two of the seven have a page.
- **The choice of a treatise** as a goal.
- **The closings**, except for what [problems](../problems/README.md) built for sums of squares.

## What the owner decides

1. Is the double opening right: a question on the way down, the whole page on the way up?
2. Shall we build it for *Groups* first?
