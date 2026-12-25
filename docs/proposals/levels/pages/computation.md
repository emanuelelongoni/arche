<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Computation

What a finite procedure can do, and at what cost.

## Machines

From finite memory to all programs.

<a id="little-machine"></a>

### How little must a machine be able to do in order to compute everything?

Add one, take one away unless there is nothing, and go on to the line that belongs to the case. That is enough, and two registers are enough, if the input is written in a suitable form. With one register the machine can only find out remainders, apart from finitely many exceptions. All waiting in a program can be put into one single search. The price for so little is time. Even whether a number is even cannot be found out in fewer steps than the number says. And a list of programs that all stop is never complete, if the whole list can be run by a program.

*What belongs here.* A reading belongs if it asks what a machine is once it is seen through its steps, how one machine does the work of another, or what is lost if a machine can do less. Machines that only read and have finitely many states belong to finite memory. Questions that no program answers belong to the inquiry on them, and good methods with their costs to the one on algorithms.

1. **Can one tell by watching whether a machine will stop?** 1 atoms.
   - *Answer:* If its memory has a bound that is known, yes. There is then a time after which a run that still goes on never stops, because it has been in the same configuration twice. Without a bound watching is not enough. A run may go on for ever and never return to anything.
   - *Opening:* Halve a number if it is even, and take three times the number and one more if it is odd. Stop at $1$. A machine with a sheet of instructions could do this. From $6$ it takes $8$ steps. From $27$ it climbs to $9232$ and takes $111$ steps. Does it stop from every number? Nobody knows, although each step is easy.
   - *Afterwards the reader can* say what a configuration must contain, and turn a rule into a system with configurations and steps
   - *Afterwards the reader can* give a time after which a run with bounded memory can be given up
   - *Afterwards the reader can* tell a repeated register content from a repeated configuration
   - *Needs* [What are the natural numbers, if all we know is what comes next?](logic.md#numbers): Induction, for what is true after every number of steps.
   - *Helped by* [When have two collections the same number of elements?](combinatorics.md#counting-means): More moments than configurations, so one configuration comes twice.
   - *Leads to* [What can a machine with one register find out?](#little-machine): The simplest machine with a memory that has no bound.
   - *Leads to* [What do the eigenvalues promise?](dynamics.md#fixed): Dynamics studies systems whose step is defined everywhere, and systems with continuous time in place of steps. There no configuration is final, and one asks where a run goes.
   - *Leads to* [How is a permutation cut into cycles?](groups.md#cycles): If the step of a finite system is a bijection, every run comes back to its beginning, and the picture has cycles without tails.
   - *For the writer:* Introduce the register machine here. A register is a heap of pebbles, a line says to add one or to take one away, and it names the next line, with a second one for the case that the heap is empty. The last line says stop. Empty $R_1$ into $R_2$ with two such lines, and draw the configurations as dots with at most one arrow out of each. The wrong turn is to watch only the registers. In a run of the two lines the contents may be the same in two different lines, and the run still stops. The second wrong turn is the refuted claim, that a run without repetition must stop. It breaks where the proof counts configurations, since one line that adds one has infinitely many. Say plainly that the question of the opening is the problem of Collatz and is open. Close with x.logic.machines.reversible, where the house is the picture to draw.
2. **What can a machine with one register find out?** 1 atoms.
   - *Answer:* Only remainders, with finitely many exceptions. As long as the register is not empty, the machine does not notice how much is in it, so it runs through its lines in an order that is the same for every large number. This order comes to the end or goes round in a cycle. So it stops exactly for the numbers of an eventually periodic set, and each such set belongs to some machine.
   - *Opening:* You have one bag of pebbles and a sheet of instructions with as many lines as you like. A line lets you put a pebble in, or take one out and notice if there is none, and says which line comes next. Can you find out whether the number of pebbles is divisible by $7$? Can you find out whether it is a power of two, if you may use a million lines?
   - *Afterwards the reader can* write a machine with one register for a set given by remainders and exceptions
   - *Afterwards the reader can* decide whether a set of numbers is eventually periodic
   - *Afterwards the reader can* explain why more lines do not help, and what a second register changes
   - *Needs* [Can one tell by watching whether a machine will stop?](#little-machine): Configurations and runs, and that finitely many lines must repeat.
   - *Needs* [What can one still do when only remainders are kept?](numbers.md#division): Remainders, since they are what such a machine finds out.
   - *Leads to* [What can be built from adding and subtracting one?](#little-machine): Two registers reach the powers of two. What do more registers reach?
   - *Leads to* [What is out of reach for a finite memory?](#finite-memory): Write $x$ as a row of $x$ equal letters. Finite automata recognise the same sets of rows, since for a single letter an automaton is itself a tail that leads into a ring. So one register that may count is worth no more there than finitely many states.
   - *Leads to* [What does a recurrence know about its solutions?](combinatorics.md#series-memory): A set is eventually periodic exactly if the series $\sum_{x\in S}X^x$ is a quotient of two polynomials whose denominator is $1-X^d$ for some $d\ge1$.
   - *For the writer:* The machine finds out $S$ if it stops exactly for the $x$ in $S$. Prove first that the lines before the first empty register do not depend on $x$. This blind run is a system whose configurations are the lines alone, so the last page applies to it, and the reader finds the cycle. The case in which the cycle goes down is the heart. Draw height against time, for two starts that differ by the loss $|\delta|$ of one round. The upper path is the lower one with one round more in it, and both meet zero in the same line. The wrong turn is that a machine with a thousand lines can remember a thousand things and so needs only enough lines. It breaks because the lines are fixed before $x$ is chosen. For the converse draw a tail of $N$ lines that leads into a ring of $d$ lines, with an exit from each. Give the machine for the powers of two at the end, as the surprise that a second bag brings with only eight lines and a stop, and let the reader run it on $12$ and on $8$. Do not use the squares as an example, since the closing problem does. It also uses that there are infinitely many primes. Close with x.logic.machines.which-sets.
3. **What can be built from adding and subtracting one?** 2 atoms.
   - *Answer:* Every function that can be computed at all, in the sense of the usual definition. Addition is a loop, multiplication a loop of loops, and so on. In the other direction each register machine can be written with a single search, for the time at which it stops. Everything else is done by recursion, where one knows in advance how long it takes.
   - *Opening:* You can read a register only by emptying it. How do you copy a number? If you pour $R_1$ into $R_2$ it has only moved. And if you cannot even copy, how do you multiply?
   - *Afterwards the reader can* write register machines for sum, copy and product
   - *Afterwards the reader can* join programs so that one does not disturb the other
   - *Afterwards the reader can* say which part of a computation needs a search and which needs only recursion
   - *Needs* [Can one tell by watching whether a machine will stop?](#little-machine): Register machines, and a run as repeated steps.
   - *Needs* [What are the natural numbers, if all we know is what comes next?](logic.md#numbers): Definition by recursion.
   - *Helped by* [Why is $m + n = n + m$?](logic.md#numbers): Sum and product are defined there by the same recursions that the loops carry out.
   - *Leads to* [Can a program be a list of fractions?](#little-machine): These machines use many registers. Are so many needed?
   - *Leads to* [Why must a program be allowed to run for ever?](#little-machine): The one search may never end. Can one do without it?
   - *Leads to* [How can one machine do the work of all machines?](#no-procedure): The step of a machine can itself be computed. Then one machine can run all others.
   - *For the writer:* Do not prove the first theorem in all its cases. Copy by pouring $R_1$ into $R_2$ and $R_3$ at once, and then $R_3$ back into $R_1$. Then show the product, the loop for primitive recursion and the loop for search, and say what a clean program is. The wrong turn is to put a program inside a loop as it stands. It works in the first round and fails in the second, since it finds what it has left behind in its registers. The second theorem is the surprise. A reader who writes programs believes that a search inside a search is sometimes needed. Show how the clock does it, with one step of the machine as one line of a table. The page needs the definition of computable functions only for partial functions from $\mathbb N^n$ to $\mathbb N$. The last claim of the atom on register machines, about sets that can be listed, is left to the inquiry on questions that no procedure answers. The picture is a table with one row for each time and one column for the line and for each register. Close with x.logic.machines.clock. It uses that Ackermann's function is not primitive recursive, which the page quotes from logic.diagonal.ackermann.
4. **Can a program be a list of fractions?** 2 atoms.
   - *Answer:* Yes. Take a whole number, multiply it by the first fraction in the list that gives a whole number again, and repeat. The exponents of the primes are registers, a denominator takes something away and a numerator puts something in. One more prime factor says which line comes next. In this way every register machine becomes a list of fractions.
   - *Opening:* Start with $72$ and use the list $\frac56,\frac12,\frac13$. Always take the first fraction that gives a whole number. The run is $72,60,50,25$ and then nothing fits. Since $72=2^3\cdot3^2$ and $25=5^2$, the list has found the smaller one of $3$ and $2$. What is the machine here, and where is its program?
   - *Afterwards the reader can* read a list of fractions as a program, and write lists for sum and minimum
   - *Afterwards the reader can* turn a register machine into a list of fractions
   - *Afterwards the reader can* say why the order of the list matters, and why a line that returns to itself needs care
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Register machines are what is to be imitated.
   - *Needs* [Can one tell by watching whether a machine will stop?](#little-machine): Systems, runs and final configurations. A list of fractions is a system.
   - *Needs* [Why can a number not be factored in two ways?](numbers.md#division): The exponents of the primes are determined by the number, so they can hold the registers.
   - *Leads to* [Can two registers do the work of a hundred?](#little-machine): One number has replaced all the registers. How many registers does one need to multiply it by a fraction?
   - *Leads to* [Which sets of numbers can one equation describe?](logic.md#undecidable-math): There one equation in whole numbers does the work of a register machine. This is a theorem, and again a few large numbers remember the contents of all registers, now for all times at once.
   - *For the writer:* The wrong turn is a trap in the proof, and the reader should fall into it. With one prime for each line, a line that adds one and returns to itself gives $\frac{pr}{p}=r$, and this fraction can be used in every line. Two primes for each line, used in turn, repair it. The proof needs as many different primes as one likes, and the page quotes that there are infinitely many. Show why the order matters with the two fractions of a line that subtracts. If they are exchanged, the test for zero always succeeds. Quote Conway's list as an end piece. It is $\frac{17}{91},\frac{78}{85},\frac{19}{51},\frac{23}{38},\frac{29}{33},\frac{77}{29},\frac{95}{23},\frac{77}{19},\frac1{17},\frac{11}{13},\frac{13}{11},\frac{15}2,\frac17,\frac{55}1$. From $2$ it reaches among the powers of two, after $2$ itself, exactly those with prime exponents, $2^2,2^3,2^5,2^7$ and so on. The source is J. H. Conway, FRACTRAN, in T. M. Cover and B. Gopinath (eds.), Open Problems in Communication and Computation, Springer 1987, pages 4 to 26. The picture is $72$ as a bar of three twos and two threes, and what each fraction does to it. Close with x.logic.machines.fraction-lists.
5. **Can two registers do the work of a hundred?** 2 atoms.
   - *Answer:* Yes, if the input is written as one number whose prime factors hold the hundred contents. To multiply by a fraction one empties one register into the other and puts in $a$ for every $b$ that are taken out. The remainder is never written down, since the line knows it. From an input that is not prepared two registers cannot do everything.
   - *Opening:* Two heaps of stones, and a sheet of instructions of the kind "take one from the left heap, and if there is none go to line $7$". The machines of the last pages had as many heaps as they liked. Suppose that all but two are taken away. What is lost?
   - *Afterwards the reader can* write a machine with two registers that multiplies by a given fraction, or finds that this is impossible
   - *Afterwards the reader can* follow a register machine through both translations, for a small example
   - *Afterwards the reader can* say exactly in which form the input and the result are given
   - *Needs* [Can a program be a list of fractions?](#little-machine): Lists of fractions do what register machines do.
   - *Needs* [What can a machine with one register find out?](#little-machine): One register is not enough.
   - *Needs* [Which numbers can be reached from two?](numbers.md#division): Division with remainder, done here by counting rounds.
   - *Leads to* [What may count as one step?](#little-machine): Two registers are two rows of strokes. What if one writes digits in place of strokes?
   - *Leads to* [What can a finite list of words hide?](logic.md#undecidable-math): Two registers are so little that many other things can imitate them. There a few rules for replacing parts of a word do the work of a machine, and questions about programs become questions about words.
   - *Leads to* [What does one have to name before one can speak of a part?](algebra.md#structures): A homomorphism carries one operation to one operation. A simulation is less strict, since one step may become many, and stricter at one point, since ends must become runs that stop. The two are alike, and no theorem joins them here.
   - *For the writer:* The page is one construction. Say first what must be shown, and let the reader find when one machine does the work of another. A definition that allows a step to become no step is the first wrong turn. Then everything is simulated by a machine that has stopped, as the refuted claim shows. After this give the construction as a pump that moves a bar of length $n$ to and fro. Do $\frac32$ on $8$, and $\frac35$ on $8$, where it fails and has to give back $8$. The second wrong turn is the conclusion that two registers compute every computable function of $x$. Someone has to turn $x$ into $2^x$ first, and by a theorem of Schroeppel two registers cannot do this. Quote it with its source, R. Schroeppel, A Two Counter Machine Cannot Calculate $2^N$, MIT Artificial Intelligence Laboratory. J. M. Barzdin found it independently. Say that the fractions must be in lowest terms, with $\frac24$ on the number $2$ as the reason. The picture shows the bar with its rounds of $b$ and the rest that is left over. Let the reader say how large the numbers become. A register with $x$ in it has become a factor $2^x$, so this is a theorem about what is possible and not about what is practical. Close with the list $\frac32$, for which the construction gives a machine of thirteen lines and a stop. The reader writes it down and runs it on $4$. Tell the reader at the end why the inquiry goes on. We know now how little is enough, and not yet what this little has in common with other machines, what it costs, and what it can never do.
6. **What may count as one step?** 1 atoms.
   - *Answer:* Something that looks at a bounded part of the configuration and changes a bounded part, by a finite table. This is a demand and not a theorem. The part is bounded when the configuration is written out in cells or in strokes. What is a theorem is that two very different ways to meet the demand can imitate each other, if the input is written in a suitable form. Strokes on a tape hold two registers, and a tape with digits is two numbers that touch at the head.
   - *Opening:* Someone who calculates with pencil and paper reads and writes digits and looks to the left and to the right. Our machines take pebbles from heaps. Is this the same activity? Write $314\,\underline{1}\,592$ on a strip of paper, with the head on the marked digit. What happens to the numbers on its two sides when the head moves by one place?
   - *Afterwards the reader can* write a small table for a machine with a tape, and follow it
   - *Afterwards the reader can* carry out a move of the head as a multiplication and a division with remainder
   - *Afterwards the reader can* explain which rules may not count as a step, and why
   - *Needs* [Can two registers do the work of a hundred?](#little-machine): Simulation, and loops that multiply and divide by a fixed number.
   - *Helped by* [What happens if the digits go on to the left?](numbers.md#approximations): Numbers written with infinitely many digits to the left. Here all but finitely many digits are zero.
   - *Leads to* [What does guessing give to a finite memory?](#finite-memory): Take away the right to write and to turn back, and only finitely many states are left as a memory.
   - *Leads to* [What does it cost to be so simple?](#little-machine): Each kind of machine can do the work of the other. Does it cost the same?
   - *Leads to* [What do more time and space buy?](#hard): On a tape one can count cells as well as steps, and ask what more of each would buy.
   - *For the writer:* Begin with the wrong turn. A system may have any partial map as its step. Take pairs $(x,0)$ and $(y,1)$, let the step send $(x,0)$ to $(f(x),1)$, and let all $(y,1)$ be final. Then every function with a value everywhere is computed in one step. So the word system does not say what a machine is, and something must be demanded. Say that the demand made here goes back to Turing, that Church's thesis claims that nothing which deserves the name procedure is left out, and that this claim cannot be a theorem, since "procedure" has no definition in it. The source is A. M. Turing, On computable numbers, with an application to the Entscheidungsproblem, Proceedings of the London Mathematical Society 42, 1936. The main proof of the page is part (b), from the tape to registers. Let the reader first do the move of the opening. To the right, $314$ becomes $10\cdot314+1$. The other part is read from its far end, as $295$, so that the digit next to the head is the last one. It is divided by ten, and the remainder $5$ is the new digit under the head. The way with strokes takes one paragraph and a walk by hand. A figure in the margin closes the circle of the earlier pages. Registers become fractions, fractions two registers, two registers a tape, and a tape three registers. In this circle the input is written in a new form at some places, and the page says at which. The picture is the strip, cut at the head and folded so that the two halves lie side by side as two stacks of digits. Close with x.logic.machines.add-one, and use another table as the example of the page.
7. **What does it cost to be so simple?** 1 atoms.
   - *Answer:* Time. A register machine that stops within $x$ steps never finds its first register empty, if this contains $x$, so it treats $x$ and $x+1$ alike. To find out whether $x$ is even it therefore needs more than $x$ steps. For a number with thirty digits this is hopeless, and one who reads the digits looks at a single one.
   - *Opening:* Is $700\,000\,000\,000\,000\,000\,000\,000\,000\,001$ odd? You have seen it at once. A register machine that gets the number in a register and gives the right answer for every number needs more than $10^{29}$ steps here, whoever writes its program. How can one know this about programs that nobody has written yet?
   - *Afterwards the reader can* prove a lower bound for the time of every register machine with a given task
   - *Afterwards the reader can* tell the size of a number from the length of its name
   - *Afterwards the reader can* explain why two kinds of machines can compute the same functions at very different cost
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Register machines and the number of their steps.
   - *Needs* [What may count as one step?](#little-machine): A machine that reads digits from a tape.
   - *Leads to* [How are numbers multiplied quickly?](#algorithms): With digits one can add and multiply in few steps. How few?
   - *Leads to* [What does guessing give to a finite memory?](#finite-memory): Reading digits one after the other needs one step for each digit, and for some questions only a finite memory.
   - *Leads to* [How hard is it to undo a power?](#share-secret): That a number is exponentially larger than its name is also used there. The bound here is a theorem, but that some tasks are hard there is only believed.
   - *For the writer:* Let the reader first try to be clever, with several registers and halving. Halving seems to help, since after one round the number is half as large. But the first round alone takes more than $x$ steps. The proof is five lines, and it is the first lower bound for time in this inquiry. It speaks of all programs at once. Say clearly what it uses, namely that a step takes away at most one and that only an empty register is noticed. The wrong turn is that simulation preserves everything, so also the cost. It preserves results. How many steps one step becomes depends on the numbers, and the theorem on simulation says only at least one. The picture has two parallel runs, one a unit higher. The lower one may reach zero only at its end, so no line ever finds the register empty. Close with x.logic.machines.double.
8. **What does it cost to count?** *(tangent)* 1 atoms.
   - *Answer:* Less than two digits for each step, if one takes all steps together. A single step can change all digits, as from $999$ to $1000$. But such a step has been prepared by many short ones. The sum of the digits keeps the account. Each step puts at most one into it, and a long step takes much out of it.
   - *Opening:* The odometer of an old car goes from $000\,000$ to $999\,999$. How often does one of its wheels move, all wheels together? Six wheels and a million steps would allow almost six million moves. Guess before you read on.
   - *Afterwards the reader can* bound the cost of a long run although single steps are expensive
   - *Afterwards the reader can* find a quantity that grows in the cheap steps and is spent in the expensive ones
   - *Afterwards the reader can* say why the bound breaks if the counter may also go back
   - *Needs* [What does it cost to be so simple?](#little-machine): Digits in place of a register, and cost as a number of steps.
   - *Helped by* [Why can a number not be factored in two ways?](numbers.md#division): The exponent of a prime in a product, for the formula at the end.
   - *Leads to* [What is the shortest way?](#algorithms): The structure that keeps classes in a forest is judged in the same way, by all its operations together.
   - *Leads to* [What does a binomial coefficient know about primes?](numbers.md#primes-first): For a prime base $p$ the zeros at the ends of $1,\ldots,n$ count the factors $p$ in $n!$. So the same sum proves Legendre's formula.
   - *For the writer:* The number is $1\,111\,104$. The wrong turn is the worst case times the number of steps. The reader can also count wheel by wheel, since the last wheel moves $n$ times, the one before $\lfloor n/10\rfloor$ times and so on. Show this first, and then the account, which teaches more, because it still works where one cannot count each wheel. The picture is the sum of the digits as a saw, rising by one and falling by nine for each wheel that goes back to zero. Close with x.logic.machines.odometer. Its second part shows that the account fails if one may also go down.
9. **Why must a program be allowed to run for ever?** 1 atoms.
   - *Answer:* Because a list of programs that all stop is never complete, as soon as the list can be run. Programs are texts, so they can be numbered. Go down the diagonal, let the $n$-th program work on the number $n$, and add one. This is again a function with a value everywhere, it can be computed, and no program in the list computes it. A list that a program can run, and that contains all computable functions with a value everywhere, escapes only since some of its programs do not stop on their own number.
   - *Opening:* Somebody sells a programming language in which every program is guaranteed to stop. The interpreter, which runs any given program of this language, stops every time too. Can one write the interpreter in the language itself?
   - *Afterwards the reader can* find a computable function that a given list of total functions misses
   - *Afterwards the reader can* say where the argument fails for partial functions, and what follows instead
   - *Afterwards the reader can* explain why adding the missing function to the list does not help
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Computable partial functions, and the search that may not end.
   - *Helped by* [What is always larger?](logic.md#sizes): There the diagonal shows that no list contains all sets of numbers.
   - *Leads to* [Does it matter how a question is written down?](#little-machine): The programs were numbered here. Does the choice of the numbers matter?
   - *Leads to* [How can one machine do the work of all machines?](#no-procedure): There is a list of all computable partial functions, and one program runs the whole list. So on its diagonal some program does not stop, and one asks if this can be known in advance.
   - *Leads to* [What does a program not know about programs?](logic.md#one-argument): The halting problem, and two sets that no program can separate, come from the same diagonal.
   - *For the writer:* The answer to the opening is no, if the language can put programs together, add one and use an input twice, and the reader should find it alone with a table of values. The wrong turn is to repair the list by adding the new function, and x.logic.machines.repair follows it to the end. Say in one sentence how programs become numbers. They are finite texts, and one orders them by length and then by the alphabet. The next page asks whether this choice matters. Do not speak of a paradox. Write out what the equation $d=F_e$ says at the place $e$ for a partial $F$. It says $F(e,e)+1=F(e,e)$, and for a value that does not exist this is no contradiction, since both sides are undefined. This is where partial functions earn their place. The picture is the table with a hole on the diagonal exactly where the row of $d$ crosses it.
10. **Does it matter how a question is written down?** 1 atoms.
   - *Answer:* Not if there are programs that translate between the two ways of writing in both directions. Then the same questions can be decided. Without such programs it can matter completely. The programs can be numbered so that those that stop on their own old number get the even new numbers, and a question that no program answers is then answered by the last digit.
   - *Opening:* A machine gets numbers, and we want to ask it about graphs, words and programs. So somebody has to number them first. Suppose this person gives the even numbers to the programs that stop when they are given their own old number, and the odd numbers to all others. Has the machine found out anything if it looks at the last digit?
   - *Afterwards the reader can* show that two ways of numbering are equally good by giving both translations
   - *Afterwards the reader can* turn a translation in one direction into a statement about which questions can be decided
   - *Afterwards the reader can* say what is meant when one speaks of a decidable question about things that are not numbers
   - *Needs* [Why must a program be allowed to run for ever?](#little-machine): The numbered list of all programs, and the diagonal.
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Composition and search, which make new programs from old ones.
   - *Needs* [What does a map do to the subsets of a set?](logic.md#maps): The inverse image of a set under a map.
   - *Helped by* [When is a sentence true?](logic.md#sentences): Formulas are among the things that get numbers later.
   - *Leads to* [How does one unsolvable question make others?](#no-procedure): A translation in one direction carries a question that no program answers to another one.
   - *Leads to* [What does it mean to reduce one problem to another?](#hard): The same translation, with a bound on its time, compares problems by how hard they are.
   - *Leads to* [What is a negative number, and what is a fraction?](logic.md#numbers): A fraction has many names $\frac ab$. There one asks which operations do not depend on the name, and here which questions stay decidable.
   - *For the writer:* The page needs one set that is not decidable, and it proves this for the set $K$ of the programs that stop on their own number, in four lines. If $K$ were decidable, a search would give a program that stops on $n$ exactly if $n$ is not in $K$. Let $e$ be its number. Then $e$ is in $K$ exactly if $e$ is not in $K$. This needs the numbered list, but no machine that runs all others. The inquiry on questions that no procedure answers begins there and says what the fact means. Define decidable first. The function that is $1$ on the set and $0$ outside is computable. The wrong turn is the refuted claim, that being decidable belongs to the set of things alone. It breaks where the proof composes with the translation, which exists as a map but not as a program. Let the reader check numbers written in base two and in base ten, where the translations are programs. The names may repeat, so one thing can have many. The picture has one cloud of things with two rows of numbers, and arrows between the rows. Close with x.logic.machines.translate-back.

<a id="finite-memory"></a>

### What can be recognised with a finite memory?

Read a word letter by letter and ask after each letter which continuations would still be good. If only finitely many different answers occur for all words together, a finite memory is enough, and these answers are the states of the smallest automaton. If infinitely many occur, no finite memory is enough. Guessing, going back, writing patterns and calculating in a finite monoid change the size of a description, sometimes very much, but not the languages that can be reached. And because a finite memory must repeat itself, finitely many tests decide what such a machine will ever accept, as soon as a bound for the number of its states is known.

*What belongs here.* A reading belongs if it asks what has to be remembered while a word is read, compares ways of describing the languages that a finite memory can recognise, or shows where these languages end and what lies just beyond. Machines whose memory grows belong to the little machine. Questions about them that no program answers belong to the inquiry on such questions. Infinite sequences of symbols belong to dynamics.

1. **What must be remembered of a number that is read digit by digit?** 1 atoms.
   - *Answer:* For divisibility by three only the remainder so far. A deterministic automaton is a finite set of such memories, with a rule how each letter changes them. Two automata can run side by side, so what is recognised separately is also recognised together.
   - *Opening:* Somebody reads you a binary number, one digit at a time, beginning on the left. It may have a million digits, and you never know which one is the last. When the voice stops you must say at once whether the number is divisible by $3$. You have a pencil and a very small piece of paper. What do you write on it?
   - *Afterwards the reader can* turn a rule for remainders into an automaton and follow a word through it
   - *Afterwards the reader can* put two automata side by side for a condition with "and", "or" or "not"
   - *Afterwards the reader can* explain why no fixed number of last digits decides divisibility by three
   - *Needs* [What can one still do when only remainders are kept?](numbers.md#division): The remainder of $2x+a$ depends only on the remainder of $x$ and on $a$.
   - *Needs* [What are the natural numbers, if all we know is what comes next?](logic.md#numbers): Induction along a word, one letter at a time.
   - *Leads to* [When does an automaton remember too much?](#finite-memory): Three states are enough. Could two be?
   - *Leads to* [What does guessing give to a finite memory?](#finite-memory): Of the other rules in the theorem on closure, the one for $KL$ asks where to cut a word. An automaton does not know this.
   - *Leads to* [Can one tell by watching whether a machine will stop?](#little-machine): An automaton is a system whose runs always end, since each step uses up a letter. What happens if a machine need not go forward?
   - *For the writer:* The language $D$ of the binary words with a number divisible by $3$ stays through the whole inquiry. Let the reader first try to keep the last digits, as one does for divisibility by $2$, $4$ or $5$ in the decimal system. It fails, because $0w$ and $1w$ end alike and differ by a power of two. Then write the number of $ua$ as $2[u]+a$ and draw three circles. State before the definition what the paper must hold. The empty word counts as the number $0$ and is accepted. Show only the first two paragraphs of the definition, since nondeterministic automata come two pages later, and say there what a regular language is. Of the theorem on closure prove only part (a), with pairs of states, and with accepting and other states exchanged for the complement. This is Step 1 of the proof and does not use the sentence on nondeterministic automata before it. Say why the exchange is allowed, namely that each word leads to exactly one state. The page on guessing breaks it. Say also that $x\cdot a$ means the state after the letter $a$, not a product of numbers. The picture is the graph of $D$ with three states, drawn in the way that all later pages repeat. Close with a drill, for which the writer supplies the key. Build an automaton for the words over $\{a,b\}$ in which $aa$ does not occur, and say what each state means. Every state needs an arrow for every letter, so there is a third state for words that are already lost. That three states are necessary is part (a) of x.logic.finite.no-double, on the next page.
2. **When does an automaton remember too much?** 1 atoms.
   - *Answer:* When two of its states have the same future, that is, when the same words lead from them to acceptance, or when a state is never reached. What must be remembered of a word $u$ is the set $u^{-1}L$ of its good continuations and nothing else. So the smallest automaton for a language is determined by the language, and its states are these sets.
   - *Opening:* Now the voice begins with the units. You add up digit times weight modulo $3$. The weights are $1,2,4,8$ and so on, with the remainders $1,2,1,2$. So you note the remainder of the sum and the remainder of the next weight, which makes six possible notes, and every one of them does occur. Do you need all six?
   - *Afterwards the reader can* find the sets $u^{-1}L$ of a language and build the automaton whose states they are
   - *Afterwards the reader can* prove that no smaller automaton exists, by naming a word that tells two states apart
   - *Afterwards the reader can* put together the states of an automaton that have the same future
   - *Needs* [What must be remembered of a number that is read digit by digit?](#finite-memory): Automata, and the first automaton for $D$.
   - *Helped by* [Why need the isomorphism theorems be proved only once?](algebra.md#structures): Every automaton whose states are all reached maps onto the smallest one, as a structure maps onto its quotient.
   - *Leads to* [What does a word do to all states at once?](#finite-memory): The set $u^{-1}L$ says what may follow $u$. What may stand on both sides of it?
   - *Leads to* [What is out of reach for a finite memory?](#finite-memory): The theorem also speaks about languages for which there are infinitely many futures.
   - *Leads to* [What is a subshift?](dynamics.md#symbols): For a subshift one asks again which words may follow a word. There are only finitely many answers exactly if the sequences are the labels along the walks in a finite graph.
   - *Leads to* [How many words must one test to know a language?](#finite-memory): How does one find the pairs of states with the same future in a large automaton? Sorting the states does it.
   - *For the writer:* The wrong turn is that an automaton without useless states is the smallest one if every state is reached. The six states of the opening refute it. Let the reader compare what the notes $(1,1)$ and $(2,2)$ still allow. Only then write $u^{-1}L$. Prove in this order that equal states give equal futures, that futures can themselves be states, and that they form the smallest automaton. Say that uniqueness is up to names of states. Then compute the sets $u^{-1}D$. There are three, one for each remainder, and it is remarkable that reading from either end leads to the same automaton in the end. The atom gives the reason, since $2$ is its own inverse modulo $3$. Draw the six states with three bands around the pairs. Close with x.logic.finite.no-double, part (a), and x.logic.automata.divisible. The second asks for each odd modulus, and the reader has to find a word that tells two remainders apart.
3. **What does guessing give to a finite memory?** 1 atoms.
   - *Answer:* Shorter descriptions, but no new languages. A deterministic automaton follows all guesses at once, since it needs to remember only the set of states that are possible now. The price is that $n$ states may become $2^n$, and for some languages at least $2^{n-1}$ are really needed.
   - *Opening:* A voice reads letters $a$ and $b$ and stops without warning. Was the tenth letter from the end an $a$? A lucky machine manages with eleven states. At some $a$ it says "this is the one" and counts nine further letters. If the reading stops exactly then, it was right. What does an honest machine have to remember?
   - *Afterwards the reader can* build the automaton of subsets and leave out the subsets that are not reached
   - *Afterwards the reader can* say when a nondeterministic automaton accepts, and why its complement needs care
   - *Afterwards the reader can* give a language for which guessing saves exponentially many states
   - *Needs* [What must be remembered of a number that is read digit by digit?](#finite-memory): Deterministic automata.
   - *Needs* [When does an automaton remember too much?](#finite-memory): The lower bound compares futures.
   - *Leads to* [Which languages can be described by a pattern?](#finite-memory): With guessing one can cut a word at the right place. So one can build languages by putting them one after the other.
   - *Leads to* [What does a conversation cost?](#lower): Any two of the words that must lead to different states are told apart by some continuation, which may be different for each pair. The same way of thinking, pair by pair, gives lower bounds for messages.
   - *For the writer:* Give the reader time to build the honest machine for the third letter from the end. It remembers the last three letters, so eight states. At the start it pretends that $bbb$ has been read, so shorter words need no states of their own. Then define the nondeterministic automaton with arrows, where a word is accepted if some path is good. No chance is involved, and nobody has to find the path. The set of possible states is the main picture. Colour the states that are possible and let the colours move with each letter. The wrong turn is to exchange accepting and other states in order to get the complement. The refuted claim shows a word that is accepted before and after, with one letter and two states. Close with x.logic.automata.halves, without a hint. Afterwards compare two solutions. One guesses the state in the middle and checks it. The one in the atom keeps the state after $u$ and the set of all states from which some word of length $|u|$ leads to acceptance.
4. **Why does turning an automaton round twice make it smallest?** *(tangent)* 2 atoms.
   - *Answer:* Because a set of states has a name when one looks backwards. If every state of a deterministic automaton is reached, then after all arrows are turned round different sets of states have different futures. So turning round and taking subsets gives the smallest automaton for the words read backwards. Doing it once more brings the language back, and the automaton is again the smallest one.
   - *Opening:* Take any automaton, even a clumsy one that guesses. Turn all arrows round, and let accepting and initial states change places. Follow all guesses at once and keep only the sets that are reached. Do the same again. Nowhere have two states been compared. How large is the result?
   - *Afterwards the reader can* carry out the two rounds on a small automaton
   - *Afterwards the reader can* explain why the futures of different sets are different after turning round
   - *Needs* [What does guessing give to a finite memory?](#finite-memory): The automaton of subsets, restricted to the sets that are reached.
   - *Needs* [When does an automaton remember too much?](#finite-memory): An automaton is the smallest if all states are reached and have different futures.
   - *Leads to* [How many words must one test to know a language?](#finite-memory): A second way to the smallest automaton sorts the states instead of turning the arrows.
   - *For the writer:* Of the theorem on closure only part (d) is used, that the words read backwards form a regular language, and turning round is its proof. The main step is that every state of a deterministic automaton whose states are all reached is reached by some word. This word, read backwards, leads after turning round from a set $S$ to acceptance exactly if the state is in $S$. So the words name the elements of $S$. The picture is the guessing automaton with four states for the words over $\{a,b\}$ whose third letter from the end is $a$. Turned round, with subsets, it has five states, the empty set among them. Turned round again it has eight, and no deterministic automaton for the language has fewer. The wrong turn is to expect that the first round already gives the smallest automaton for the language itself. It gives an automaton for the words read backwards, and this one is sure to be the smallest only if the automaton at the beginning was deterministic with all states reached. For the guessing automaton with the initial states $1,2$, the accepting state $0$ and the arrows $1\xrightarrow{a}0$, $2\xrightarrow{b}0$ the first round gives four states, and three are enough. A second warning is that the result may be much larger than the automaton at the beginning, and that the first round may be larger than both. Close with the task to carry out both rounds for the automaton with six states for $D$, for which the writer supplies the key.
5. **Which languages can be described by a pattern?** 2 atoms.
   - *Answer:* Exactly the regular ones. A pattern is built from single letters, a sign for the empty word and one for the empty language, with "or", "followed by" and "any number of times". From a pattern one builds an automaton that guesses, and from an automaton one obtains a pattern by allowing the inner states of a path one after the other.
   - *Opening:* The pattern $(0\cup1(01^*0)^*1)^*$ describes binary words. Here $\cup$ means "or", pieces written side by side follow one another, and the star says that the letter or bracket just before it is taken any number of times, also not at all. Try some words that fit, for example $11$, $110$, $1001$ and $1111$, and read them as numbers. What do they have in common, and how would anybody find such a pattern?
   - *Afterwards the reader can* read and write regular expressions
   - *Afterwards the reader can* build an automaton for a product and for a star of languages
   - *Afterwards the reader can* find an expression from an automaton by allowing one more state inside the paths at each step
   - *Needs* [What does guessing give to a finite memory?](#finite-memory): The automaton for a product guesses where to cut.
   - *Needs* [What must be remembered of a number that is read digit by digit?](#finite-memory): The automaton for $D$, and closure under union.
   - *Helped by* [How many solutions does a system of linear equations have?](linear.md#elimination): There one deals with one unknown at a time, here with one state at a time. The two are only alike.
   - *Leads to* [How many words must one test to know a language?](#finite-memory): Two patterns can look quite different and mean the same. Can one find out whether they do?
   - *Leads to* [What do rules add that call themselves?](#finite-memory): In a pattern pieces are repeated. What if a piece may contain a smaller copy of itself?
   - *For the writer:* The pattern of the opening is the running language $D$. Do not say this at once. A short table of values lets the reader guess it, and the proof is the way from the automaton with three states. Let $L^k_{pq}$ be the words that lead from $p$ to $q$ with only the first $k$ states inside the path. Use $L^k_{pq}=L^{k-1}_{pq}\cup L^{k-1}_{pk}(L^{k-1}_{kk})^*L^{k-1}_{kq}$, and allow the states in the order $2$, $1$, $0$. When $2$ is allowed, there is the loop $01^*0$ at state $1$. When $1$ is allowed as well, there is the loop $1(01^*0)^*1$ at state $0$, beside the loop $0$. For the converse prove parts (b) and (c) of closure. The union is part (a), from the first page, and part (d) is not needed. Say that $0$ in a pattern is short for the language $\{0\}$. The wrong turn is in the star. For $K^*$ one is tempted to make the initial state accepting and to go back from the end to the beginning. Try it with $K=\{0\}^*\{1\}$ and the automaton that waits in its initial state while it reads $0$. The changed automaton accepts $0$, which is not in $K^*$. A new initial state repairs this. Programs that search a text know many further signs, and some of them leave the regular languages. The page uses only the three operations. Close with x.logic.finite.no-double, parts (b) and (c), where the words are counted by their last letters.
6. **What does a word do to all states at once?** 2 atoms.
   - *Answer:* It is a map from the set of states to itself, and the maps of all words form a finite monoid. For the smallest automaton two words give the same map exactly if they may be exchanged inside every word without changing whether it belongs to the language. So every language determines a monoid, and it is regular exactly if this monoid is finite.
   - *Opening:* The words $1$ and $01$ are the same number. If somebody has dictated a long binary number and you replace a $1$ somewhere in the middle by $01$, may the answer to the question about divisibility by $3$ change?
   - *Afterwards the reader can* calculate the map that a word gives on the states, and multiply such maps in the order of reading
   - *Afterwards the reader can* find the smallest monoid of a small language
   - *Afterwards the reader can* show by a surrounding that two words with the same value may not be exchanged
   - *Needs* [When does an automaton remember too much?](#finite-memory): States are futures, and the smallest automaton is used.
   - *Needs* [Which equivalence relations let the classes calculate?](algebra.md#structures): Words that may be exchanged everywhere form classes, and one calculates with the classes.
   - *Needs* [What do adding, shuffling and turning have in common?](groups.md#group-laws): Groups and inverses, for the six permutations and the closing problem.
   - *Needs* [When does a power return to 1?](numbers.md#division): Some power of $2$ has the remainder $1$ modulo an odd number.
   - *Helped by* [How is a permutation cut into cycles?](groups.md#cycles): For the language $D$ the maps are permutations of three remainders.
   - *Leads to* [What is out of reach for a finite memory?](#finite-memory): Every finite group acts on itself as an automaton. What happens with infinite groups?
   - *Leads to* [What does a finite memory gain if it may walk back?](#finite-memory): A finite table for each word also describes a machine that may turn round.
   - *For the writer:* The wrong turn is the refuted claim, that two words which lead from the beginning to the same state can be exchanged everywhere. In front of the word there is something, and so it does not start in the initial state. Compare $11$ and $101$. Then write under each word the row of the three images. For $D$ the reader finds six rows, all permutations of three things. Say clearly that $q\cdot uv$ means first $u$ and then $v$. Prove the theorem on finite monoids first, and then that the classes of a language form the smallest one. Close with x.logic.finite.digit-group. Its answer for the modulus $7$ is a group of order $21$ that is not commutative. Keep this off the page before the problem.
7. **What does a finite memory gain if it may walk back?** *(tangent)* 2 atoms.
   - *Answer:* No new languages, but sometimes a much smaller machine. For everything that comes later, a beginning $u$ of the word is a finite table. It says in which state the head first leaves $u$ at the right end, and in which state it leaves again for each state in which it comes back. There are only finitely many such tables.
   - *Opening:* Until now the voice could not be asked to repeat anything. Now the word is written on a strip, and the machine may go to and fro on it as often as it likes. It still has only finitely many states and cannot write. Can it find out whether the word consists of some letters $a$ followed by equally many letters $b$, by running to and fro and comparing one letter at a time?
   - *Afterwards the reader can* follow a two-way automaton and say when it accepts
   - *Afterwards the reader can* write the table of crossings of a word
   - *Afterwards the reader can* explain why the walls at both ends change nothing
   - *Needs* [When does an automaton remember too much?](#finite-memory): Finitely many tables give finitely many futures.
   - *Needs* [What does guessing give to a finite memory?](#finite-memory): The language of the $k$-th letter from the end, and the bound $2^k$.
   - *Needs* [What does a word do to all states at once?](#finite-memory): The table takes the place of the map that a word gives on the states.
   - *Leads to* [What may count as one step?](#little-machine): The head may walk but not write. What changes if it may write?
   - *For the writer:* The wrong turn is the plan of the opening, to compare letters one by one. The machine would have to find again the place where it was, and it can leave no mark. That no other plan works follows from the theorem and the second reading. After $a^n$ the word $b^m$ is a good continuation exactly if $m=n$, so there are infinitely many futures. Do not mention the words with as many $a$ as $b$ in any order, since they belong to the closing problem of the next page. Cut the strip after $u$ and draw every crossing of the cut as an arrow. The rest of the word sees only the crossings. One needs two things. In which state does the head first leave $u$ at the right end, if at all? And for each state in which it comes back into $u$ from the right, in which state does it leave $u$ at the right end again, if at all? The first entry is easy to forget. Without it, for a machine that only goes forward, the table would not even know $u$. For the gain use walls $\vdash$ and $\dashv$. Whether the $k$-th letter from the end is $a$ is found out with $k+3$ states. Walk to the right wall, count $k$ places back, look, and walk out at the right in a state for yes or for no. If the left wall comes too early, walk out at the left. A deterministic automaton that only goes forward needs at least $2^k$ states, and $2^k$ are enough. So the gain begins at $k=3$, with six states against eight. In the closing task, with $k=2$, the two-way automaton still has one state more. Close with the task to write this automaton for $k=2$ and the table of the word $ab$, for which the writer supplies the key.
8. **What is out of reach for a finite memory?** 3 atoms.
   - *Answer:* Everything that has infinitely many futures, for example whether a word has the form $a^nb^n$, whether a binary number is prime, and whether a product is the neutral element, if the factors are finitely many generators of an infinite group and their inverses. Often it is quicker to see that in a long word some piece could be repeated. But this second test can fail to notice that a language is out of reach.
   - *Opening:* Divisibility by $3$ needs three states and divisibility by $1001$ needs $1001$. The language of the prime numbers in binary form might need a million states, or a million million. How could one ever be sure that no number of states is enough?
   - *Afterwards the reader can* prove that a language is not regular by naming infinitely many different futures
   - *Afterwards the reader can* use the pumping lemma, and choose the word and the number of repetitions
   - *Afterwards the reader can* say what it means and what it does not mean if all long words can be pumped
   - *Needs* [When does an automaton remember too much?](#finite-memory): The number of futures is the number of states that are needed.
   - *Needs* [When does a power return to 1?](numbers.md#division): Fermat's theorem gives the remainder of a repeated word.
   - *Needs* [Why do they never end?](numbers.md#primes-first): There is a prime number larger than $2^n$.
   - *Needs* [What do adding, shuffling and turning have in common?](groups.md#group-laws): Groups and inverses, for the last theorem.
   - *Helped by* [When have two collections the same number of elements?](combinatorics.md#counting-means): A long word visits some state twice.
   - *Leads to* [What do rules add that call themselves?](#finite-memory): The words $a^nb^n$ are out of reach here, but two simple rules produce them.
   - *Leads to* [What can a machine with one register find out?](#little-machine): With one letter the question is about sets of numbers, and one register that counts finds out the same sets.
   - *Leads to* [How is the word problem solved at a glance?](groups.md#negative): The words for the neutral element of an infinite group are out of reach. But in a hyperbolic group a finite memory can recognise one chosen shortest word for each element.
   - *For the writer:* Begin with $a^nb^n$, where futures work at once. Then prove the same with the pumping lemma, and say who chooses. The opponent gives $n$, you give the word, the opponent cuts it into $xyz$, and you give the number of repetitions. For $a^nb^n$ every allowed cut has $y$ among the $a$, so leaving $y$ out already does it. For the primes futures are hard to name, and the lemma is needed. The heart is the choice of the number of repetitions. Repeating twice or three times proves nothing, since the longer number might be prime again. If the piece is repeated $p$ times, where $p$ is the prime itself, Fermat's theorem gives a multiple of $p$. The proof needs that $p$ does not divide $2^l-1$, and this is why the prime is chosen larger than $2^n$. The theorem on groups is the quiet counterpart. The future of a word is the set of the words for the inverse element, so states are group elements, and the reader who knows the Cayley graph sees that it is the automaton. The wrong turn is that a language in which all long words can be pumped is regular. Show the refuted claim after the lemma has had its success. The picture for the lemma is a path with one loop. Close with x.logic.finite.which-regular, and do not say how many of the three languages are regular. Go on with x.logic.finite.one-letter.
9. **How many words must one test to know a language?** 2 atoms.
   - *Answer:* Finitely many, if a bound for the numbers of states is known. Two automata with $m$ and $n$ states that agree on all words up to the length $m+n-2$ agree on all words. Whether a language is empty or infinite can be seen from short words as well. Without a bound no finite number of tests is enough.
   - *Opening:* Two programmers have built automata with ten states each for the same task. A tester lets both read all words with at most $18$ letters and finds no difference. The manager asks whether a difference might still show up at the length $19$, or at the length one million. What should the tester say?
   - *Afterwards the reader can* find out whether two automata accept the same language, and give a shortest word that tells them apart
   - *Afterwards the reader can* decide whether the language of an automaton is empty, finite or infinite
   - *Afterwards the reader can* find the smallest automaton from a given one, by sorting its states
   - *Needs* [When does an automaton remember too much?](#finite-memory): States that no word tells apart have the same future.
   - *Needs* [What is out of reach for a finite memory?](#finite-memory): The pumping lemma cuts long words short.
   - *Leads to* [How does one unsolvable question make others?](#no-procedure): For automata one can find out whether two of them do the same. For programs Rice's theorem says that no program can decide whether a given one computes the same function as a fixed one.
   - *Leads to* [What do the numbers of words of each length know about a language?](#finite-memory): Two automata with the same number of accepted words of each length may accept quite different words.
   - *For the writer:* Let the reader first guess a bound. A pair of states occurs again after at most $mn$ letters, and this gives a correct bound that is easy to prove, namely that $mn-1$ letters are enough. For ten and ten this is $99$. The tester has only gone to $18$, so this argument leaves the question open, and here the better proof is wanted. Sort the states by what words of length at most $k$ can see. If a round of sorting changes nothing, no later round does. Show the rounds as walls that are added in a row of twenty states. Then count. If all states are accepting or none is, no word tells any two apart. Otherwise the first round makes two classes, and each useful round at least one more. The tester may stop. Without a bound for the states no finite test is enough, since the difference could begin at any length. When the sorting stops, the classes of the states that are reached are the states of the smallest automaton. This answers what the second reading left open. Close with the automata for $D$ with three and with six states. The theorem asks for all words up to the length $3+6-2=7$, and there are $255$ of them. Then let the reader follow pairs of states instead, one from each automaton. Only six pairs are reached, namely $2er$ modulo $3$ together with $(r,e)$, and in each of them both states accept or neither does. So the languages are equal, and no list of words was needed. The writer supplies this key.
10. **What do the numbers of words of each length know about a language?** *(tangent)* 1 atoms.
   - *Answer:* For a regular language they satisfy a linear recurrence from some length on, because words are paths in a finite graph, and paths are counted by the powers of a matrix. So numbers without such a recurrence show that a language is not regular. The converse fails. The words $a^nb^n$ and the words $a^{2n}$ have the same numbers, and only the second language is regular.
   - *Opening:* How many binary words of length $0,1,2,\ldots$ stand for a number that is divisible by $3$? The numbers are $1,1,2,3,6,11,22$. About a third of $2^n$ is clear. But can one find each of them from the ones before, without looking at a single word?
   - *Afterwards the reader can* write the equations for the numbers of words that lead to each state
   - *Afterwards the reader can* find a recurrence from them
   - *Afterwards the reader can* say what a recurrence shows about a language and what it does not show
   - *Needs* [What must be remembered of a number that is read digit by digit?](#finite-memory): Each word leads to exactly one state, so words can be counted by states.
   - *Needs* [What is out of reach for a finite memory?](#finite-memory): The words $a^nb^n$ are not regular.
   - *Needs* [What does a recurrence know about its solutions?](combinatorics.md#series-memory): A sequence with a linear recurrence has a series that is a quotient of two polynomials.
   - *Needs* [What does a determinant say where one cannot divide?](linear.md#determinant): The adjugate matrix gives $(I-XA)C=\det(I-XA)\,I$ without division.
   - *Leads to* [What do powers of the matrix count?](combinatorics.md#spectra): The entry of $A^n$ at the place $(p,q)$ counts the words of length $n$ that lead from $p$ to $q$. The same count of walks holds in every finite graph.
   - *Leads to* [What is a subshift?](dynamics.md#symbols): For a subshift the numbers of words of length $n$ have a rate of growth, $\lim\frac1n\ln|L_n|$, and this is called its entropy.
   - *For the writer:* Do $D$ by hand first. Let $x_n,y_n,z_n$ be the numbers of the words of length $n$ that lead to the states $0,1,2$. Then $x_{n+1}=x_n+y_n$, $y_{n+1}=x_n+z_n$ and $z_{n+1}=y_n+z_n$. This gives $x_{n+3}=2x_{n+2}+x_{n+1}-2x_n$. Then turn the three equations into three equations for series and solve them. The general proof does the same with a matrix. It is important that the automaton is deterministic. The wrong turn is to count paths in an automaton that guesses, where one word may have several paths. The second wrong turn is the refuted claim. The picture is the graph of $D$ with the numbers $x_n,y_n,z_n$ written into the states, round by round. Close with x.logic.finite.no-double once more. Part (c) was solved by looking at the last letters. Now find the same recurrence from the automaton with three states of part (a). Then ask whether the words $a^{n^2}$ form a regular language.
11. **What remains of a language if letters may be left out?** *(tangent)* 2 atoms.
   - *Answer:* Always a regular language, however complicated the language was. In every infinite sequence of words one word can be obtained from a later one by leaving out letters. So among the words that can no longer be obtained only finitely many are minimal. A word can be obtained exactly if it contains none of these, and this can be tested with a finite memory. But the theorem does not say how to find them.
   - *Opening:* Write down a prime number and leave out digits until a prime number remains from which nothing can be left out without losing this property. From $1409$ one comes to $409$ by leaving out one digit, or to $19$ by leaving out two. For the decimal system the list of the primes at which one can end up in this way is known. It has $26$ members, and the largest is $66600049$. Why must such a list be finite, for the primes and for every other set of numbers?
   - *Afterwards the reader can* decide whether one word arises from another by leaving out letters
   - *Afterwards the reader can* follow the proof with a smallest bad sequence
   - *Afterwards the reader can* explain why a proof that a finite list exists need not give the list
   - *Needs* [What must be remembered of a number that is read digit by digit?](#finite-memory): Regular languages, their unions and complements.
   - *Leads to* [How can one machine do the work of all machines?](#no-procedure): The finite list exists for every language. For a program $P$ let $L$ be the set of the words $a^n$ such that $P$ stops within $n$ steps. One can decide which words are in $L$. But its list of minimal words is empty exactly if $P$ never stops, and no program finds this out for every $P$.
   - *Leads to* [Which orders have no infinite bad sequence?](logic.md#strength): The same proof works if the letters are ordered and one may also replace a letter by a smaller one, as long as the order of the letters has no infinite bad sequence.
   - *For the writer:* The wrong turn is to look for the reason in the prime numbers. Nothing about them is used, and any set of words has such a list. A second one is to order words by length only, which gives finitely many words of the smallest length but not all minimal ones. The minimal ones need not have the same length. Prove Higman's theorem with a bad sequence whose words are chosen as short as possible one after the other, and say where a choice is made. Then prove the theorem on languages. To find $a_1\cdots a_k$ inside a word, wait for $a_1$, then for $a_2$, and so on. This is a deterministic automaton with $k+1$ states, so the page needs only unions and complements. Draw two words under each other with lines from the letters of the shorter to those of the longer one, which do not cross. The list of minimal primes is quoted from J. Shallit, Minimal primes, Journal of Recreational Mathematics 30 (1999/2000), pages 113 to 117. Its minimality is to be read with the empty word left out, and a word that begins with $0$ is not counted as the form of a number. The page proves only that the list is finite. Close with the task to find the minimal words for the numbers that are divisible by $5$ and greater than $0$, in binary form. There are two, $101$ and $1111$, and one proves it by counting the ones. The writer supplies the key.
12. **What do rules add that call themselves?** *(tangent)* 1 atoms.
   - *Answer:* Nesting. A context-free grammar replaces symbols by words that may contain the symbols again, so it can produce balanced brackets, which no finite memory checks. In a long word again something can be repeated, but now in two places at the same time. Three equal numbers are out of reach even for these grammars, and with them closure under intersection is lost.
   - *Opening:* A program checks whether the brackets in a formula fit. In $((\,)(\,))$ they do, in $(\,)\,)\,(\,(\,)$ they do not, although there are three of each kind. How many states does it need, if formulas may be arbitrarily deep? How many, if nobody ever nests more than five?
   - *Afterwards the reader can* write a grammar for a nested structure and draw derivation trees
   - *Afterwards the reader can* use the pumping lemma with two places
   - *Afterwards the reader can* say what a bound for the depth of nesting changes
   - *Needs* [What is out of reach for a finite memory?](#finite-memory): Pumping in one place, and languages that are not regular.
   - *Needs* [When does an automaton remember too much?](#finite-memory): The states for a bounded depth are counted by futures.
   - *Helped by* [Why do brackets, trees and polygons have the same numbers?](combinatorics.md#series-memory): The words of balanced brackets are cut at the first return, as there.
   - *Leads to* [What can a finite list of words hide?](logic.md#undecidable-math): For two automata one can find out whether some word is accepted by both. For two grammars no program can.
   - *For the writer:* A word is balanced if at the end there are as many closing as opening brackets and at no place more closing ones. Draw the height as a walk. The first wrong turn is to count only the totals, and the second word of the opening refutes it. The second one is that a grammar with $S\to aSb$ and $S\to\varepsilon$ is enough, which misses brackets that stand side by side. For the pumping lemma draw a tree, find a variable twice on a long path, and put one part of the tree into the other. The lemma for automata is the same picture with a path in place of the tree. For the intersection use $a^nb^nc^n$. Both conditions alone are easy. A memory that is a stack can follow one of them at a time. Say only this about stacks, since the library has no page on such machines yet. That no program finds out whether two grammars have a common word is quoted from logic.diagonal.post-grammars. Say in two lines near the beginning that nothing is lost. Take a variable $X_q$ for each state of an automaton, the rules $X_q\to aX_{q\cdot a}$, and $X_q\to\varepsilon$ for accepting $q$. Close with x.logic.finite.brackets, whose answer for the depth $5$ is seven states. Keep this off the page before the problem.

<a id="no-procedure"></a>

### Is there a question that no procedure can answer?

Yes. One program can run every program, and for this reason no program can tell of every program whether it stops on its own number. Waiting confirms that a program stops and never that it does not. So some questions have a procedure for yes and none for no, and others have none for either. A translation carries such an impossibility from one question to the next, and in the end no question about what programs compute can be decided, unless its answer is the same for all programs. But "no procedure" always speaks of infinitely many cases at once. For each single case there is a program with the right answer, perhaps without anybody knowing which one it is.

*What belongs here.* A reading belongs if it asks what a program can find out about all programs, what waiting can confirm, or how one impossibility gives another. Equations, words and grammars have an inquiry of their own, and so has the argument that Cantor, Russell, Gödel and Turing share. Questions of how hard one undecidable problem is beside another belong to degrees, and translations with a bound on their time to the inquiry on hard problems.

1. **How can one machine do the work of all machines?** 1 atoms.
   - *Answer:* It gets the number of a program together with the input, and does what that program would do. With a clock added it always comes to an end and says either "finished, with this value" or "not yet". Inputs can be built into programs, and this is again done by a program.
   - *Opening:* Your phone was not rebuilt when you installed a game. Something was sent to it, and it was only a long row of zeros and ones. What was already in the phone, so that this row could become a game?
   - *Afterwards the reader can* say what the universal function gets and what it gives back
   - *Afterwards the reader can* read the clock $T(e,x,t)$, and say what the value $0$ means and what it does not mean
   - *Afterwards the reader can* build an input into a program, and find the number of a program put together from two others
   - *Needs* [Why must a program be allowed to run for ever?](#little-machine): Programs as texts with numbers, and why some do not stop.
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Computable partial functions, and a run written as a table with one row for each time.
   - *Leads to* [Can one know in advance whether a program will stop?](#no-procedure): The clock says "not yet". Can some program say "never"?
   - *Leads to* [Can a program use its own number?](logic.md#one-argument): Since numbers can be built into programs, a program can even get hold of its own number.
   - *For the writer:* Show first the table of a run from the page on what can be built. A program that gets the number $e$ can find the lines of the program $e$ and write down this table row by row. This is the idea of the proof, and details of the coding stay short. Then the clock. If $T(e,x,t)=y+1$, the computation has ended with $y$, and the same holds for all large $t$. If $T(e,x,t)=0$, it has not ended by this time. The wrong turn is to let the universal program report "never" when the clock shows $0$ for long enough. Nothing in the clock says how long is enough, and the third page shows that no program can. Say that "$t$ steps" is counted by this clock and need not be the number of steps of a register machine. The picture is a table with one row for each program and one column for each input, some cells empty, and one program that can start the work in any cell. Close with x.logic.procedures.compose.
2. **Can a question be decidable although nobody knows the answer?** *(tangent)* 1 atoms.
   - *Answer:* Yes. Decidable means that a program with the right answers exists, not that somebody can point to it. For a single question one of the two programs "yes" and "no" is right. So undecidability is never about one case, it is about one program for infinitely many cases.
   - *Opening:* Is there a row of a hundred sevens somewhere in the digits of $\pi$? A row of a million? You are asked for a program that gets a number $n$ and says whether $n$ sevens in a row occur. It must always stop and always be right. Nobody can answer the question for every $n$. Does such a program exist?
   - *Afterwards the reader can* prove that a program exists without saying which one it is
   - *Afterwards the reader can* tell "for every $N$ there is a program" from "there is a program for every $N$"
   - *Afterwards the reader can* say why a single unsolved problem is not an undecidable question
   - *Needs* [How can one machine do the work of all machines?](#no-procedure): The list of programs, for the question about a single number.
   - *Needs* [What can a proof by induction use?](logic.md#numbers): The least number that is missing in the set.
   - *Leads to* [Can one know in advance whether a program will stop?](#no-procedure): So one program for all numbers has to be asked for. Now the answer can be no.
   - *Leads to* [What does a term compute?](logic.md#proofs-programs): There a proof that something exists has to come with a way to find it.
   - *For the writer:* Let the reader first search the digits. This stops if the row occurs and goes on for ever if it does not, so it is not the program that was asked for. The second wrong turn is to conclude that there is none. Then draw the set as a bar that begins at $0$. Either it goes on without end, or it stops somewhere. For each case there is a program, and one of the cases holds. This is part (b) of the theorem, and part (a), that finitely many exceptions do not matter, is used on the next page. Many readers feel cheated here. Take this seriously and say what the word decidable promises and what it does not. The refuted claim about a single number $e$ is the same thought once more, and it prevents the most common misunderstanding of the next page. The refuted claim about subsets shows that a part of an easy set can be hard. It quotes the next page for the set $K$, so the writer places it as an outlook at the end. Close with x.logic.procedures.one-by-one, where the reader needs the set $K$ from the page on whether names matter.
3. **Can one know in advance whether a program will stop?** 2 atoms.
   - *Answer:* Not by one program for all programs. It would also have to judge a program that asks it about itself and then does the opposite. Nor can a program compute from a program a time after which it is safe to give up. Every rule of this kind gives up too early on infinitely many programs that do stop.
   - *Opening:* A program tries $4,6,8,10,\ldots$ and stops at the first even number that is not a sum of two primes. Does it stop? Nobody knows. How much would you pay for a machine that looks at a program and tells you whether it will stop?
   - *Afterwards the reader can* turn an open question about all numbers into a question whether one program stops
   - *Afterwards the reader can* prove that the halting problem is not decidable, and say where the proof uses its assumption
   - *Afterwards the reader can* show that no rule for giving up that can be computed is safe
   - *Needs* [How can one machine do the work of all machines?](#no-procedure): The list of all programs and the clock.
   - *Needs* [Does it matter how a question is written down?](#little-machine): The set $K$ of the programs that stop on their own number, and a first proof that it is not decidable.
   - *Helped by* [What is always larger?](logic.md#sizes): The same diagonal, for sets in place of programs.
   - *Leads to* [What can one find out by waiting?](#no-procedure): Nobody can say "never" for every program. But "it stops" can always be found out.
   - *Leads to* [What does a program not know about programs?](logic.md#one-argument): The same argument belongs to a family. There it is compared with its relatives.
   - *Leads to* [Can one tell by watching whether a machine will stop?](#little-machine): With a memory that has a known bound one can say when to give up. Here nothing bounds the memory.
   - *For the writer:* The proof that $K$ is not decidable has been given in four lines on the page about names. Recall it, and this time tell it as a story of a program that is asked about itself. Then say what it means. The machine of the opening would settle Goldbach's conjecture and every other claim that all numbers have a property which can be tested. The page does not say that these claims cannot be settled one by one. The wrong turn is a generous rule. Wait a million steps, or ten to the length of the program, or anything else that can be computed from the program. The theorem on waiting breaks all of them at once, and its proof needs only that finitely many exceptions could be written into a program. The picture is the diagonal of the table from the first page, with a light that is on where the computation ends. Close with the question whether there is a total computable function $w$ such that every program that stops on its own number does so within $w(e)$ steps, except for ten programs. The writer supplies the key, which is that finitely many exceptions are no help.
4. **What can one find out by waiting?** 3 atoms.
   - *Answer:* The membership in a set that a program can list, and nothing else. To list the programs that stop one must not wait for any of them to the end, but give each a little time and come back. If waiting confirms the yes and waiting confirms the no, then the question can be decided, since one waits for both at once.
   - *Opening:* A hundred programs are running, and more are started all the time. You have one screen and can look at one of them at a time. You want to see each one that stops, sooner or later. In which order do you look?
   - *Afterwards the reader can* run infinitely many computations side by side
   - *Afterwards the reader can* move between a listing, a search and a domain
   - *Afterwards the reader can* prove that a set is decidable by listing it and its complement
   - *Needs* [Can one know in advance whether a program will stop?](#no-procedure): The set $K$, which can be listed and not decided.
   - *Needs* [What is a negative number, and what is a fraction?](logic.md#numbers): Pairs of numbers can be written in one row.
   - *Leads to* [What does a list tell if it comes in order?](#no-procedure): A list may come in any order. What if it comes in the natural one?
   - *Leads to* [Which sets of numbers can one equation describe?](logic.md#undecidable-math): The sets that a program can list are exactly the sets that a polynomial equation describes.
   - *Leads to* [What can a theory of arithmetic not prove about itself?](logic.md#one-argument): The theorems of a theory can be listed. The complement of $K$ cannot, and so some truths have no proof.
   - *For the writer:* The wrong turn is to finish the first program before looking at the second. If the first never stops, nothing else is ever seen. Draw a grid with programs to the right and time upwards, and walk along its diagonals. This walk is a bijection between pairs and numbers, and it is the only idea in most proofs of the page. Prove the three descriptions of listable sets in a circle. Then the theorem that a set is decidable exactly if it and its complement are listable, with two races that run at the same time. It follows at once that the complement of $K$ is not listable. Then the rules for unions, intersections and projections. Let the reader notice that a complement is not among them. Close with a problem for which the writer supplies the key. If a listable set $S$ and a listable set $S'$ together contain all numbers, show that there is a decidable set $C\subseteq S$ whose complement lies in $S'$. One waits which of the two confirms first.
5. **What does a list tell if it comes in order?** *(tangent)* 1 atoms.
   - *Answer:* Whether a number is missing. A nonempty set can be listed without ever going back exactly if it is decidable. And from a list of an infinite set in any order one can pick a part that comes in order. So each infinite listable set has an infinite decidable part.
   - *Opening:* The winning numbers of a lottery are read out, one after the other, and nobody knows how many there are. Yours is $57$. When may you go home? Does it help if the numbers are read in increasing order?
   - *Afterwards the reader can* decide a set from a list in increasing order
   - *Afterwards the reader can* pick an increasing list out of a list in any order
   - *Afterwards the reader can* notice where a proof does not say which of two cases holds
   - *Needs* [What can one find out by waiting?](#no-procedure): Listable sets.
   - *Needs* [Can a question be decidable although nobody knows the answer?](#no-procedure): A program may exist although one cannot say which one it is.
   - *Leads to* [What does an oracle add?](logic.md#degrees): Between the decidable sets and $K$ there are others that a program can list.
   - *For the writer:* The wrong turn is to sort the list before one reads it. One can sort only a list that has come to its end. A second one hides in the theorem. If the numbers come in order but repeat, and $57$ has not come yet, the last number may be repeated for ever. Then one waits for ever, although $57$ is not in the set. The proof escapes since in this case the set is finite, and a finite set is decidable. It does not say how to see from the list that this case has come. This is the thought of the page on unknown answers again. If the values grow strictly, the trouble is gone. The picture is a staircase, and one waits until it has passed the height $57$. Close with x.logic.diagonal.decidable-part.
6. **How does one unsolvable question make others?** 1 atoms.
   - *Answer:* By a translation that a program carries out. If every case of the old question becomes a case of the new one with the same answer, a procedure for the new question would answer the old one. So one translates from the question that is known to be hard into the one that is to be judged. Every question that waiting can confirm translates into the halting problem.
   - *Opening:* Somebody has built a machine that can do only one thing. It tells of every program whether it stops on the input $0$. You would like to know whether the program with the number $x$ stops on the input $x$. Which program do you hand over?
   - *Afterwards the reader can* write a translation and check it in both directions
   - *Afterwards the reader can* use it for "not decidable" and for "not listable"
   - *Afterwards the reader can* say why a translation in the wrong direction proves nothing
   - *Needs* [Can one know in advance whether a program will stop?](#no-procedure): The set $K$ is not decidable.
   - *Needs* [What can one find out by waiting?](#no-procedure): Listable sets, and the complement of $K$, which is not listable.
   - *Needs* [How can one machine do the work of all machines?](#no-procedure): A number can be built into a program by a program.
   - *Helped by* [Does it matter how a question is written down?](#little-machine): The translation from old names to new ones was of this kind.
   - *Leads to* [Can one read off from a program what it does?](#no-procedure): One translation has settled three questions about programs. How many could it settle?
   - *Leads to* [What does it mean to reduce one problem to another?](#hard): The same with a bound on the time of the translation.
   - *Leads to* [What can a finite list of words hide?](logic.md#undecidable-math): Translations lead from programs to words, and from there to grammars and matrices.
   - *Leads to* [What does an oracle add?](logic.md#degrees): A translation asks one question about the other set and copies the answer. What if one may ask many times?
   - *For the writer:* Do the opening first. One hands over a program that ignores its input and carries out the program $x$ on $x$. It must be said that nobody runs it. A program writes this program down, and this always comes to an end, even if the program written down never stops. Here most beginners go wrong. The second wrong turn is the direction. The refuted claim translates the empty set into $K$. Two arrows on the blackboard help, one from the old question to the new one for the translation and one back for the answer. Then define reducible, and prove the four parts of the theorem. The last part says that $K$ is the hardest of the listable sets in this sense. The picture is a box inside a box. The inner one is the machine that somebody has built, the outer one is the machine for $K$ that cannot exist. Close with x.logic.procedures.not-itself.
7. **Can one read off from a program what it does?** 1 atoms.
   - *Answer:* Not by one program for all programs, whatever one asks about the function that is computed, unless the answer is the same for all. This is Rice's theorem. Questions about the text of a program, or about its first hundred steps, are of another kind and can be decided.
   - *Opening:* Thirty students hand in thirty different programs for the same task. All of them should compute the square of a number. Can a program do the marking? It may take as long as it likes, but it must come to an end and be right for every program that anybody could hand in.
   - *Afterwards the reader can* say whether a property of programs depends only on the function that is computed
   - *Afterwards the reader can* prove Rice's theorem by a translation from the halting problem
   - *Afterwards the reader can* see when the theorem does not apply
   - *Needs* [How does one unsolvable question make others?](#no-procedure): Translations from $K$.
   - *Needs* [How can one machine do the work of all machines?](#no-procedure): Different numbers can belong to the same function.
   - *Helped by* [How many words must one test to know a language?](#finite-memory): For automata the same question has an answer, by finitely many tests.
   - *Leads to* [Is there a question for which waiting confirms neither answer?](#no-procedure): Rice's theorem says that no program decides. Can waiting at least confirm that a program is right?
   - *Leads to* [Can a program use its own number?](logic.md#one-argument): There is a second proof, in which a program looks at its own number and does the opposite of what is said about it.
   - *For the writer:* The wrong turn is to test the programs on many inputs. A program may be right on all of them and wrong on the next. The proof takes one function that has the property and the function that is defined nowhere. If the latter does not have the property, let a program first carry out $\varphi_x(x)$ and then compute the former. Otherwise exchange the property and its opposite. Say where it is used that the property depends only on the function. A second wrong turn is to use the theorem for "the program has fewer than ten lines" or "it stops on $0$ within a hundred steps". Both can be decided, and both can differ for two programs with the same function. The theorem does not say that one can never prove a single program right. This happens all the time, and the marker of the opening can also be built if it may answer "I do not know". The picture is the row of all programs, coloured by the function that they compute. A border that can be computed would have to cut some colour in two. Close with the task to sort six properties into those of the text and those of the function, and to say for each whether it can be decided. The writer supplies the key.
8. **Is there a question for which waiting confirms neither answer?** 2 atoms.
   - *Answer:* Yes. Whether two programs compute the same function is one, and whether a program stops on every input is another. Harm that shows itself can be confirmed by waiting, but safety cannot. Every list of safe programs that a program can write misses infinitely many safe ones.
   - *Opening:* A shop for programs wants a scanner. It may be slow and may think about a program for years. But in the end it must approve every harmless program, and it must never approve a harmful one. Can it be built? And what about a scanner that reports every harmful program in the end, and never a harmless one?
   - *Afterwards the reader can* confirm a property by a search over inputs and times at once
   - *Afterwards the reader can* show by two different translations that neither a set nor its complement is listable
   - *Afterwards the reader can* find out for a given property which of its two answers can be confirmed
   - *Needs* [How does one unsolvable question make others?](#no-procedure): Translations carry listability from the second set to the first.
   - *Needs* [What can one find out by waiting?](#no-procedure): Projections and unions, and the complement of $K$.
   - *Leads to* [Can a program that sometimes gives no answer be completed?](#no-procedure): Some programs give no answer in some cases. Can the missing answers be added?
   - *Leads to* [What does an oracle add?](logic.md#degrees): The question whether a program always stops is harder than $K$ in an exact sense.
   - *For the writer:* Call a program harmful if it gives the value $0$ for some input. This stands for any event that one can see when it happens. Say that real scanners judge by the text, and that they may reject harmless programs, which the theorem allows. The wrong turn is learned from $K$. There one of the two answers can be confirmed, and so one expects that for every question the yes or the no can. The pairs of equal programs refute this. The proof needs two programs with opposite behaviour. The first is destroyed when a computation stops, the second is completed by it. Draw both as rows of cells that fill up with time. In the first row the value $0$ stands in the cells at first, and from some cell on there is no value if the computation stops. In the second row there is nothing if the computation never stops, and $0$ everywhere if it does. Then part (b) on the scanner, which says that the scanner cannot be repaired by adding programs to its list by hand. Close with x.logic.procedures.four-questions and x.logic.diagonal.total. The second one asks for the same two programs again.
9. **Can a program that sometimes gives no answer be completed?** *(tangent)* 2 atoms.
   - *Answer:* Not always. There is a program with the only values $0$ and $1$ such that no program that always answers agrees with it wherever it answers. So there are two sets, both of which can be listed, and every rule that decides puts some number on the wrong side.
   - *Opening:* A judge says "guilty" or "not guilty", and sometimes says nothing, however long one waits. To have an answer in every case, somebody proposes to write "not guilty" wherever the judge is silent. Can a program do this? Could a cleverer program at least give some answer in every case, and the judge's own answer whenever there is one?
   - *Afterwards the reader can* explain why silence cannot be replaced by a value
   - *Afterwards the reader can* find for a given total program a number at which it does not complete the diagonal
   - *Afterwards the reader can* separate two sets, or show that no decidable set does it
   - *Needs* [Can one know in advance whether a program will stop?](#no-procedure): The diagonal of the table of all programs.
   - *Needs* [What can one find out by waiting?](#no-procedure): Listable sets that are disjoint.
   - *Needs* [Why must a program be allowed to run for ever?](#little-machine): On the diagonal some program does not stop.
   - *Leads to* [Are there problems that do not help each other?](logic.md#degrees): There is an infinite tree that a program can draw and on which no program finds an infinite path. The completions of a judge like this one form such a tree of choices.
   - *Leads to* [What can a theory of arithmetic not prove about itself?](logic.md#one-argument): A theory that says yes, no or nothing to every sentence is such a judge.
   - *For the writer:* The wrong turn is the proposal of the opening. To write a value where nothing comes one has to know that nothing will come. This only shows that this one way fails. The question whether some other program completes the judge is stronger, and its answer is the theorem. Begin with the function $\varphi_x(x)+1$. A completion $f$ has a number $e$, and at $e$ the value of $f$ would have to be one more than itself. Compare this with the page on programs that may run for ever. There the partial function was not in conflict with itself, since it was undefined at its own number. A total completion has no such way out. Then pass to the two values $0$ and $1$, where one adds one no longer but exchanges them. The picture has two regions that do not touch, and every border that can be computed cuts into one of them. Close with the task to show that the partial function that is $1$ on $K$ and undefined elsewhere can be completed, so that a gap is not always a problem. The writer supplies the key. The constant $1$ does it.

## What it costs

Good methods and the proofs that there are no better ones.

<a id="algorithms"></a>

### Why is an algorithm right, and how fast is it?

1. **How does one sort?** 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence)
2. **What is the shortest way?** 4 atoms.
   - *Needs, traced:* [Why is the largest flow the smallest cut?](combinatorics.md#network)
3. **How are numbers multiplied quickly?** 5 atoms.
4. **How fast can matrices be multiplied?** *(tangent)* 1 atoms.

<a id="hard"></a>

### What separates easy problems from hard ones?

1. **What does it mean to reduce one problem to another?** 5 atoms.
2. **What do more time and space buy?** 3 atoms.
3. **Why is the question P = NP difficult?** 1 atoms.
   - *Needs, traced:* [What do more time and space buy?](#hard)
4. **What does a program prove?** *(tangent)* 2 atoms.
   - *Needs, traced:* [What does a term compute?](logic.md#proofs-programs)

<a id="lower"></a>

### How can one prove that a thing is hard to compute?

1. **What does a conversation cost?** 6 atoms.
2. **Why can few layers not count?** 4 atoms.
   - *Needs, traced:* [How do two counts of one thing prove something?](combinatorics.md#count-first) · [How much must two subspaces share?](linear.md#dimension)
3. **What do almost all functions need?** 2 atoms.
   - *Needs, traced:* [Why can few layers not count?](#lower)

<a id="coins-help"></a>

### Does tossing coins help a machine?

1. **How can one test with chance?** 4 atoms.
   - *Needs, traced:* [For which $n$ are the units modulo $n$ cyclic?](groups.md#cyclic) · [When does a power return to 1?](numbers.md#division) · [When is the power of a sum the sum of the powers?](rings.md#first-rings) · [When do the powers of an element come back?](groups.md#order-of-element) · [Do its values determine a polynomial?](rings.md#polynomial-choices)
2. **What does a function with yes and no look like as waves?** 4 atoms.
   - *Needs, traced:* [How does entropy count?](probability.md#entropy) · [Why may expectations always be added?](probability.md#independence)
3. **Which coordinates matter?** 4 atoms.
   - *Needs, traced:* [What does a function with yes and no look like as waves?](#coins-help) · [How is a product of sums bounded?](analysis.md#inequalities-ana) · [What does convexity give for nothing?](analysis.md#inequalities-ana) · [What is $e$?](analysis.md#series)
4. **Can the coins be replaced?** 0 atoms.
   - *Missing, statement:* The class BPP has polynomial circuits (Adleman) and lies in the second level of the polynomial hierarchy (Sipser, Gács, Lautemann). The question of the title.

<a id="nearly-best"></a>

### How near can one come to a best answer that is too hard to find?

1. **When does a simple rule come close?** 4 atoms.
   - *Needs, traced:* [Why may expectations always be added?](probability.md#independence)
   - *Missing, statement:* A two-approximation for vertex cover, a logarithmic one for set cover, and the $0.878$ approximation of Goemans and Williamson for the largest cut. The inquiry has no approximation algorithm at all.
   - *Missing, statement:* If the travelling salesman problem without the triangle inequality has a polynomial-time approximation within a constant factor then P = NP. The other half.

## Secrets and certainty

Number theory at work.

<a id="share-secret"></a>

### How can two strangers share a secret?

1. **Why does decryption give the message back?** 3 atoms.
   - *Needs, traced:* [When is a product of cyclic groups cyclic?](groups.md#direct) · [When does a power return to 1?](numbers.md#division) · [How many solutions does a system of linear equations have?](linear.md#elimination) · [Why may brackets be forgotten?](groups.md#group-laws) · [Do its values determine a polynomial?](rings.md#polynomial-choices)
2. **How is a large prime found and certified?** 6 atoms.
   - *Needs, traced:* [Why are the units modulo a prime cyclic?](groups.md#cyclic) · [When does a power return to 1?](numbers.md#division) · [When is the power of a sum the sum of the powers?](rings.md#first-rings)
3. **How hard is it to undo a power?** 5 atoms.
   - *Missing, statement:* The group of an elliptic curve in key exchange, and why the generic square-root methods are the best generic ones (Shoup). The library has the methods and the curve; the bound that gives trust is missing.

<a id="convince"></a>

### How can one be convinced without being shown why?

1. **What does an interactive proof add?** 1 atoms.
   - *Needs, traced:* [Do its values determine a polynomial?](rings.md#polynomial-choices) · [What does a binomial coefficient know about primes?](numbers.md#primes-first)
   - *Missing, definition:* An interactive proof and a zero-knowledge proof, with the protocols for graph non-isomorphism and three-colouring. No atom on the inquiry.
   - *Missing, statement:* The sum-check protocol. The one algebraic idea behind the strong theorems.

<a id="quantum-comp"></a>

### What can a quantum computer do sooner?

1. **What does one question instead of many mean?** 2 atoms.
   - *Missing, statement:* Shor's algorithm: period finding by the Fourier transform on $\mathbb{Z}/N$ and the reduction from factoring. The finite Fourier transform and continued fractions are held; the algorithm everyone asks for is absent.

## Calculating with real numbers

A machine keeps finitely many digits and takes finitely many steps. What can still be promised?

<a id="large-systems"></a>

### How does a machine solve a large linear system?

1. **Where do the digits go?** 1 atoms.
   - *Needs, traced:* [Which axes does a map prefer?](linear.md#svd)
   - *Missing, statement:* Solving a linear system by orthogonal triangularisation in floating point gives the exact solution of a nearby system. Backward stability separates the fault of the method from the difficulty of the problem.
2. **Can one solve a system without changing the matrix?** 1 atoms.
   - *Needs, traced:* [Where should one sample a function?](analysis.md#orthogonal-polys)
   - *Missing, statement:* A splitting iteration converges from every start exactly if the spectral radius of its matrix is below one; the methods of Jacobi and of Gauss and Seidel converge for strictly diagonally dominant matrices. The stationary methods, of which conjugate gradients are the improvement.
3. **How does a machine find all eigenvalues at once?** 1 atoms.
   - *Needs, traced:* [What do the powers of a matrix do in the long run?](linear.md#exponential)
   - *Missing, statement:* The unshifted QR algorithm converges to triangular form for an invertible matrix whose eigenvalues have different absolute values and whose inverse matrix of eigenvectors has nonzero leading minors. The method that every program uses, explained as the power method on all subspaces at once.

<a id="small-steps"></a>

### How can a motion be calculated in steps?

1. **Do many small errors stay small?** 1 atoms.
   - *Missing, statement:* A one-step method that is consistent of order p, with an increment that is Lipschitz in the state, converges with order p on a bounded time interval. Euler, Runge and Kutta in one theorem.
2. **Why can a more exact rule give nonsense?** 0 atoms.
   - *Missing, statement:* Dahlquist's equivalence: a linear multistep method converges for all Lipschitz equations and all starting values that converge exactly if it is consistent and satisfies the root condition. The first place where accuracy and stability part.
3. **Why must some steps be tiny although nothing happens?** 0 atoms.
   - *Missing, statement:* No explicit Runge–Kutta method is stable in the whole left half-plane. Stiff equations force implicit methods.

<a id="grid"></a>

### When may a grid replace the space?

1. **What must be proved besides exactness?** 1 atoms.
   - *Missing, statement:* Lax's equivalence theorem: for a well-posed linear initial value problem and a consistent scheme, stability is the same as convergence. The principle of uniform boundedness at work.
2. **How fast must a grid pass on the news?** 1 atoms.
   - *Needs, traced:* [Why are area and slope inverse to each other?](analysis.md#riemann-integral)
   - *Missing, statement:* An explicit scheme for the transport equation can converge for all smooth initial values only if its domain of dependence contains that of the equation in the limit. The condition of Courant, Friedrichs and Lewy.
3. **What if one calculates with waves instead of points?** 2 atoms.

<a id="finite-pieces"></a>

### How good is the best answer made of simple pieces?

1. **Why is the calculated answer nearly the best one?** 1 atoms.
   - *Needs, traced:* [Are there enough continuous linear measurements?](analysis.md#banach) · [When does repeating a step lead to a solution?](analysis.md#contraction)
   - *Missing, statement:* Céa's lemma: the Galerkin solution is, up to the quotient of the two constants of the form, as near to the solution as anything in the chosen subspace. It turns an equation into a question of approximation.
2. **How does the error fall when the pieces shrink?** 1 atoms.
   - *Needs, traced:* [What is a distribution?](analysis.md#distributions)
   - *Missing, statement:* For piecewise linear functions on triangulations of a convex polygon without thin angles, the energy error for Poisson's equation is at most a constant times the mesh width. The first error estimate of the finite element method.
