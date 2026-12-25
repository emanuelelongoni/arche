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
   - *Leads to* [What is out of reach?](#finite-memory): Write $x$ as a row of $x$ equal letters. Finite automata recognise the same sets of rows, since for a single letter an automaton is itself a tail that leads into a ring. So one register that may count is worth no more there than finitely many states.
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
   - *Leads to* [What is a universal machine?](#no-procedure): The step of a machine can itself be computed. Then one machine can run all others.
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
   - *Leads to* [Why is guessing not necessary?](#finite-memory): Take away the right to write and to turn back, and only finitely many states are left as a memory.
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
   - *Leads to* [Why is guessing not necessary?](#finite-memory): Reading digits one after the other needs one step for each digit, and for some questions only a finite memory.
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
   - *Leads to* [What is a universal machine?](#no-procedure): There is a list of all computable partial functions, and one program runs the whole list. So on its diagonal some program does not stop, and one asks if this can be known in advance.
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

1. **Why is guessing not necessary?** 4 atoms.
   - *Needs, traced:* [When is an automaton the smallest?](#finite-memory)
2. **When is an automaton the smallest?** 3 atoms.
3. **What is out of reach?** 4 atoms.
   - *Needs, traced:* [What does a determinant say where one cannot divide?](linear.md#determinant) · [Why is guessing not necessary?](#finite-memory) · [Which orders have no infinite bad sequence?](logic.md#strength)

<a id="no-procedure"></a>

### Is there a question that no procedure can answer?

1. **What is a universal machine?** 4 atoms.
   - *Needs, traced:* [What does a term compute?](logic.md#proofs-programs)
2. **How does one unsolvable question make others?** 3 atoms.
   - *Needs, traced:* [What does an oracle add?](logic.md#degrees) · [What is a universal machine?](#no-procedure)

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

<a id="numerics"></a>

### Can an answer be trusted when every step was rounded?

Yes, if two questions are kept apart. How much does the problem itself enlarge a small change of its data? This is the condition number, and no method can remove it. And of which problem is the calculated answer the exact answer? A good method answers a problem that differs from the given one by hardly more than the rounding. Rotations give such a method, elimination with small pivots does not, and a method that corrects its own guess again and again forgets the errors it made on the way.

*What belongs here.* A reading belongs if it asks what can be promised about a solution or an eigenvalue that a machine has calculated in finitely many steps, each of them nearly exact. That elimination and orthogonal bases exist, and what they decide in exact calculation, is asked in *What does elimination decide?* and *What is the nearest point of a subspace?* Motions that are calculated in steps have an inquiry of their own.

1. **Whose fault is a wrong answer?** 4 atoms.
   - *Answer:* Often nobody's. If two lines are nearly parallel, a tiny shift of one of them moves their common point far away. The factor by which a relative error can grow is the condition number, the quotient of the largest and the smallest stretching. Its inverse is the relative distance to the nearest matrix without an inverse. What one can always see is the residual. It tells how near the problem is that was really solved, and only together with the condition number does it tell how near the answer is.
   - *Opening:* The equations $x+0.99y=1.99$ and $0.99x+y=1.99$ have the answer $(1,1)$. Change the right sides by half a percent, to $1.98$ and $2.00$. The answer is now $(0,2)$. Nothing was rounded and nobody made a mistake.
   - *Afterwards the reader can* bound the relative error of a solution by the condition number and the relative error of the data
   - *Afterwards the reader can* calculate the residual of an answer and say what follows from it and what does not
   - *Afterwards the reader can* find the nearest matrix without an inverse
   - *Afterwards the reader can* turn a bound for the change of the data into a bound for the error of the answer
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): The two directions in which the matrix of the opening stretches.
   - *Needs* [When is a linear map continuous?](analysis.md#operators): The norm of a linear map.
   - *Helped by* [How many solutions does a system of linear equations have?](linear.md#elimination): Two lines in the plane that meet, coincide or are parallel.
   - *Helped by* [Which solution is best when none exists?](linear.md#nearest): The best answer, found from equations whose condition number is the square.
   - *Leads to* [Can a good problem be spoiled by the way it is solved?](#numerics): The problem was easy, and the answer is wrong all the same.
   - *Leads to* [How well can a matrix be compressed?](linear.md#svd): The distance to the matrices without inverse is the last case of the distance to the matrices of smaller rank.
   - *Leads to* [How many theorems is one contraction?](analysis.md#contraction): That a matrix near an invertible one is invertible is also a theorem on contractions, and it holds in every complete normed space.
   - *For the writer:* The same matrix returns in all readings of the inquiry, so the reader should come to know it. It has the eigenvectors $(1,1)$ and $(1,-1)$ with the eigenvalues $1.99$ and $0.01$, so singular values need not be known: they are defined here as the axes of the image of the circle, with a link. The wrong turn is the belief that an answer which nearly satisfies the equations is nearly right. Kahan's equations break it. Say that the bound with the condition number is attained for some right sides and changes, and that others are harmless. Pictures: two strips instead of two lines, which meet in a long parallelogram, and the circle with its image, a thin ellipse. Problems: change the matrix to one with $0.999$, and compare a rescaled system.
2. **Can a good problem be spoiled by the way it is solved?** 4 atoms.
   - *Answer:* Yes. With three digits, elimination gives $x=0$ for a system whose answer is nearly $(1,1)$ and which enlarges errors by a factor less than three. A huge multiplier has wiped out one of the equations. Exact calculation cannot see this, since every order of the equations gives the same answer there. Each rounding can be read as a small change of an entry, and then one sees that the change is small compared with the calculated factors, which may be much larger than the matrix.
   - *Opening:* Solve $0.0001x+y=1$ and $x+y=2$ with three digits. Take the equations in this order, and you get $x=0$, $y=1$. Exchange them, and you get $x=1$, $y=1$. In exact arithmetic it is the same system.
   - *Afterwards the reader can* calculate with a fixed number of digits and follow the relative error of each step
   - *Afterwards the reader can* read a rounded calculation as an exact one with changed data
   - *Afterwards the reader can* say why a small pivot is dangerous and what exchanging rows gives
   - *Afterwards the reader can* recognise a subtraction that loses digits, and write the formula in another way
   - *Needs* [Whose fault is a wrong answer?](#numerics): Whether the problem or the method is to blame can only be asked when the first is known.
   - *Needs* [When is elimination a factorisation?](linear.md#elimination): Elimination as a factorisation into two triangular matrices.
   - *Leads to* [Which steps never enlarge an error?](#numerics): Which steps never make an error larger?
   - *Leads to* [What is missing between the fractions?](analysis.md#line-gaps): The line seen by a machine has gaps everywhere, wider ones at larger numbers. There a square root of 2 is missing, and adding three numbers may depend on the order.
   - *For the writer:* Do the calculation with three digits slowly, once in each order. The definition of rounding comes after it. Show the proof for a triangular system with two rows, where all can be seen, and state the general case. The wrong turn is that choosing the largest pivot cures everything. The matrix with $-1$ below the diagonal lets the last column double in each step. Say that this is rare in practice, and that nobody has a theorem that explains fully how rare. The numbers of the experiment with $60$ rows come from the script in `library/evidence/replays`. Pictures: the numbers with few digits on a line, closer together near $0$, and the calculated factors beside the matrix.
3. **Which steps never enlarge an error?** 4 atoms.
   - *Answer:* Those that keep all lengths. An error made after a rotation can be turned back into the first matrix, and it has the same size there. So a system that is made triangular by rotations gives the exact answer to a system whose data differ by a few roundings for each step. This holds for every matrix, however difficult. If the answer is still wrong, the problem was to blame.
   - *Opening:* The matrix with the entries $1$ and $0.99$ is multiplied by its transpose, with three digits. All four entries of the product become $1.98$, and it has no inverse any more. A rotation with three digits leaves two different rows. What does a rotation do better?
   - *Afterwards the reader can* make a matrix triangular by rotations of two rows at a time
   - *Afterwards the reader can* state what is promised for the calculated answer, and combine it with the condition number
   - *Afterwards the reader can* explain why the equations of least squares should not be formed
   - *Afterwards the reader can* distinguish an error of the answer from a change of the question
   - *Needs* [Can a good problem be spoiled by the way it is solved?](#numerics): Roundings are moved into the data.
   - *Needs* [What does the procedure of Gram and Schmidt give?](linear.md#nearest): Every matrix with independent columns has orthonormal columns times a triangular matrix.
   - *Needs* [What does an orthogonal map look like?](linear.md#spectral): Rotations keep lengths.
   - *Leads to* [Can a poor guess repair itself?](#numerics): Leave the matrix alone altogether.
   - *Leads to* [How are all eigenvalues found at once?](#numerics): Repeat this factorisation.
   - *Leads to* [How does one take the mean over infinitely many elements?](groups.md#compact-groups): The matrices that keep all lengths form a compact group, over which one can take a mean. The page uses only that each of them has the norm one, so this is a likeness and not the reason.
   - *For the writer:* The core is one sentence: exact rotations carry an error back to the beginning without changing its size. Prove it for two steps and let the reader do the general sum. In the statement the number of steps is $\frac{n(n-1)}2$ and each has the factor $1+\eta$. Do the example with three digits and show the answer $(1.29,0.714)$ instead of $(1,1)$, which is very wrong, and its residual, which is small. So this is a good method on a difficult problem. The bound of the reading before says nothing with three digits, because the change times the condition number is more than one. In double precision it promises about twelve digits. Pictures: a small disc of errors, turned by a rotation, and stretched by a shear.
4. **Can a poor guess repair itself?** 4 atoms.
   - *Answer:* Yes, if each round makes every possible error smaller. Solve the first equation for the first unknown, the second for the second, and begin again. If the diagonal outweighs the rest of its row, the largest error shrinks in each round. In general the repetition settles from every start exactly if all eigenvalues of its matrix are less than one in absolute value, though the error may grow at first. Rounding does no lasting harm, because a wrong step is only a new start.
   - *Opening:* Two people know one equation each. The first is told a guess for $y$ and corrects $x$. The second takes this $x$ and corrects $y$. Nobody ever sees the whole system, and still they come to its solution.
   - *Afterwards the reader can* carry out the methods of Jacobi and of Gauss and Seidel and predict how fast they are
   - *Afterwards the reader can* prove convergence from the size of the diagonal, and decide it by eigenvalues
   - *Afterwards the reader can* give a repetition that converges and makes a vector a hundred times longer first
   - *Afterwards the reader can* say how near a repetition with rounding comes to the solution
   - *Needs* [When does repeating a step lead to a solution?](analysis.md#contraction): A step that brings any two points closer leads to a fixed point.
   - *Needs* [When is there a basis of eigenvectors?](linear.md#invariant): Powers of a matrix in a basis of eigenvectors.
   - *Helped by* [Which steps never enlarge an error?](#numerics): The other way to protect the digits.
   - *Leads to* [How does one walk downhill without zigzagging?](#numerics): Each correction goes to the lowest point of a line.
   - *Leads to* [What is a chain?](probability.md#chains): If the unknowns are averages of their neighbours and the values on the boundary are given, the powers of the matrix hold the chances that a random walk is still inside.
   - *For the writer:* Use $x+0.99y=1.98$ and $0.99x+y=2.00$ again: the method converges, but very slowly, and the reader should see why. Begin with an easier pair of equations. The wrong turn is that small eigenvalues mean that every step helps. That the calculated points of Jacobi's and of the other method lie on two staircases between the lines is the picture. The number of rounds in the text comes from the script. For the bridge to random walks do one small row of points with given ends.
5. **How does one walk downhill without zigzagging?** 4 atoms.
   - *Answer:* By choosing each new direction so that it does not spoil what was gained in the old ones. If the matrix is symmetric with positive eigenvalues, the solution is the lowest point of a bowl. The method of Gauss and Seidel goes down along the axes, and steepest descent runs from one side of a valley to the other. Conjugate gradients find after $k$ steps the best point that can be written with $k$ products by the matrix. How good this is becomes a question about polynomials that are $1$ at $0$ and small at the eigenvalues.
   - *Opening:* A ball in a long narrow valley, and you may only step in the direction that is steepest where you stand. You cross the valley again and again. For the two nearly parallel lines and an unlucky start it takes hundreds of steps to come a thousand times nearer. Another choice of the second direction needs two steps to arrive.
   - *Afterwards the reader can* turn a symmetric system into the search for a lowest point
   - *Afterwards the reader can* carry out two steps of conjugate gradients by hand
   - *Afterwards the reader can* estimate the number of steps from the condition number and its square root
   - *Afterwards the reader can* explain why few different eigenvalues mean few steps
   - *Needs* [Why has a real symmetric matrix an orthonormal basis of eigenvectors?](linear.md#spectral): The axes of the bowl.
   - *Needs* [How is the shadow of a vector computed?](linear.md#nearest): The best point in a subspace, for another inner product.
   - *Needs* [Can a poor guess repair itself?](#numerics): The method of Gauss and Seidel.
   - *Leads to* [Where should one sample a function?](analysis.md#orthogonal-polys): The polynomials of Chebyshev give the bound with the square root, because they are as small as possible on an interval.
   - *Leads to* [How are all eigenvalues found at once?](#numerics): The same subspaces hold good approximations of eigenvectors.
   - *For the writer:* The best point in the subspace comes first, and the short formulas for the steps come after it, with the proof that the old directions need not be corrected. Then the error is a polynomial in the matrix, applied to the solution. The wrong turn is that $n$ steps make it an exact method. With rounding it needs more steps, and with luck far fewer than $n$. Problem: [[x.ana.optimisation.zigzag]]. Pictures: the level lines of a long bowl with the zigzag path and the path in two steps, and beside it two polynomials with the value $1$ at $0$.
6. **How are all eigenvalues found at once?** 4 atoms.
   - *Answer:* By repetition, since there is no formula for them. Multiplying a vector by the matrix again and again turns it towards the eigenvector with the largest eigenvalue. Solving a shifted system again and again turns it towards the eigenvector whose eigenvalue is next to the shift, and there a difficult matrix is a help. The factorisation into orthonormal columns and a triangle, repeated, does this for a line, a plane and all larger subspaces of a chain at the same time. For a symmetric matrix the eigenvalues found are hardly wrong, for others they may be.
   - *Opening:* Take the matrix that spoiled every answer, and solve $Av=(1,0)$. You get about $(50.25,-49.75)$. The error of this inquiry has pointed all the time to the eigenvector $(1,-1)$.
   - *Afterwards the reader can* find the largest eigenvalue, or the one next to a guess, by repetition, and say how fast it goes
   - *Afterwards the reader can* explain the repeated factorisation as powers of the matrix acting on subspaces
   - *Afterwards the reader can* test a calculated pair of eigenvalue and eigenvector
   - *Afterwards the reader can* say for which matrices eigenvalues are safe, and give one where they are not
   - *Needs* [Which triangles can be reached?](linear.md#invariant): A triangular matrix is a chain of subspaces that the operator keeps.
   - *Needs* [What does the procedure of Gram and Schmidt give?](linear.md#nearest): Orthonormal columns times a triangle.
   - *Needs* [Whose fault is a wrong answer?](#numerics): The condition number, here of a basis of eigenvectors.
   - *Needs* [Can a poor guess repair itself?](#numerics): Powers of a matrix tend to zero.
   - *Leads to* [What does a radical step look like in the group?](fields.md#radicals): Every polynomial with leading coefficient one is the characteristic polynomial of some matrix. So by the theorem on radicals no finite rule with the four operations and roots gives the eigenvalues of all matrices with rational entries from five rows on.
   - *Leads to* [Why is there one dominant direction?](linear.md#positive-matrices): If all entries are positive, there is always one largest eigenvalue, and the repetition finds it.
   - *Leads to* [How does orthogonality make a recursion?](analysis.md#orthogonal-polys): The zeros of orthogonal polynomials are the eigenvalues of symmetric matrices, and this is how machines find them.
   - *For the writer:* The wrong turn is to look for the zeros of the characteristic polynomial. For the eigenvalues $1$ to $20$ the rounding of one coefficient moves some zeros a great deal; the rates are calculated in the script. The proof of the repeated factorisation shows only the step $A^k=\hat Q_k\hat R_k$ in full, and the rest for subspaces: the first $j$ columns of $\hat Q_k$ span what $A^k$ makes of the first $j$ axes. Without conditions on the start the order of the eigenvalues can be another one, as [[lin.further.qr]] says. Practice uses shifts and a first step that makes most entries zero, and the page says so in a note. Picture: a line and a plane in space, turning into place.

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
