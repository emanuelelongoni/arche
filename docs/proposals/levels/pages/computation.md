<!-- made by tools/levels.py from the files in units/ and arcs.yaml; change those -->

# Computation

What a finite procedure can do, and at what cost.

## Machines

From finite memory to all programs.

<a id="little-machine"></a>

### How little must a machine be able to do in order to compute everything?

Add one, take one away unless there is nothing, and go on to the line that belongs to the case. That is enough, and two registers are enough, if the input is written in a suitable form. With one register the machine can only find out remainders, apart from finitely many exceptions. All waiting in a program can be put into one single search. The price for so little is time. Even whether a number is even cannot be found out in fewer steps than the number says. And no way of computing in which every program is sure to stop can contain all computable functions that have a value everywhere.

*What belongs here.* A reading belongs if it asks what a machine is once it is seen through its steps, how one machine does the work of another, or what is lost if a machine can do less. Machines that only read and have finitely many states belong to finite memory. Questions that no program answers belong to the next inquiry, and good methods with their costs to the one on algorithms.

1. **Can one tell by watching whether a machine will stop?** 1 atoms.
   - *Answer:* If its memory has a bound that is known, yes. There is then a time after which a run that still goes on never stops, because it has been in the same configuration twice. Without a bound watching is not enough. A run may go on for ever and never return to anything.
   - *Opening:* Halve a number if it is even, and take three times the number and one more if it is odd. Stop at $1$. From $6$ this takes $8$ steps. From $27$ it climbs to $9232$ and takes $111$ steps. Does it stop from every number? Nobody knows, although each step is easy.
   - *Afterwards the reader can* say what a configuration must contain, and turn a rule into a system with configurations and steps
   - *Afterwards the reader can* give a time after which a run with bounded memory can be given up
   - *Afterwards the reader can* tell a repeated register content from a repeated configuration
   - *Needs* [What are the natural numbers, if all we know is what comes next?](logic.md#numbers): Induction, for what is true after every number of steps.
   - *Helped by* [When have two collections the same number of elements?](combinatorics.md#counting-means): More moments than configurations, so one configuration comes twice.
   - *Leads to* [What can a machine with one register find out?](#little-machine): The simplest machine with a memory that has no bound.
   - *Leads to* [What do the eigenvalues promise?](dynamics.md#fixed): A system with a step that is defined everywhere is what dynamics studies. There one asks where a run goes, since it never stops.
   - *Leads to* [How is a permutation cut into cycles?](groups.md#cycles): If the step of a finite system is a bijection, every run comes back to its beginning, and the picture has cycles without tails.
   - *For the writer:* Introduce the register machine here, with two lines that empty $R_1$ into $R_2$, and draw the configurations as dots with at most one arrow out of each. The wrong turn is to watch only the registers. In a run of the two lines the contents may be the same in two different lines, and the run still stops. The second wrong turn is the refuted claim, that a run without repetition must stop. It breaks where the proof counts configurations, since one line that adds one has infinitely many. Say plainly that the question of the opening is the problem of Collatz and is open. Close with x.logic.machines.reversible, where the house is the picture to draw.
2. **What can a machine with one register find out?** 1 atoms.
   - *Answer:* Only remainders, with finitely many exceptions. As long as the register is not empty, the machine does not notice how much is in it, so it runs through its lines in an order that is the same for every large number. This order goes round in a cycle. So it stops exactly for the numbers of an eventually periodic set, and each such set belongs to some machine.
   - *Opening:* You have a bag of pebbles and a list of instructions with as many lines as you like. You may put a pebble in, take one out, and notice when the bag is empty. Whether the number of pebbles is divisible by $7$ is easy to find out. Whether it is a power of two you will never find out, even with a million lines. With a second bag eight lines and a line that says stop are enough.
   - *Afterwards the reader can* write a machine with one register for a set given by remainders and exceptions
   - *Afterwards the reader can* decide whether a set of numbers is eventually periodic
   - *Afterwards the reader can* explain why more lines do not help, and what a second register changes
   - *Needs* [Can one tell by watching whether a machine will stop?](#little-machine): Configurations and runs, and that finitely many lines must repeat.
   - *Needs* [What can one still do when only remainders are kept?](numbers.md#division): Remainders, since they are what such a machine finds out.
   - *Leads to* [What can be built from adding and subtracting one?](#little-machine): Two registers reach the powers of two. What do more registers reach?
   - *Leads to* [What is out of reach?](#finite-memory): Write $x$ as a row of $x$ equal letters. A theorem says that finite automata recognise the same sets of rows, so one register that may count is worth no more there than finitely many states.
   - *Leads to* [What does a recurrence know about its solutions?](combinatorics.md#series-memory): A set is eventually periodic exactly if the series $\sum_{x\in S}X^x$ is a quotient of two polynomials whose denominator is $1-X^d$ for some $d\ge1$.
   - *For the writer:* Prove first that the lines before the first empty register do not depend on $x$, and let the reader find the cycle. The case in which the cycle goes down is the heart. Draw height against time, for two starts that differ by the loss $|\delta|$ of one round. The upper path is the lower one with one round more in it, and both meet zero in the same line. The wrong turn is that a machine with a thousand lines can remember a thousand things and so needs only enough lines. It breaks because the lines are fixed before $x$ is chosen. Let the reader run the machine for the powers of two on $12$ and on $8$. Close with x.logic.machines.which-sets.
3. **What can be built from adding and subtracting one?** 2 atoms.
   - *Answer:* Every function that can be computed at all, in the sense of the usual definition. Addition is a loop, multiplication a loop of loops, and so on. In the other direction each register machine can be written with a single search, for the time at which it stops. Everything else is done by recursion, where one knows in advance how long it takes.
   - *Opening:* You can read a register only by emptying it. How do you copy a number? If you pour $R_1$ into $R_2$ it has only moved. Pour it into $R_2$ and $R_3$ at once, and then $R_3$ back into $R_1$.
   - *Afterwards the reader can* write register machines for sum, copy and product
   - *Afterwards the reader can* join programs so that one does not disturb the other
   - *Afterwards the reader can* say which part of a computation needs a search and which needs only recursion
   - *Needs* [Can one tell by watching whether a machine will stop?](#little-machine): Register machines, and a run as repeated steps.
   - *Needs* [What are the natural numbers, if all we know is what comes next?](logic.md#numbers): Definition by recursion.
   - *Helped by* [Why is $m + n = n + m$?](logic.md#numbers): Sum and product are defined there by the same recursions that the loops carry out.
   - *Leads to* [Can a program be a list of fractions?](#little-machine): These machines use many registers. Are so many needed?
   - *Leads to* [Why must a program be allowed to run for ever?](#little-machine): The one search may never end. Can one do without it?
   - *Leads to* [What is a universal machine?](#no-procedure): The step of a machine can itself be computed. Then one machine can run all others.
   - *For the writer:* Do not prove the first theorem in all its cases. Show copy and product, then the loop for primitive recursion and the loop for search, and say what a clean program is. The wrong turn is to put a program inside a loop as it stands. It works in the first round and fails in the second, since it finds what it has left behind in its registers. The second theorem is the surprise. A reader who writes programs believes that loops inside loops are needed. Show how the clock does it, with one step of the machine as one line of a table. The page needs the definition of computable functions only for functions from $\mathbb N^n$ to $\mathbb N$. The last claim of the atom on register machines, about sets that can be listed, is left to the next inquiry. The picture is a table with one row for each time and one column for the line and for each register. Close with x.logic.machines.clock. It uses that Ackermann's function is not primitive recursive, which the page quotes from logic.diagonal.ackermann.
4. **Can a program be a list of fractions?** 3 atoms.
   - *Answer:* Yes. Take a whole number, multiply it by the first fraction in the list that gives a whole number again, and repeat. The exponents of the primes are registers, a denominator takes something away and a numerator puts something in. One more prime factor says which line comes next. In this way every register machine becomes a list of fractions.
   - *Opening:* Start with $72$ and use the list $\frac56,\frac12,\frac13$. Always take the first fraction that gives a whole number. The run is $72,60,50,25$ and then nothing fits. Since $72=2^3\cdot3^2$ and $25=5^2$, the list has found the smaller one of $3$ and $2$. What is the machine here, and where is its program?
   - *Afterwards the reader can* read a list of fractions as a program, and write lists for sum, minimum, maximum and difference
   - *Afterwards the reader can* turn a register machine into a list of fractions
   - *Afterwards the reader can* say why the order of the list matters, and why no fraction may have a line as its own numerator and denominator
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Register machines are what is to be imitated.
   - *Needs* [Why can a number not be factored in two ways?](numbers.md#division): The exponents of the primes are determined by the number, so they can hold the registers.
   - *Leads to* [Can two registers do the work of a hundred?](#little-machine): One number has replaced all the registers. How many registers does one need to multiply it by a fraction?
   - *Leads to* [What does one have to name before one can speak of a part?](algebra.md#structures): The step is carried along a map from one system to another. A map that takes each step to exactly one step is a homomorphism of systems, and a simulation asks for less.
   - *For the writer:* Let the reader find what one step of another machine must look like before the word simulation is defined. The wrong turn is a definition that allows a step to become no step. Then everything is simulated by a machine that has stopped, and the page shows it with the refuted claim. The proof that lists of fractions suffice has a trap of its own, and the reader should fall into it. With one prime for each line, a line that adds one and returns to itself gives $\frac{pr}{p}=r$, and this fraction can be used in every line. Two primes for each line, used in turn, repair it. Quote Conway's list of fourteen fractions as an end piece. From $2$ it reaches among the powers of two, after $2$ itself, exactly those with prime exponents, $2^2,2^3,2^5,2^7$ and so on. The source is J. H. Conway, FRACTRAN, in T. M. Cover and B. Gopinath (eds.), Open Problems in Communication and Computation, Springer 1987, pages 4 to 26. The picture is $72$ as a bar of three twos and two threes, and what each fraction does to it. Close with x.logic.machines.fraction-lists.
5. **Can two registers do the work of a hundred?** 1 atoms.
   - *Answer:* Yes, if the input is written as one number whose prime factors hold the hundred contents. To multiply by a fraction one empties one register into the other and puts in $a$ for every $b$ that are taken out. The remainder is never written down, since the line knows it. From an input that is not prepared two registers cannot do everything.
   - *Opening:* Two heaps of stones, and a sheet of instructions of the kind "take one from the left heap, and if there is none go to line $7$". Some such sheet does the same work as any computer program, except for speed. Where on two heaps is there room for a whole memory?
   - *Afterwards the reader can* write a machine with two registers that multiplies by a given fraction, or finds that this is impossible
   - *Afterwards the reader can* follow a register machine through both translations, for a small example
   - *Afterwards the reader can* say exactly in which form the input and the result are given
   - *Needs* [Can a program be a list of fractions?](#little-machine): Simulation, and that lists of fractions do what register machines do.
   - *Needs* [What can a machine with one register find out?](#little-machine): One register is not enough.
   - *Needs* [What can one still do when only remainders are kept?](numbers.md#division): Division with remainder, done by counting rounds.
   - *Leads to* [What may count as one step?](#little-machine): Two registers are two rows of strokes. What if one writes digits in place of strokes?
   - *Leads to* [How does one unsolvable question make others?](#no-procedure): Two registers are so little that other things can imitate them, such as the words of a group. In this way questions about machines become questions about algebra.
   - *For the writer:* The page is one construction. Give it as a pump that moves a bar of length $n$ to and fro. Do $\frac32$ on $8$, and $\frac35$ on $8$, where it fails and has to give back $8$. The wrong turn is the conclusion that two registers compute every computable function of $x$. Someone has to turn $x$ into $2^x$ first, and by a theorem of Schroeppel two registers cannot do this. Quote it with its source, R. Schroeppel, A Two Counter Machine Cannot Calculate $2^N$, MIT Artificial Intelligence Laboratory. J. M. Barzdin found it independently. Say that the fractions must be in lowest terms, with $\frac24$ on the number $2$ as the reason. The picture shows the bar with its rounds of $b$ and the rest that is left over. Let the reader say how large the numbers become. A register with $x$ in it has become a factor $2^x$, so this is a theorem about what is possible and not about what is practical. Close with a machine that adds, translated by hand into $\frac32$ and then into five or six lines.
6. **What may count as one step?** 1 atoms.
   - *Answer:* Something that looks at a bounded part of the configuration and changes a bounded part, by a finite table. This is a demand and not a theorem. What is a theorem is that two very different ways to meet it are equally strong. Strokes on a tape hold two registers, and a tape with digits is two numbers that touch at the head.
   - *Opening:* Write $314\,\underline{1}\,592$ on a strip of paper, with the head on the marked digit. To move the head to the right, append this digit to the number on the left, and take the first digit away from the row on the right. If the right part is read from its far end, as $295$, both are arithmetic. One is $10\cdot314+1$, the other is $295$ divided by ten, and the remainder $5$ is the new digit under the head.
   - *Afterwards the reader can* write a small table for a machine with a tape, and follow it
   - *Afterwards the reader can* carry out a move of the head as a multiplication and a division with remainder
   - *Afterwards the reader can* explain which rules may not count as a step, and why
   - *Needs* [Can two registers do the work of a hundred?](#little-machine): Two registers are enough, and loops that multiply and divide by a fixed number.
   - *Needs* [Can a program be a list of fractions?](#little-machine): What it means that one machine simulates another.
   - *Helped by* [What happens if the digits go on to the left?](numbers.md#approximations): Numbers written with infinitely many digits to the left. Here all but finitely many digits are zero.
   - *Leads to* [Why is guessing not necessary?](#finite-memory): Take away the right to write and to turn back, and only finitely many states are left as a memory.
   - *Leads to* [What does it cost to be so simple?](#little-machine): The same functions can be computed. Do they cost the same?
   - *Leads to* [What do more time and space buy?](#hard): On a tape one can count cells as well as steps, and ask what more of each would buy.
   - *For the writer:* Begin with the wrong turn. A system may have any partial map as its step. Then let the step send $x$ to $f(x)$ and stop there, and every function is computed in one step. So the word system does not say what a machine is, and something must be demanded. Say that the demand made here goes back to Turing, that Church's thesis claims that nothing which deserves the name procedure is left out, and that this claim cannot be a theorem, since "procedure" has no definition in it. The evidence is that all proposals so far compute the same functions. Two of them are compared here in full. The simulation with strokes is easy and worth walking through by hand. In the other direction let the reader do the two moves of the opening before the general rule. With the earlier pages the circle closes. Registers become fractions, fractions two registers, two registers a tape, and a tape three registers. In this circle the input is written in a new form at some places, and the page says at which. The picture is the strip, cut at the head and folded so that the two halves lie side by side as two stacks of digits.
7. **Why must a program be allowed to run for ever?** 1 atoms.
   - *Answer:* Because a list of programs that all stop is never complete, as soon as the list can be run. Go down the diagonal, let the $n$-th program work on the number $n$, and add one. This is again a function with a value everywhere, it can be computed, and no program in the list computes it. A complete list escapes only since some of its programs do not stop on their own number.
   - *Opening:* Somebody sells a programming language in which every program is guaranteed to stop. The interpreter, which runs any given program of this language, stops every time too. Can one write the interpreter in the language itself?
   - *Afterwards the reader can* find a computable function that a given list of total functions misses
   - *Afterwards the reader can* say where the argument fails for partial functions, and what follows instead
   - *Afterwards the reader can* explain why adding the missing function to the list does not help
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Computable partial functions, and the search that may not end.
   - *Helped by* [What is missing between the fractions, and how is it added?](logic.md#numbers): There the same diagonal shows that no list contains all real numbers, if the page shows it.
   - *Leads to* [Does it matter how a question is written down?](#little-machine): The programs were numbered here. Does the choice of the numbers matter?
   - *Leads to* [What is a universal machine?](#no-procedure): There is a list of all partial functions that can be run. So on its diagonal some program does not stop, and one asks if this can be known in advance.
   - *Leads to* [What does a program not know about programs?](logic.md#one-argument): Cantor's argument on lists of sets has the same form. One theorem contains both.
   - *For the writer:* The answer to the opening is no, if the language can add one and use an input twice, and the reader should find it alone with a table of values. The wrong turn is to repair the list by adding the new function, and x.logic.machines.repair follows it to the end. Do not speak of a paradox. Write out what the equation $d=F_e$ says at the place $e$ for a partial $F$. It says $F(e,e)+1=F(e,e)$, and for a value that does not exist this is no contradiction, since both sides are undefined. This is where partial functions earn their place. The picture is the table with a hole on the diagonal exactly where the row of $d$ crosses it.
8. **Does it matter how a question is written down?** 1 atoms.
   - *Answer:* Not if there are programs that translate between the two ways of writing in both directions. Then the same questions can be decided. Without such programs it matters completely. The programs can be numbered so that those that stop on their own old number get the even new numbers, and a question that no program answers is then answered by the last digit.
   - *Opening:* A machine gets numbers, and we want to ask it about graphs, words and programs. So somebody has to number them first. Suppose this person gives the even numbers to the programs of one kind and the odd numbers to all others. Has the machine found out anything if it looks at the last digit?
   - *Afterwards the reader can* show that two ways of numbering are equally good by giving both translations
   - *Afterwards the reader can* turn a translation in one direction into a statement about which questions can be decided
   - *Afterwards the reader can* say what is meant when one speaks of a decidable question about things that are not numbers
   - *Needs* [Why must a program be allowed to run for ever?](#little-machine): Lists of functions and the diagonal, from which the page gets a set that is not decidable.
   - *Needs* [What does a map do to the subsets of a set?](logic.md#maps): The inverse image of a set under a map.
   - *Helped by* [When is a sentence true?](logic.md#sentences): Formulas are among the things that get numbers later.
   - *Leads to* [How does one unsolvable question make others?](#no-procedure): A translation in one direction carries an unanswerable question to another one.
   - *Leads to* [What does it mean to reduce one problem to another?](#hard): The same translation, with a bound on its time, compares problems by how hard they are.
   - *Leads to* [What is a negative number, and what is a fraction?](logic.md#numbers): A fraction has many names $\frac ab$. There one asks which operations do not depend on the name, and here which questions stay decidable.
   - *For the writer:* The page needs one set that is not decidable. It can have it without the halting problem. The programs that compute a function with values only $0$ and $1$ can be written in a list, though not by a program, and the diagonal gives a set that none of them decides. Part (a) of logic.machines.total-language has this form. The atom that refutes the claim uses the set $K$ of the halting problem, and the page says that this set follows in the next inquiry. The wrong turn is the refuted claim, that being decidable belongs to the set of things alone. It breaks where the proof composes with the translation, which exists as a map but not as a program. Let the reader check numbers written in base two and in base ten, where the translations are programs. The names may repeat, so one thing can have many. The picture has one cloud of things with two rows of numbers, and arrows between the rows.
9. **What does it cost to be so simple?** 1 atoms.
   - *Answer:* Time. A register machine that stops within $x$ steps never finds its first register empty, if this contains $x$, so it treats $x$ and $x+1$ alike. To find out whether $x$ is even it therefore needs more than $x$ steps. For a number with thirty digits this is hopeless, and one who reads the digits looks at a single one.
   - *Opening:* Is $700\,000\,000\,000\,000\,000\,000\,000\,000\,001$ odd? You have seen it at once. A register machine that holds this number in a register needs more than $10^{29}$ steps, whoever writes its program.
   - *Afterwards the reader can* prove a lower bound for the time of every register machine with a given task
   - *Afterwards the reader can* tell the size of a number from the length of its name
   - *Afterwards the reader can* explain why two kinds of machines can compute the same functions at very different cost
   - *Needs* [What can be built from adding and subtracting one?](#little-machine): Register machines and the number of their steps.
   - *Needs* [What may count as one step?](#little-machine): A machine that reads digits from a tape.
   - *Leads to* [How are numbers multiplied quickly?](#algorithms): With digits one can add and multiply in few steps. How few?
   - *Leads to* [Why is guessing not necessary?](#finite-memory): Reading digits one after the other needs one step for each digit, and for some questions only a finite memory.
   - *Leads to* [How hard is it to undo a power?](#share-secret): That a number is exponentially larger than its name is also used there. The bound here is a theorem, but that some tasks are hard there is only believed.
   - *For the writer:* Let the reader first try to be clever, with several registers and halving. Halving seems to help, since after one round the number is half as large. But the first round alone takes more than $x$ steps. The proof is five lines, and it is the first lower bound of the course. It speaks of all programs at once. Say clearly what it uses, namely that a step takes away at most one and that only an empty register is noticed. The wrong turn is that simulation preserves everything, so also the cost. It preserves results. How many steps one step becomes depends on the numbers, and the theorem on simulation says only at least one. The picture has two parallel runs, one a unit higher, that never touch zero. Close with x.logic.machines.double.
10. **What does it cost to count?** *(tangent)* 1 atoms.
   - *Answer:* Less than two digits for each step, if one takes all steps together. A single step can change all digits, as from $999\,999$ to $1\,000\,000$. But such a step has been prepared by many short ones. The sum of the digits keeps the account. Each step puts at most one into it, and a long step takes much out of it.
   - *Opening:* The odometer of an old car goes from $000\,000$ to $999\,999$. How often does one of its wheels move, all wheels together? Six wheels and a million steps would allow almost six million moves. It is $1\,111\,104$.
   - *Afterwards the reader can* bound the cost of a long run although single steps are expensive
   - *Afterwards the reader can* find a quantity that grows in the cheap steps and is spent in the expensive ones
   - *Afterwards the reader can* say why the bound breaks if the counter may also go back
   - *Needs* [What does it cost to be so simple?](#little-machine): Digits in place of a register, and cost as a number of steps.
   - *Helped by* [Why can a number not be factored in two ways?](numbers.md#division): The exponent of a prime in a product, for the formula at the end.
   - *Leads to* [What is the shortest way?](#algorithms): The structure that keeps classes in a forest is judged in the same way, by all its operations together.
   - *Leads to* [What does a binomial coefficient know about primes?](numbers.md#primes-first): For a prime base $p$ the zeros at the ends of $1,\ldots,n$ count the factors $p$ in $n!$. So the same sum proves Legendre's formula.
   - *For the writer:* The wrong turn is the worst case times the number of steps. The reader can also count wheel by wheel, since the last wheel moves $n$ times, the one before $\lfloor n/10\rfloor$ times and so on. Show this first, and then the account, which teaches more, because it still works where one cannot count each wheel. The picture is the sum of the digits as a saw, rising by one and falling by nine for each wheel that goes back to zero. Close with x.logic.machines.odometer. Its second part shows that the account fails if one may also go down.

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
