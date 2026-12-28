title: Two questions are enough
question: What is a polynomial?
design: polynomial-choices
needs: calculating with polynomials and with remainders; complex numbers in one place
colour: #5e35a8
form: chapters

# Two questions
@ How much must you ask to know a polynomial?

Somebody writes down a polynomial and does not show it to you. You are told only that its coefficients are whole numbers and that none of them is negative. You are not told how long it is. It may have a hundred terms.

You may name a number, and you are told the value of the polynomial there. Then you may name another one. How many questions do you need until you know the whole polynomial?

:::piece hidden
:::

*Choose a number, ask, and look at the answers.* Some questions tell more than others. Begin with $10$, and be careful with what you conclude.

A polynomial of degree $5$ has six coefficients. So one would expect to need six questions, and for a polynomial of unknown length no number of questions would be enough. That is wrong by far.

:::try digits
Somebody has a polynomial $f$ of this kind. You ask for $f(1)$ and hear $9$. You ask for $f(10)$ and hear $4032$. What is $f$?
+++ A hint
What does $f(1)$ say about the size of the coefficients?
+++ Ours
The value at $1$ is the sum of the coefficients. So none of them is greater than $9$. Then $f(10)$ is a number written in the usual way: the coefficients are its digits. So $f = 4X^3 + 3X + 2$, and indeed $4 + 3 + 2 = 9$.
:::

If the sum of the coefficients is greater than $9$, the number $10$ is too small, for two coefficients can run into each other. But nobody forces us to write numbers with ten digits.

:::try base
You hear that $f(1) = 30$. What do you ask next, and how do you find $f$ from the answer?
+++ Ours
You ask for $f(31)$. All coefficients are at most $30$, so they are the digits of the answer if one writes it in base $31$. One finds them by dividing by $31$ again and again: the first remainder is the coefficient of $X^0$, the next one that of $X$, and so on.
:::

:::law Two questions
Let $f$ be a polynomial whose coefficients are whole numbers and not negative. Ask for $s = f(1)$, and then for $f(s + 1)$. The coefficients of $f$ are the digits of $f(s + 1)$ in base $s + 1$, if $s \ge 1$. If $s = 0$, then $f = 0$.
:::

The second question depends on the first answer. That is essential. It is also a little suspicious. How can two numbers know a hundred coefficients? They can because the second number is very long. All the knowledge is in its digits, and we have only found a way to call it one number.

:::try single
Show that one question about a whole number is never enough: whatever whole number $a \ge 0$ you ask for, there are two different polynomials of this kind with the same answer.
+++ Ours
For $a \ge 1$ the constant $a$ and the polynomial $X$ both have the value $a$ at $a$. For $a = 0$ take $X$ and $2X$. Both have the value $0$.
:::

:::try pi
But who says that you must ask for a whole number? Show that one question about the number $\pi$ is enough. You may use that $\pi$ is not a zero of any polynomial with whole coefficients, except of the polynomial $0$. What is unfair about this question?
+++ Ours
If $f(\pi) = g(\pi)$, then $\pi$ is a zero of $f - g$, so $f - g = 0$. So the value at $\pi$ belongs to one polynomial only, even if negative coefficients are allowed. That $\pi$ has this property is [a theorem](A:nt.transc.values): $\sin\pi = 0$, but $\sin$ of a number that is a zero of such a polynomial, and is not $0$, is never a zero of one.

It is unfair because the answer is a number with infinitely many decimals. If you hear only the first thousand of them, very many polynomials are still possible.
:::

If we let go of the condition that no coefficient is negative, everything breaks down.

:::try negative
Now the coefficients may be any whole numbers, also negative ones. Show that no finite number of questions about whole numbers is ever enough, even if you choose each question after you have heard the answers before it.
+++ A hint
Suppose that the hidden polynomial is $0$. What do you hear, and what else could it have been?
+++ Ours
Suppose that all answers are $0$. Then you have asked for certain numbers $a_1, \dots, a_k$. The polynomial $(X - a_1)(X - a_2) \cdots (X - a_k)$ would have given you the same answers, and so you would have asked the same questions. You cannot distinguish it from the polynomial $0$.
:::

:::try balanced
Somebody tells you in addition that every coefficient lies between $-4$ and $4$. You ask for $f(10)$ and hear $1786$. What is $f$?
+++ A hint
Which coefficient of $X^0$ is possible, if the last digit is $6$?
+++ Ours
The value minus the coefficient of $X^0$ is divisible by $10$. So this coefficient is $-4$. There remains $1790 = 10 \cdot 179$. Now $179$ needs the coefficient $-1$, there remains $180 = 10 \cdot 18$. Then $18$ needs $-2$, and there remains $20 = 10 \cdot 2$. So $f = 2X^3 - 2X^2 - X - 4$. At each step there was only one choice, since among the numbers from $-4$ to $4$ no two differ by $10$.
:::

:::answer 0
A first answer. **What is a polynomial?** Is it a formula, a function, or a list of numbers?
:::

# One long number
@ Can a calculator for numbers calculate with polynomials?

If a number can hide a polynomial, then one can also calculate with it. Take $f = 5X^2 + 2X + 3$ and put $X = 100$. This gives $50203$. Square the number:
$$50203^2 = 2520341209 .$$
Now cut it into pieces of two digits, from the right: $25, 20, 34, 12, 09$. And indeed
$$f^2 = 25X^4 + 20X^3 + 34X^2 + 12X + 9 .$$
One multiplication of numbers has done nine multiplications of coefficients and has added everything in the right places.

:::piece long
:::

*Change the coefficients, and change the width of the places.* When does the number tell the truth?

:::try width
Two polynomials with at most $n$ terms each have coefficients between $0$ and $M$. How wide must the places be, so that the product can surely be read off?
+++ Ours
A coefficient of the product is a sum of at most $n$ products, and each of them is at most $M^2$. So it is at most $nM^2$. If $10^k > nM^2$, places with $k$ digits are wide enough. For three terms with coefficients up to $9$ one needs $10^k > 243$, so three digits.
:::

This is not only a game. Computers multiply very long whole numbers by fast methods on which people have worked for decades. Whoever wants to multiply polynomials with whole coefficients can pack them into two long numbers and use these methods. The trick bears the name of Kronecker.

Some numbers have been polynomials all the time, without telling anybody.

:::try ones
Calculate $11^2$, $111^2$ and $1111^2$. Then explain what $111111^2 = 12345654321$ has to do with two dice.
+++ A hint
Write $111111$ as the value of a polynomial at $10$. What does it mean to choose a term from each of two factors?
+++ Ours
One gets $121$, $12321$ and $1234321$. The number $111111$ is the value of $1 + X + \dots + X^5$ at $10$. Multiplying this polynomial with itself means choosing a term $X^i$ from the first factor and $X^j$ from the second, in all ways, and collecting them by $i + j$. If the faces of a die are numbered from $0$ to $5$, these are the throws of two dice, collected by the sum. So the digits count throws: one way for the sum $0$, two for $1$, up to six for the sum $5$, and down again to one. With the usual numbers on the faces every sum is greater by $2$.
:::

:::try three
In how many ways do three dice give the sum $10$? Find the answer with one power of one number.
+++ Ours
There are $216$ throws, so places with three digits are surely enough. The number is $1001001001001001$, the value of $1 + X + \dots + X^5$ at $1000$. Its third power, cut into pieces of three digits, is
$$1, 3, 6, 10, 15, 21, 25, 27,$$
and then the same numbers backwards. With faces from $0$ to $5$ the sum is $10 - 3 = 7$. The coefficient of $X^7$ is $27$. So there are $27$ ways.
:::

## Three products for four

The exchange also works in the other direction. A number is the value of a polynomial, and what one knows about polynomials helps to calculate with numbers.

At school one multiplies two numbers with two digits by four small products. For $47 \cdot 63$ these are $4 \cdot 6$, $4 \cdot 3$, $7 \cdot 6$ and $7 \cdot 3$. Think of $4X + 7$ and $6X + 3$. The product is a polynomial $aX^2 + bX + c$ with only *three* unknown coefficients. Three facts about it should be enough.

:::try karatsuba
Find $a$, $b$ and $c$ with three multiplications of small numbers.
+++ A hint
What do you learn from the values at $0$ and at $1$? Which coefficient do you get by a single product?
+++ Ours
At $0$ the product has the value $c = 7 \cdot 3 = 21$. The leading coefficient is $a = 4 \cdot 6 = 24$. At $1$ it has the value $a + b + c = (4 + 7)(6 + 3) = 99$. So $b = 99 - 24 - 21 = 54$. Now put $X = 10$: $2400 + 540 + 21 = 2961$.
:::

For two digits nobody will do this. But the "digits" may themselves be long numbers, and then the trick can be used again for each of the three products.

:::try thousand
Two numbers have $1024$ digits each. How many products of single digits does one need at school? How many are left if one cuts the numbers into halves, again and again, and uses the trick each time? The sums $4 + 7$ may have a digit more. Forget this.
+++ Ours
At school there are $1024 \cdot 1024$, more than a million. With the trick each halving multiplies the number of products by three instead of four. Since $1024 = 2^{10}$, there are $3^{10} = 59049$ left. The additions cost something too, but far less than the products that are saved.
:::

For a long time people had believed that the school method could not be improved very much. [Anatoly Karatsuba found this trick in 1960](https://en.wikipedia.org/wiki/Karatsuba_algorithm), when he was a student, within a week after Kolmogorov had stated that belief in a seminar.

## Fractions that count

So far the numbers were finite. But a decimal fraction may go on for ever, and then it has room for infinitely many coefficients. Divide $1$ by $998999$:
$$\frac{1}{998999} = 0.000\,001\,001\,002\,003\,005\,008\,013\,021 \dots$$

These are the Fibonacci numbers. Each of them is the sum of the two before it. What are they doing in a fraction?

:::piece decimals
:::

*Choose a fraction and compare the pieces with the list that you expect.* Every one of these lists goes wrong somewhere. Where, and why there?

:::try fibonacci
Let $S = 1 + X + 2X^2 + 3X^3 + 5X^4 + \dots$ be the sum with the Fibonacci numbers as coefficients. Calculate $S - XS - X^2S$. Then put $X = \frac1{1000}$.
+++ Ours
In $S - XS - X^2S$ the coefficient of $X^n$ is, for $n \ge 2$, a Fibonacci number minus the two before it, so $0$. There remains $1 + X - X = 1$. So $S \cdot (1 - X - X^2) = 1$.

At $X = \frac1{1000}$ the sum has a value, since its terms get small quickly. So
$$S = \frac{1}{1 - \frac{1}{1000} - \frac{1}{1000000}} = \frac{1000000}{998999} .$$
Divide by a million, and the pieces of three digits move two places to the right. That is our fraction. As soon as the Fibonacci numbers have more than three digits, they run into their neighbours.
:::

:::try missing
The fraction $\frac{1}{9801}$ begins with $0.00\,01\,02\,03\,04 \dots$ and goes on through all numbers with two digits. But one of them is missing. Which one, and why?
+++ A hint
Here every number $n$ stands in a place with two digits, also $n = 100$.
+++ Ours
Since $9801 = 99^2$, the fraction is the sum of all $n \cdot \frac{1}{100^{n + 1}}$. The number $100$ has three digits. Its $1$ goes one place to the left and makes the $99$ there a $100$, whose $1$ goes to the left again and makes the $98$ a $99$. Of the $99$ there remains $00$. And the place of $100$ holds $00$, but it gets a $1$ from $101$ and shows $01$. So one reads $96, 97, 99, 00, 01$, and $98$ is missing.
:::

:::try squares
Find a fraction whose decimals show the square numbers $1, 4, 9, 16, 25, \dots$, in places with three digits.
+++ A hint
Let $S = X + 4X^2 + 9X^3 + \dots$. What is $S \cdot (1 - X)$? Do it again, and once more.
+++ Ours
The coefficients of $S(1 - X)$ are the differences of neighbours: $1, 3, 5, 7, \dots$. Those of $S(1 - X)^2$ are $1, 2, 2, 2, \dots$, and those of $S(1 - X)^3$ are $1, 1, 0, 0, \dots$. So $S \cdot (1 - X)^3 = X + X^2$. At $X = \frac1{1000}$ this gives
$$S = \frac{1000 \cdot 1001}{999^3} = \frac{1001000}{997002999} = 0.001\,004\,009\,016\,025 \dots$$
:::

A row of numbers in which each is calculated from the ones before it, always by the same sum of multiples, always comes from a fraction in this way. The polynomial in the denominator is the rule, and the one in the numerator is the beginning.

# Two books by telephone
@ How can a short message compare two long texts?

Two libraries have the same old book, a million letters long. Or do they? Perhaps in one of the copies a letter was changed a long time ago. The librarians talk by telephone, and they do not want to read a million letters to each other. Is there something short that one of them can say, so that the other one knows?

They could count letters. But that does not notice if two letters have changed places. They could agree on some fixed calculation. But whatever they agree on, if the message is short, there are different books with the same message, for there are far more books than short messages.

It helps to make the book a polynomial, and then to put in a number that is found by *chance*.

Let the letters be numbers, for example $1$ to $26$, and $0$ for a gap between words. The book is then a list of coefficients, and so a polynomial $f$. To keep the values short one calculates on a clock with $p$ hours, for a prime $p$. The first librarian throws dice for a place $a$ on this clock, calculates $f(a)$, and reads two numbers over the telephone, $a$ and $f(a)$. The second one puts the same $a$ into the other book.

:::piece books
:::

*Change the second line, and then ask at different places.* At most places the change is noticed. How many places are blind?

:::try blind
Let the two books be different, with polynomials $f$ and $g$ of degree less than $n$. At how many places $a$ can the two values agree?
+++ Ours
At these places $f - g$ is $0$. This is a polynomial other than $0$ of degree less than $n$. The hours of a clock with $p$ hours, $p$ a prime, form a field, and [there a polynomial other than $0$ has at most as many zeros as its degree says](R:dev.ring.free.values.do-values-decide). So there are at most $n - 1$ blind places.
:::

Take a prime of thirteen digits, for example $1000000000039$. Two numbers with thirteen digits are read out in half a minute. If the books are different, then at most a million of the more than a million million places are blind. The chance to hit one of them is less than one in a million.

:::try twice
How can the librarians make the chance of a mistake less than one in a million million? And what kind of mistake is never possible?
+++ Ours
They do it twice, with a new place found by chance. Then both places have to be blind. If the throws are independent, the chances are multiplied. If the books are the same, the values always agree. So if the values are different, the books are different, with certainty. A mistake is possible only if they agree.
:::

:::try enemy
Why must the place be found by chance? Suppose that the librarians always use $a = 12345$. Show how somebody who knows this can change some letters of the book so that nobody notices.
+++ A hint
You need a polynomial with $0$ at the place $12345$ whose coefficients are small, for the changed letters must still be letters. How many polynomials with coefficients from $0$ to $26$ and with $n$ terms are there?
+++ Ours
There are $27^n$ of them, but only $p$ values. As soon as $27^n > p$, two different ones have the same value at $12345$. So there are two different passages of the same length $n$ with the same value. For our prime ten letters are enough, since $27^{10}$ is more than two hundred million million. If one of these passages stands in the book, it can be replaced by the other. More generally each long text has many others with the same value.

If the place is chosen after the change, the enemy does not know which blind places would help.
:::

The same thought works for polynomials in several letters. There a polynomial can have infinitely many zeros. For example, $X - Y$ is $0$ on a whole line. But zeros are still *rare*.

:::law Zeros are rare
Let $F$ be a field, $S$ a finite set of $q \ge 1$ elements of $F$, and $f$ a polynomial in $n \ge 1$ letters over $F$ with total degree $d$, not the polynomial $0$. If one puts elements of $S$ for the letters, at most $d \cdot q^{n - 1}$ of the $q^n$ choices give $0$.
:::

:::try rare
Prove this for two letters. What do you need for one letter?
+++ A hint
Write $f$ as a polynomial in $Y$ whose coefficients are polynomials in $X$. Look at the highest power $Y^k$ that occurs.
+++ Ours
For one letter it says that there are at most $d$ zeros, and that we know. Let $f = g(X)Y^k + \dots$, with $g \neq 0$ and with lower powers of $Y$ behind. The degree of $g$ is at most $d - k$. So $g(x) = 0$ for at most $d - k$ of the elements $x$ of $S$. For each of them all $q$ values of $y$ may give $0$. For each other $x$ the polynomial $f(x, Y)$ has the degree $k$, so at most $k$ of the $y$ give $0$. Altogether there are at most $(d - k)q + kq = dq$ zeros.

For more letters one goes on in the same way. [Here is the whole proof](A:comb.algebraic.few-zeros).
:::

So one can test a formula by putting in numbers. Somebody claims that
$$(a^2 + b^2)(c^2 + d^2) = (ac - bd)^2 + (ad + bc)^2 .$$
If it is false, the difference of the two sides is a polynomial of degree at most $4$, other than $0$. Choose four whole numbers from $1$ to a million million, independently and by chance. The formula would then survive the test with a chance of at most $4$ in a million million.

:::try proof
Is such a test a proof? And how could one make a real proof out of putting in numbers?
+++ Ours
It is not a proof, though it is hard to be unlucky. But if one puts in *all* choices from a set $S$ with more than $4$ elements, it is a proof: if the difference of the sides were not the polynomial $0$, at most $4q^3$ of the $q^4$ choices would give $0$, and this is less than all if $q > 4$. So $5^4 = 625$ calculations prove the formula. By hand one would rather multiply out.
:::

# Exponents on a clock
@ What remains of a polynomial if its powers run in a circle?

Throw three dice and add. How often is the sum divisible by $5$? There are $216$ throws, and $216$ is not divisible by $5$. So the five possible remainders cannot occur equally often. Which one is preferred, and by how much?

:::piece remains
:::

*Choose the number of dice and the clock.* For six hours the matter is simple. For five and for seven hours something strange happens.

We have seen that the throws of several dice are counted by the powers of
$$D = X + X^2 + X^3 + X^4 + X^5 + X^6 .$$
We do not want to know the sums, but only their remainders. So we let the *exponents* live on a clock. We calculate as with polynomials, but with $X^5 = 1$.

:::try five
Calculate with $X^5 = 1$, and let $N = 1 + X + X^2 + X^3 + X^4$. Show that $X \cdot N = N$. What is $N^2$? Write $D$ with the help of $N$, and find $D^k$.
+++ A hint
$X^6 = X$ and $X^5 = 1$. So how do $D$ and $N$ differ?
+++ Ours
Multiplying by $X$ moves the five terms of $N$ round in a circle, so $XN = N$. Therefore $N^2 = 5N$, one $N$ for each term. In $D$ every power occurs once, and $X$ twice. So $D = N + X$. If one multiplies out $(N + X)^k$, every product that contains an $N$ is a multiple of $N$. So
$$D^k = c \cdot N + X^k$$
with a whole number $c$. Put $1$ for $X$, which is allowed since $1^5 = 1$. Then $6^k = 5c + 1$.
:::

So all remainders occur equally often, namely $\frac{6^k - 1}5$ times, except one, which has a *single throw more*. It is the remainder of $k$. With three dice the hours get $43, 43, 43, 44, 43$ throws. With ten dice there are more than sixty million throws, and still the difference is one throw.

:::try seven
How often is the sum of $k$ dice divisible by $7$?
+++ Ours
Now $X^7 = 1$ and $N = 1 + X + \dots + X^6$. This time $D = N - 1$. So $D^k = cN + (-1)^k$ with $6^k = 7c + (-1)^k$. The sum is divisible by $7$ in
$$c + (-1)^k = \frac{6^k + 6 \cdot (-1)^k}7$$
cases. For one die that is $0$, for two dice $6$, for three $30$.
:::

What have we done? We have kept the rules of calculation and have replaced the exponents $0, 1, 2, 3, \dots$ by the hours of a clock. A term $X^k$ now stands for an hour $k$, and terms are multiplied by adding the hours. One can take other things as exponents, for example negative numbers, points of a plane, or words. Only one needs a way to combine them.

:::read R:dev.ring.free.monoid.instead-of-exponents | What can take the place of the exponents?
On the clock with two hours two things that are not $0$ can have the product $0$. When can that happen, and when is it impossible?
:::

## Letting the letter turn

With the dice we were lucky, for $D$ was almost $N$. For other polynomials there is a method that always works. It needs a number whose powers run in a circle. For the clock with $n$ hours let $\omega$ be the complex number of size $1$ at an $n$-th part of the full angle. So $\omega^n = 1$, and no earlier power is $1$.

:::law Every n-th coefficient
Let $f = a_0 + a_1X + a_2X^2 + \dots$ be a polynomial with complex coefficients, $n \ge 1$, and $\omega$ as above. Then
$$a_0 + a_n + a_{2n} + \dots = \frac1n\left(f(1) + f(\omega) + \dots + f(\omega^{n - 1})\right).$$
:::

:::try turning
Prove this. By sums it is enough to look at $f = X^k$.
+++ Ours
For $f = X^k$ the right side is $\frac1n(1 + \omega^k + \omega^{2k} + \dots + \omega^{(n - 1)k})$. If $n$ divides $k$, every term is $1$, and the result is $1$. Otherwise let $s$ be the sum in the bracket. Multiplying by $\omega^k$ moves its terms round in a circle, so $\omega^k s = s$. Since $\omega^k \neq 1$, it follows that $s = 0$.
:::

:::try subsets
How many of the $1024$ subsets of $\{1, 2, \dots, 10\}$ have a sum that is divisible by $5$? The empty set has the sum $0$ and counts.
+++ A hint
What does $(1 + X)(1 + X^2)(1 + X^3) \cdots (1 + X^{10})$ count? To find its value at $\omega$ use that $X^5 - 1 = (X - 1)(X - \omega) \cdots (X - \omega^4)$, and put $X = -1$.
+++ Ours
In this product each factor decides whether a number is taken. So the coefficient of $X^k$ is the number of subsets with the sum $k$.

At $1$ the product is $1024$. At $\omega$ the factors for $1, \dots, 5$ are $1 + \omega, 1 + \omega^2, 1 + \omega^3, 1 + \omega^4$ and $1 + 1$, and for $6, \dots, 10$ they are the same again. Putting $X = -1$ in the hint gives $-2$ on the left and minus the product of these five factors on the right. So their product is $2$, and the value at $\omega$ is $4$. For $\omega^2, \omega^3, \omega^4$ the same five factors occur in another order. Altogether
$$\frac{1024 + 4 + 4 + 4 + 4}5 = 208 .$$
If all remainders were equally likely, one would expect $204.8$.
:::

:::answer 1
Lists of digits, books, dice, turning numbers: each time something else was put in the place of $X$. **What is a polynomial?** Answer again.
:::

# Round in whole numbers
@ Can a polynomial lead back to where one began?

Take a polynomial and a number, put the number in, put the result in again, and so on. With $X^2 - 1$ and the number $0$ one gets $0, -1, 0, -1, \dots$. After two steps one is back.

Is there a polynomial with whole coefficients that leads some whole numbers round in a circle of *three*? One can choose any degree and any coefficients. There are so many possibilities that this looks like a question of patience.

:::piece round
:::

*Look for a number that comes back after two steps, and then for one that comes back after three.* Here fractions are allowed.

:::try differences
Let $f$ have whole coefficients, and let $a$ and $b$ be different whole numbers. Show that $a - b$ divides $f(a) - f(b)$. Is there such a polynomial with $f(2) = 5$ and $f(7) = 9$?
+++ A hint
What do you know about $a^k - b^k$?
+++ Ours
The difference $a^k - b^k$ is $(a - b)(a^{k - 1} + a^{k - 2}b + \dots + b^{k - 1})$, so it is divisible by $a - b$. The difference $f(a) - f(b)$ is a sum of multiples of such differences. The constant terms cancel. For the question $7 - 2 = 5$ would have to divide $9 - 5 = 4$. So there is no such polynomial.
:::

:::law No circle of three
Let $f$ be a polynomial with whole coefficients, and let $x$ be a whole number to which one returns if one applies $f$ again and again. Then one returns after one step or after two.
:::

:::try circle
Prove it. Let $x_1 \to x_2 \to \dots \to x_m \to x_1$ be a circle of different whole numbers, and look at the steps $x_2 - x_1$, $x_3 - x_2$ and so on.
+++ A hint
Each step divides the next one, and the last one divides the first. What does this say about their sizes?
+++ Another hint
What is the sum of all steps?
+++ Ours
By what we have just shown, $x_2 - x_1$ divides $f(x_2) - f(x_1) = x_3 - x_2$, and so on round the circle. If $m = 1$, there is nothing to show. If $m \ge 2$, no step is $0$. Each step divides the next, so the sizes do not get smaller, and after one round they are what they were. So all steps have the same size.

Their sum is $0$, since one returns. So there are steps in both directions, and somewhere a step $d$ is followed by a step $-d$. Then one is back after two steps. Since the numbers of the circle are different, $m = 2$.
:::

What was needed? Only that one step divides the next. For fractions the word "divides" says nothing, for each fraction other than $0$ divides all others. So there everything should be possible.

:::try prescribed
Find a polynomial with rational coefficients that leads $1$ to $2$, $2$ to $3$ and $3$ to $1$. Can one do the same with any circle of any length?
+++ Ours
One looks for $aX^2 + bX + c$ with $a + b + c = 2$, $4a + 2b + c = 3$ and $9a + 3b + c = 1$. This gives $-\frac32X^2 + \frac{11}2X - 2$. For a circle of $m$ different numbers there is always a polynomial of degree less than $m$, since [values at $m$ places can be prescribed](A:ring.interpolation.lagrange).
:::

For long circles one pays with a high degree. What if we keep the degree at $2$? By moving and stretching the line one can bring each polynomial of degree $2$ into the form $X^2 + c$, without changing which circles there are.

:::try quarter
Follow the number $-\frac14$ under $X^2 - \frac{29}{16}$.
+++ Ours
One gets $\frac1{16} - \frac{29}{16} = -\frac74$, then $\frac{49}{16} - \frac{29}{16} = \frac54$, then $\frac{25}{16} - \frac{29}{16} = -\frac14$. So there is a circle of three.
:::

:::try denominators
Let $c$ be a whole number. Show that a fraction that is not a whole number never comes back under $X^2 + c$.
+++ Ours
Let $x = \frac uv$ in lowest terms with $v \ge 2$. Then $x^2 + c = \frac{u^2 + cv^2}{v^2}$. No prime divides both $v$ and $u^2 + cv^2$, for it would divide $u^2$ and so $u$. So the new denominator is $v^2$. With each step the denominator is squared, and it never gets back to $v$.
:::

:::try pairs
Find all circles of two rational numbers under polynomials of the form $X^2 + c$ with a rational $c$.
+++ A hint
Let $x \to y \to x$ with $x \neq y$. Subtract the two equations.
+++ Ours
From $x^2 + c = y$ and $y^2 + c = x$ one gets $x^2 - y^2 = y - x$, so $x + y = -1$. Then $c = y - x^2 = -(x^2 + x + 1)$. If one goes backwards, each rational $x$ other than $-\frac12$ gives a circle $x \to -1 - x \to x$ for this $c$. For $x = 0$ it is $c = -1$, with which we began. For $x = \frac14$ it is $c = -\frac{21}{16}$.
:::

So circles of one, two and three rational numbers exist for suitable $c$. A circle of four does not exist for any rational $c$, and neither does one of five. Both are theorems, [of Morton and of Flynn, Poonen and Schaefer](https://people.maths.ox.ac.uk/flynn/arts/art11.pdf), and each needs deep knowledge of one curve. A little question about putting in numbers has become a question about curves with few rational points.

# Polynomials that change places
@ For which polynomials does the order not matter?

One can put numbers into a polynomial, and also another polynomial. From $f$ and $g$ one gets $f(g(X))$ and $g(f(X))$. As a rule these are different. Squaring and then adding $1$ is not the same as adding $1$ and then squaring.

For powers the order does not matter: $(X^2)^3 = (X^3)^2$. Are there other pairs?

:::piece order
:::

*The two curves show $f(g(x))$ and $g(f(x))$, for $f = X^2 + c$ and $g = X^3 + bX$. Move the two sliders until there is only one curve.* There are two places where this happens.

The first one is $c = 0$, $b = 0$, the powers. The second is a surprise. To understand it we put something unusual for $X$, namely $x + \frac1x$.

:::try reciprocal
Let $t = x + \frac1x$. Write $x^2 + \frac1{x^2}$ and $x^3 + \frac1{x^3}$ as polynomials in $t$.
+++ Ours
It is $t^2 = x^2 + 2 + \frac1{x^2}$, so $x^2 + \frac1{x^2} = t^2 - 2$. And $t^3 = x^3 + 3x + \frac3x + \frac1{x^3}$, so $x^3 + \frac1{x^3} = t^3 - 3t$.
:::

:::law The polynomials behind the powers
For each $n \ge 1$ there is a polynomial $P_n$ with whole coefficients and with
$$P_n\left(x + \frac1x\right) = x^n + \frac{1}{x^n}$$
for all complex $x \neq 0$. For all $m, n \ge 1$ it is $P_m(P_n(X)) = P_{mn}(X) = P_n(P_m(X))$.
:::

:::try behind
Prove it.
+++ A hint
Multiply $x^n + \frac1{x^n}$ by $x + \frac1x$.
+++ Ours
The product in the hint is $x^{n + 1} + \frac{1}{x^{n + 1}} + x^{n - 1} + \frac{1}{x^{n - 1}}$. So with $P_0 = 2$ and $P_1 = X$ one gets all others from $P_{n + 1} = X \cdot P_n - P_{n - 1}$. The coefficients are whole numbers.

If one puts $x + \frac1x$ into $P_n$, one gets $x^n + \frac{1}{x^n}$. That is again a number plus its reciprocal, now for $x^n$. So $P_m$ makes $x^{mn} + \frac1{x^{mn}}$ of it. The polynomials $P_m(P_n(X))$ and $P_{mn}(X)$ therefore agree at all numbers of the form $x + \frac1x$. There are infinitely many of them, so the two are equal.
:::

So $P_2 = X^2 - 2$ and $P_3 = X^3 - 3X$ change places, and that was the second place on the sliders. In a disguise the powers have come back. If $x$ is the complex number of size $1$ at the angle $\varphi$, then $x + \frac1x = 2\cos\varphi$, and $P_n(2\cos\varphi) = 2\cos n\varphi$. So up to a factor these are [the polynomials of Chebyshev](A:ana.approx.chebyshev). Putting something into $X^2 - 2$ is doubling an angle.

:::try nearly
Calculate $(2 + \sqrt3)^{10}$ with a calculator. Why is it so close to a whole number?
+++ A hint
What is $\frac{1}{2 + \sqrt3}$?
+++ Ours
One gets $524173.999998\dots$. Let $x = 2 + \sqrt3$. Then $\frac1x = 2 - \sqrt3$, for the product is $4 - 3 = 1$. So $x + \frac1x = 4$, and $x^{10} + \frac1{x^{10}} = P_{10}(4)$ is a whole number, namely $524174$. The other part $\frac1{x^{10}}$ is less than two millionths.
:::

:::try heptagon
Where does $X^2 - 2$ have a circle of three real numbers? Why do these not contradict what we know about whole numbers?
+++ A hint
Look for an angle that comes back after it has been doubled three times.
+++ Ours
Let $\varphi$ be a seventh of the full angle. Doubling gives $2\varphi$, $4\varphi$ and $8\varphi$, and $8\varphi$ is $\varphi$ and a full turn. So
$$2\cos\varphi \to 2\cos2\varphi \to 2\cos4\varphi \to 2\cos\varphi .$$
The three numbers are different, since they are about $1.25$, $-0.45$ and $-1.80$. They are not whole numbers, and by our law they cannot be.
:::

:::try count
How many real numbers does one return to after three steps of $X^2 - 2$, if one begins there? You may use that all of them lie between $-2$ and $2$.
+++ A hint
Write the number as $2\cos\varphi$. When is $\cos 8\varphi = \cos\varphi$?
+++ Ours
It is so if $8\varphi - \varphi$ or $8\varphi + \varphi$ is a multiple of the full angle. So $\varphi$ is a multiple of a seventh or of a ninth of the full angle. With $\varphi$ from $0$ to half the full angle the sevenths give $4$ angles and the ninths give $5$, and $0$ is among both. So there are $8$ numbers. That is as many as there can be, since $P_8(X) - X$ has the degree $8$.

Two of them, $2$ and $-1$, stay where they are. The other six form two circles of three.
:::

Are there further families? Perhaps there is a polynomial of degree $3$ that changes places with $X^2 + 1$. One can look for it for a long time.

:::try unique
Let $q = X^2 + c$ with a real $c$, and let $n \ge 1$. Show that at most one real polynomial $P$ of degree $n$ changes places with $q$, that is, $P(q(X)) = q(P(X))$.
+++ A hint
What is the leading coefficient of $P$? Then let $P$ and $Q$ be two such polynomials, and compare the degrees in $P(q) - Q(q) = P^2 - Q^2$.
+++ Ours
Let $a$ be the leading coefficient of $P$. On the left the leading coefficient is $a$, on the right it is $a^2$. So $a = 1$.

Let $P \neq Q$ both change places with $q$. Then $P(q) - Q(q) = (P^2 + c) - (Q^2 + c) = (P - Q)(P + Q)$. Let $R = P - Q$, of degree $r$. Since both have the leading coefficient $1$, we have $r < n$, and $P + Q$ has the degree $n$. On the left stands $R(q)$, of degree $2r$. On the right the degree is $r + n$. So $r = n$, a contradiction.
:::

:::law Only two families
Let $c$ be a real number. If a real polynomial of degree $3$ changes places with $X^2 + c$, then $c = 0$ or $c = -2$.
:::

:::try families
Prove it.
+++ A hint
Let $P$ be such a polynomial. The left side of $P(X^2 + c) = P(X)^2 + c$ does not change if one puts $-X$ for $X$.
+++ Ours
By the hint $P(-X)^2 = P(X)^2$, so $(P(-X) - P(X))(P(-X) + P(X)) = 0$, and one of the factors is $0$. As the degree is $3$, it is $P(-X) = -P(X)$. So $P = X^3 + bX$. Now compare
$$(X^2 + c)^3 + b(X^2 + c) \quad\text{with}\quad (X^3 + bX)^2 + c .$$
At $X^4$ one reads $3c = 2b$, at $X^2$ one reads $3c^2 + b = b^2$, and the constant terms give $c^3 + bc = c$. With $b = \frac32c$ the second equation becomes $\frac34c^2 + \frac32c = 0$, so $c = 0$ or $c = -2$. For $c = -2$ we have $b = -3$, and the third equation holds too: $-8 + 6 = -2$.
:::

So for each $c$ other than $0$ and $-2$ the polynomial $X^2 + c$ has no partner of degree $3$. The two exceptions are the two in which one can *calculate* what happens after many steps, because behind them stands a multiplication.

:::answer 2
A polynomial can be asked, multiplied, compared, wound up, and put into another one. **What is a polynomial?** What do all these uses have in common?
:::

# Lines in every direction
@ What does a polynomial know about a set of points?

In 1917 Sōichi Kakeya asked in how small a region of the plane one can turn a needle around, so that it points in the opposite direction in the end. The needle takes all directions on its way. Besicovitch found something that nobody had expected. There are sets in the plane that contain a needle of length $1$ in every direction and nevertheless have the area $0$.

We ask the same on a small plane. Its points are the pairs of hours of the clock with $5$ hours. A line consists of the points $a + tb$, where $t$ runs through the five hours and $b \neq 0$ is the direction. If a line leaves the square on one side, it comes in again on the other. There are six directions.

:::piece lines
:::

*Choose points so that there is a whole line in each of the six directions. How few points are enough?* All $25$ will certainly do.

:::try plane
Show that at least $15$ points are needed. More generally, on the plane over a field with $q$ elements at least $\frac{q(q + 1)}2$ points are needed.
+++ A hint
Take the lines one after the other. How many new points does the third one bring, at least?
+++ Ours
Two lines with different directions meet in exactly one point. So the first line brings $q$ points, the second at least $q - 1$ new ones, the third at least $q - 2$, and so on. There are $q + 1$ directions. The sum is at least $q + (q - 1) + \dots + 1 + 0 = \frac{q(q + 1)}2$.
:::

So on these planes there is no miracle as in Besicovitch's theorem. About half of all points are needed. But what about space, with three or more coordinates? There two lines of different directions need not meet at all, and our way of counting becomes weak: with $q$ lines it finds about $\frac{q^2}2$ points, and it does not get much further, while the space has $q^3$. Thomas Wolff asked the question in 1999, and for years only partial results were known. In 2008 Zeev Dvir found a proof that fits on one page. It uses polynomials, of which nobody had spoken in the question.

:::law Lines in every direction
Let $F$ be a field with $q$ elements and $n \ge 1$. Let $E$ be a set of points of $F^n$ that contains a line in every direction. Then $E$ has at least
$$\binom{q + n - 1}{n} \ge \frac{q^n}{n!}$$
points.
:::

The first form of the proof gave a little less. [Noga Alon and Terence Tao saw at once](https://arxiv.org/abs/0803.2336) how to change it so that it gives the right power of $q$. We find it in three steps. Suppose that $E$ has fewer points.

:::try vanish
There are $\binom{q + n - 1}n$ products of the letters $X_1, \dots, X_n$ whose degree is at most $q - 1$. Show that there is a polynomial $f \neq 0$ of degree at most $q - 1$ that is $0$ at every point of $E$.
+++ Ours
Write $f$ with unknown coefficients. For each point of $E$ the condition $f = 0$ is one linear equation in these coefficients, without a constant term. There are fewer equations than unknowns. So there is a solution in which not all coefficients are $0$.
:::

:::try along
Let $d$ be the degree of $f$, and let $g$ be the sum of its terms of degree exactly $d$. Let $b \neq 0$ be a direction, and let the line with the points $a + tb$ lie in $E$. Show that $g(b) = 0$.
+++ A hint
$f(a + tb)$ is a polynomial in $t$. What is its degree at most, and how many zeros does it have? What is its coefficient at $t^d$?
+++ Ours
The polynomial $f(a + tb)$ in $t$ has at most the degree $d \le q - 1$. But it is $0$ for all $q$ elements $t$ of the field. So it has more zeros than its degree allows, and all its coefficients are $0$. The coefficient at $t^d$ is $g(b)$, for from a product of $d$ factors $a_i + tb_i$ one gets $t^d$ only by taking $tb_i$ each time.
:::

:::try finish
Finish the proof.
+++ Ours
There is a line in $E$ in every direction. So $g(b) = 0$ for all $b \neq 0$. As $E$ is not empty, $f$ is not a constant, so $d \ge 1$ and also $g(0) = 0$. So $g$ is $0$ at all $q^n$ points. But $g$ is a polynomial other than $0$ of degree $d < q$, and zeros are rare: there are at most $dq^{n - 1} < q^n$ of them. That is a contradiction.
:::

The set $E$ was arbitrary and had no order at all. The polynomial put an order into it. It was small enough in degree to be controlled along lines, and it had enough coefficients to be $0$ on all of $E$.

## A game with 81 cards

In a card game each card has four properties, for example number, colour, filling and shape. Each property has three values, and each combination occurs on one card. Three cards form a *set* if in each property they are all the same or all different.

:::try sum
Write the three values of each property as $0, 1, 2$ on the clock with three hours. Show that three different cards form a set exactly if their sum is $0$ in each place. How many sets are there?
+++ Ours
The sum of three hours $u + v + w$ is $0$ if all are equal, since $3u = 0$, and if all are different, since $0 + 1 + 2 = 0$. If exactly two are equal, it is $2u + w = w - u \neq 0$. So the claim holds in each place.

For any two different cards there is exactly one third card with sum $0$, and it differs from both. So there are $\frac{81 \cdot 80}{6} = 1080$ sets.
:::

:::piece cards
:::

*Lay down as many cards as you can without a set.* A card that would complete a set is closed. It is easy to reach $12$ and hard to reach $18$.

In 1970 Giuseppe Pellegrino proved that among $21$ cards there is always a set, and that $20$ is possible. For five properties the greatest number is $45$, for six it is $112$. For large $n$ people wanted to know whether cards without a set can make up more than a part $c^n$ of all $3^n$ cards for every $c < 1$. For decades it was not known. In 2016 Ernie Croot, Vsevolod Lev and Péter Pál Pach found a new argument for a question close to this one. In the same year Jordan Ellenberg and Dion Gijswijt carried it over: there are always [at most $3 \cdot 2.76^n$ cards without a set](A:comb.algebraic.cap-set). The proof is short, and it is again about polynomials of small degree with many coefficients.

# Your turn
@ What would you put for X?

## Four problems

:::try fixed
**Few numbers come back.** Let $f$ have whole coefficients and the degree $n \ge 2$. Show that there are at most $n$ whole numbers to which one returns if one applies $f$ again and again.
+++ A hint
If every such number is fixed by $f$, count the zeros of $f(X) - X$. Otherwise there is a circle $a \to b \to a$ with $a \neq b$.
+++ Another hint
Let $t$ be another such number and $u = f(t)$. Compare $t - a$ with $u - b$, and $t - b$ with $u - a$.
+++ Ours
We know that each such number returns after one step or two. If all return after one step, they are zeros of $f(X) - X$, which has the degree $n$. So there are at most $n$.

Otherwise let $a \to b \to a$ with $a \neq b$. Let $t$ be a number that returns, and $u = f(t)$, so $f(u) = t$. Then $t - a$ divides $u - b$, and $u - b$ divides $t - a$. So the two have the same size. In the same way $t - b$ and $u - a$ have the same size. If $t - a = u - b$ and $t - b = u - a$, then by subtracting $b - a = a - b$, which is false. So $t - a = -(u - b)$ or $t - b = -(u - a)$. In both cases $t + u = a + b$. So $t$ is a zero of $f(X) + X - a - b$. This also holds for $t = a$ and $t = b$. This polynomial has the degree $n$, so there are at most $n$ such numbers.
:::

:::try four
**One, and never minus one.** A polynomial with whole coefficients has the value $1$ at four different whole numbers. Can it have the value $-1$ at a whole number? What if it is $1$ at only three places?
+++ A hint
Write it as $1 + (X - a)(X - b)(X - c)(X - d) \cdot g$.
+++ Ours
A polynomial with whole coefficients that is $0$ at a whole number $a$ is $X - a$ times a polynomial with whole coefficients. So the form in the hint is right. If the value at $x$ were $-1$, then $(x - a)(x - b)(x - c)(x - d) \cdot g(x) = -2$. The four brackets are different whole numbers that divide $2$. So they are $1, -1, 2, -2$, and their product is $4$. But $4$ does not divide $2$. So it is impossible.

With three places it is possible: $1 \cdot (-1) \cdot 2 = -2$. For example, $1 + (X - 1)(X + 1)(X + 2)$ is $1$ at $1$, $-1$ and $-2$, and at $0$ it is $-1$.
:::

:::try primes
**Subsets for a prime.** Let $p$ be an odd prime. How many subsets of $\{1, 2, \dots, 2p\}$ have a sum divisible by $p$?
+++ A hint
For $p = 5$ we have done it.
+++ Ours
At $1$ the product $(1 + X)(1 + X^2) \cdots (1 + X^{2p})$ is $4^p$. At $\omega^j$ with $0 < j < p$ the factors for $1$ to $p$ are the numbers $1 + \omega^i$, each once, since the multiples of $j$ run through all hours. Put $-1$ into $X^p - 1$. On the left one gets $-2$. On the right there are $p$ factors $-1 - \omega^i$, and since $p$ is odd, one gets minus the product of the $1 + \omega^i$. So this product is $2$, and the whole value is $2 \cdot 2 = 4$. The number is
$$\frac{4^p + 4(p - 1)}p .$$
For $p = 3$ it is $24$ of $64$ subsets.
:::

:::try caps
**Cards with more properties.** Show that among the nine cards with two properties one can find four without a set, but not five. Then show: if there are $A$ cards without a set for $k$ properties and $B$ for $l$ properties, then there are $AB$ for $k + l$ properties.
+++ A hint
For the five cards, divide the square of nine points into three parallel lines. One of them contains exactly one of the five.
+++ Ours
The four cards $(0,0), (0,1), (1,0), (1,1)$ contain no set. For among three of them two agree in the first place, so all three would have to, and then the second places would be three different values of only two.

Suppose that five points contain no line. Then the three horizontal lines contain at most two each, so two, two and one. Let $P$ be the point that is alone on its horizontal line. Three other lines go through $P$. The other four points lie on these three lines. So one of the lines contains two of them, and together with $P$ it is full.

For the last part put each of the $A$ cards in front of each of the $B$ cards. Let three different of these long cards form a set. Then their front parts are all equal or form a set, since three elements with the sum $0$ are all equal or all different. A set is excluded, so they are equal. In the same way the back parts are equal. But then the three cards are not different.

With the $20$ cards for four properties this gives $20^m$ cards for $4m$ properties. That is more than $2.11^n$ for $n = 4m$.
:::

:::answer 3
**What is a polynomial?** Answer for the last time.
:::

:::ours
**Our answer.** A polynomial is a calculation that waits for its number. It says what to do with $X$, and it does not say what $X$ is. One may put in $10$ or $1000$ and gets a number in whose digits the polynomial can be read. One may put in a number found by chance, and learns whether two long lists are the same. One may put in something that comes back after five steps, and the exponents run on a clock. One may put in another polynomial.

Whatever one puts in, sums go to sums and products to products. Therefore each equation between polynomials becomes an equation between the results. That is their whole use.

They are more than their values. But over a field a polynomial is held fast by few values, since its zeros are at most as many as its degree. This makes it rigid. It can be made to be $0$ on any small set, and then it can no longer do what it wants elsewhere.

The letter does not matter, and neither do the exponents. What matters is that the powers can be multiplied and that nothing else is assumed about them.
:::

## Still open

How many cards without a set are there for large $n$? The best upper bound is, up to a constant factor, $2.756^n$, and the best examples have [a little more than $2.22^n$](https://en.wikipedia.org/wiki/Cap_set). The number that belongs in the middle is not known. Already for seven properties nobody knows the greatest number of cards.

And does $X^2 + c$ with a rational $c$ ever lead rational numbers in a circle of six? One believes that circles of more than three do not exist. For four and five this is proved. For six it was proved by Michael Stoll, [but only if the conjecture of Birch and Swinnerton-Dyer is true in one particular case](https://arxiv.org/abs/0803.2836).
