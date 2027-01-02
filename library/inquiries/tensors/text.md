title: A place for two
question: What does a bilinear map become when it is made linear?
design: tensors
needs: matrices, linear maps, bases and dimension, independent vectors, eigenvalues, dot product, permutations, polynomials, complex numbers, calculating modulo a prime
colour: #51306f
form: chapters

# Two coins that agree
@ What can two things have together that neither has alone?

Two coins lie under two cups. You may not look yet, but you know how likely each of the four cases is: both show heads, both show tails, or one of each, in two ways. If you lift the first cup, do you learn something about the coin under the second?

:::piece coins
:::

*Give weight to the four cases.* *For which weights does the first coin tell you nothing about the second?* Find several examples, and try to say what they have in common.

:::try tellsnothing
Let the four chances be $p_{hh}, p_{ht}, p_{th}, p_{tt}$, with the sum $1$. Show that the coins tell each other nothing if and only if $p_{hh}\,p_{tt} = p_{ht}\,p_{th}$. (If the first coin shows heads for certain, or tails for certain, there is nothing to learn from it, and this counts too.)
+++ A hint
Compare the two rows of the table. When is the share of heads for the second coin the same in both?
+++ Ours
If both rows have a sum that is not $0$, the share of heads for the second coin is $\frac{p_{hh}}{p_{hh} + p_{ht}}$ in the first row and $\frac{p_{th}}{p_{th} + p_{tt}}$ in the second. They are equal if $p_{hh}(p_{th} + p_{tt}) = p_{th}(p_{hh} + p_{ht})$, and this says $p_{hh}p_{tt} = p_{ht}p_{th}$. If a row is zero, both products are $0$, and there is nothing to learn.
:::

In this case the table is a product. If the first coin has the chances $u = (u_h, u_t)$ and the second $v = (v_h, v_t)$, the pair has the table with the entries $u_iv_j$. We write $u \otimes v$ for it. Now take two coins that always agree and show heads half of the time. The table is
$$\begin{pmatrix} \tfrac12 & 0\\ 0 & \tfrac12\end{pmatrix} ,$$
and $\frac14 \ne 0$. So there are no lists $u$ and $v$ for it. Each coin alone is an ordinary fair coin. What is special about them lies in neither of the two.

:::try mixtures
Show that every table of chances for two coins is a mixture of products: one sometimes lays down the one product pair and sometimes the other. How many products does one need at most?
+++ Ours
Two are enough. If the first coin shows heads with the chance $a$ and tails with the chance $1 - a$, both not $0$, the table is $a\,(1, 0) \otimes v + (1 - a)\,(0, 1) \otimes w$, where $v$ and $w$ are the chances of the second coin in the two cases. If $a$ is $0$ or $1$, one product is enough.
:::

So the tables of pairs are more than the pairs of tables. They are sums of products. This is no speciality of coins. The price of a purchase, the area of a rectangle, the work of a motor are all made from two things, and they are linear in each of them while the other is held fixed. Such a rule is called *bilinear*. A motor that uses $2$ kilowatts for $3$ hours needs $6$ kilowatt hours. The double power needs the double, and so does the double time.

What can one still find out about the two things when one knows their product? From the $6$ kilowatt hours on the bill one cannot read whether it was $2$ kilowatts for $3$ hours or $3$ kilowatts for $2$ hours. That is no defect of the bill. Every rule that is fair to both sides in this way forgets the same.

:::law What a product forgets
Let $u, u^\prime \in U$ and $v, v^\prime \in V$ be vectors with $u \otimes v = u^\prime \otimes v^\prime \ne 0$. Then there is a number $c \ne 0$ with $u^\prime = c\,u$ and $v^\prime = \frac1c\,v$.
:::

:::try forgets
Prove it for lists of numbers, where $u \otimes v$ is the table of all $u_iv_j$.
+++ A hint
Some entry $u_iv_j$ is not $0$. Look at its row and at its column.
+++ Ours
Let $u_iv_j = u_i^\prime v_j^\prime \ne 0$. Then none of the four numbers is $0$. The column $j$ says $u_kv_j = u_k^\prime v_j^\prime$ for all $k$, so $u^\prime = c\,u$ with $c = \frac{v_j}{v_j^\prime}$. The row $i$ says in the same way $v^\prime = d\,v$ with $d = \frac{u_i}{u_i^\prime} = \frac1c$.
:::

And nothing else is forgotten. All that two vectors can tell when one asks only bilinear questions is in the table of their products. This is the meaning of the sign $\otimes$ in general: [every bilinear map](A:lin.bilinear.exists) is a linear map of the place $U \otimes V$ where the products live, and [there is only one such place](A:lin.bilinear.only-one). If $U$ has $m$ dimensions and $V$ has $n$, then the place for two [has $mn$](A:lin.multilinear.tensor-basis). It contains more than the products, and most of what follows comes from the rest: from two coins that agree.

:::answer 0
A first answer. **What does a bilinear map become when it is made linear?** What is gained, and what has been forgotten?
:::

:::read R:dev.lin.tensors.universal.place-for-pairs | What is a tensor?
There the place for two is built for any two vector spaces.
:::

:::read R:dev.lin.tensors.rank.tables-for-adding | How many products does a tensor need?
There one counts the least number of products whose sum is a given table.
:::

:::found
- Two coins tell each other nothing exactly if their table is a product
- The tables for two are sums of products, and not only products
- A product forgets how a factor was shared between the two, and nothing more
:::

# No second copy
@ Which things can be doubled?

A machine copies texts. It reads a letter and writes it twice. The letters are the vectors $e_1, \dots, e_n$ of a basis, and the machine sends $e_i$ to $e_i \otimes e_i$. But now somebody puts in a coin: an uncertain letter, heads with the chance $\frac12$ and tails with the chance $\frac12$. The machine does with heads and with tails what it always does. Out come two coins that always agree.

That is not what one wanted. Two copies of a fair coin should be two fair coins that one can toss one after the other, and they would agree only half of the time. Is there a better machine?

Whatever a machine does with chances, it is linear. If one puts in the one thing with the chance $a$ and the other with the chance $1 - a$, the results come out with the same chances. But $v \otimes v$ is not linear in $v$.

:::law What can be copied
Let $D$ be a linear map from a vector space $V$ to $V \otimes V$. The vectors $v \ne 0$ with $D(v) = v \otimes v$ are independent.
:::

So on a space of $n$ dimensions no machine copies more than $n$ things correctly. And it can copy $n$ of them if they are independent, as the letters are.

:::try copying
Prove the law.
+++ A hint
Suppose that one copied vector $w$ is a sum of multiples of other copied vectors $v_1, \dots, v_k$, which are independent. Calculate $D(w)$ in two ways.
+++ Another hint
The products $v_i \otimes v_j$ are independent too.
+++ Ours
If the copied vectors were dependent, there would be independent ones $v_1, \dots, v_k$ among them and another one $w = a_1v_1 + \dots + a_kv_k$. Since $D$ is linear, $D(w) = \sum_i a_i\,v_i \otimes v_i$. Since $w$ is copied, $D(w) = w \otimes w = \sum_{i,j}a_ia_j\,v_i \otimes v_j$.

The $v_i \otimes v_j$ are independent. So $a_ia_j = 0$ for $i \ne j$ and $a_i^2 = a_i$. At most one $a_i$ is not $0$, and it is $1$. As $w \ne 0$, we get $w = v_i$ for some $i$. But $w$ was another one.
:::

Now take a coin whose chance $p$ of heads you do not know. You may toss it once. Can you lay down two coins that behave like two tosses of it, whatever $p$ is? You may use the result, and dice of your own. By the law it cannot work for three different values of $p$, since the vectors $(p, 1 - p)$ lie in a plane. But perhaps for two values, if somebody tells you beforehand which two are possible?

:::try onetoss
Let $0 \le p < q \le 1$. Suppose that one toss of a coin, whose chance of heads is $p$ or $q$, can be turned into two independent tosses of the same coin in both cases. Show that $p = 0$ and $q = 1$.
+++ A hint
The machine is known if one knows what it does with heads and with tails. Write $(1, 0)$ as a sum of multiples of $(p, 1 - p)$ and $(q, 1 - q)$.
+++ Another hint
What chance does the machine give to the result "both tails" if heads is put in? Chances are not negative.
+++ Ours
Let $v_p = (p, 1 - p)$ and $v_q = (q, 1 - q)$. Then $(1, 0) = \frac{(1 - p)\,v_q - (1 - q)\,v_p}{q - p}$. So if heads is put in, "both tails" has the chance
$$\frac{(1 - p)(1 - q)^2 - (1 - q)(1 - p)^2}{q - p} = -(1 - p)(1 - q) .$$
This must not be negative, so $q = 1$, as $p < 1$. In the same way $(0, 1) = \frac{q\,v_p - p\,v_q}{q - p}$, and if tails is put in, "both heads" has the chance $\frac{qp^2 - pq^2}{q - p} = -pq$. So $p = 0$, as $q > 0$.
:::

So a single toss can be doubled only for coins that need no tossing. With more tosses it does not become better.

:::try moretosses
You may toss the unknown coin $k$ times. Show that no rule makes $k + 1$ independent tosses out of this for every $p$ between $0$ and $1$.
+++ A hint
With what chance does your rule give heads $k + 1$ times? What kind of function of $p$ is that?
+++ Ours
Each result with $h$ heads and $k - h$ tails has the chance $p^h(1 - p)^{k-h}$. For each of them the rule gives "heads $k + 1$ times" with some fixed chance. So altogether it does this with a chance that is a polynomial in $p$ of degree at most $k$. It should be $p^{k+1}$ for all $p$ between $0$ and $1$. Two polynomials that agree at infinitely many places are equal, and these have different degrees.
:::

In the world of atoms the states are vectors too, this time with complex numbers, and everything that can happen to them without looking is linear. So [a state cannot be copied](A:ana.quantum.no-cloning) unless one knows that it is one of a few that are perpendicular. William Wootters and Wojciech Zurek, and independently Dennis Dieks, pointed this out in 1982. It is bad for those who build computers from such states, because they can make no safety copies. And it is good for those who send secrets: nobody can keep a copy of the message and pass on the original untouched.

:::found
- Letters can be copied, and uncertain letters cannot
- The things that one linear map copies are independent
- One toss never makes two, and $k$ tosses never make $k + 1$
:::

# Three tests
@ Can one see two hidden groups that nobody has marked?

A thousand people have taken a test, which one passes or fails. Then they took a second one. The results hang together: who passed the first has passed the second more often. You suspect that there are two sorts of people, and that within each sort the tests have nothing to do with each other. But nobody wears a sign. Can you find out from the results how large the two groups are, and how good each of them is?

The table for two tests is then $x_1\,a_1 \otimes b_1 + x_2\,a_2 \otimes b_2$. Here $x_1$ and $x_2$ are the sizes of the groups, $a_i$ has the chances of group $i$ to pass and to fail the first test, and $b_i$ the same for the second.

:::try twotests
Take the table in which $250$ people pass both tests, $250$ only the first, $100$ only the second, and $400$ none. Find two quite different ways to divide the people into two groups so that the table comes out.
+++ A hint
You could put all who passed the first test into one group.
+++ Ours
One way: group one has the $500$ people who passed the first test, and half of them pass the second. Group two has the $500$ others, and a fifth of them pass the second.

Another way: two groups of $500$. In the first $80$ of a hundred pass the first test and $60$ of a hundred the second, in the other $20$ and $10$ of a hundred. Then both are passed by $500(0.48 + 0.02) = 250$, only the first by $500(0.32 + 0.18) = 250$, only the second by $500(0.12 + 0.08) = 100$, and none by $500(0.08 + 0.72) = 400$.

Both tables are the same, and there are infinitely many more ways: one may change the two chances in the first test a little and calculate the rest.
:::

With two tests the question has no answer. Psychologists have quarrelled about this for a long time. Charles Spearman explained in 1904 the results of school children by one hidden ability, and others explained the same tables by several abilities, in many ways. Now let there be a third test.

:::piece tests
:::

*You choose how good each group is in the first test.* The sizes of the groups and the other chances are then calculated so that the tables of the first test with the second and of the first with the third come out right. What is left to compare are two numbers: how many people pass the second and the third test, and how many pass all three. *Make both right at once.* *Is there more than one place where it works?*

:::law Three are enough
Let $a_1, \dots, a_r$ be independent, let $b_1, \dots, b_r$ be independent, and let $c_1, \dots, c_r$ be different from $0$ and no two of them multiples of each other, all real vectors. If
$$\sum_{i=1}^r a_i \otimes b_i \otimes c_i = \sum_{i=1}^r a_i^\prime \otimes b_i^\prime \otimes c_i^\prime ,$$
then both sums have the same terms, perhaps in another order.
:::

With two factors this is never so for $r \ge 2$: in place of $a_1 \otimes b_1 + a_2 \otimes b_2$ one may write $a_1 \otimes (b_1 - b_2) + (a_1 + a_2) \otimes b_2$. With three factors the sum knows its parts.

:::try threeareenough
Prove the law.
+++ A hint
Let a linear function $f$ act on the third factor. Then the box becomes a table $M_f = \sum f(c_i)\,a_i \otimes b_i$. Do this with two functions and compare the two tables.
+++ Another hint
Read the tables as maps that send a functional on the side of the $b_i$ to a vector on the side of the $a_i$. If $M_g$ can be reversed, what are the eigenvectors of $M_fM_g^{-1}$?
+++ Ours
Choose a linear function $g$ with $g(c_i) \ne 0$ for all $i$, and then $f$ so that the numbers $\lambda_i = \frac{f(c_i)}{g(c_i)}$ are all different. This is possible. The functions with $g(c_i) = 0$ form a proper subspace, and a real vector space is not a union of finitely many of these. For $f$ one has to avoid $f\bigl(g(c_j)c_i - g(c_i)c_j\bigr) = 0$, and the vector in the brackets is not $0$.

Let $A$ be the span of the $a_i$ and $B$ that of the $b_i$, both of dimension $r$. As a map from $B^*$ to $A$, the table $M_g$ sends the $i$-th coordinate function of the basis $b_1, \dots, b_r$ to $g(c_i)a_i$. So it can be reversed, and $M_fM_g^{-1}$ sends $a_i$ to $\lambda_ia_i$.

The other sum gives the same tables. Since $M_g = \sum g(c_i^\prime)\,a_i^\prime \otimes b_i^\prime$ has the rank $r$, the $a_i^\prime$ are independent and span $A$ as well, the $b_i^\prime$ are independent and span $B$, and $g(c_i^\prime) \ne 0$. So the $a_i^\prime$ are eigenvectors of $M_fM_g^{-1}$ too. Its $r$ eigenvalues are different, and therefore each $a_i^\prime$ is a multiple of one $a_j$, a different one for each $i$. We order them so that $a_i^\prime = s_ia_i$. Then $\sum a_i \otimes (b_i \otimes c_i) = \sum a_i \otimes (s_i\,b_i^\prime \otimes c_i^\prime)$, and as the $a_i$ are independent, $b_i \otimes c_i = s_i\,b_i^\prime \otimes c_i^\prime$. So the terms are the same.
:::

For two groups and three tests the lists $a_i$ are (chance to pass, chance to fail). Two of them are independent if the chances are different. So *if the two groups differ in every one of the three tests, the results show them*: their sizes, and how good each of them is in each test. The sizes come out because the entries of $a_i \otimes b_i \otimes c_i$ have the sum $1$.

The proof is also a way to calculate. One needs an eigenvalue and no search.

:::try readoff
Among the $1000$ people of the table above look at those who passed a third test. Of these $170$ passed both of the others, $130$ only the first, $50$ only the second, and $100$ none. Find the two groups.
+++ A hint
Let $f$ count only those who passed the third test and $g$ count all. What is $\frac{f(c_i)}{g(c_i)}$?
+++ Another hint
Solve $\det(M_f - \lambda M_g) = 0$.
+++ Ours
For a group that passes the third test with the chance $c$ the quotient is $c$. So the eigenvalues are the chances of the two groups in the third test. With
$$M_f = \begin{pmatrix} 170 & 130\\ 50 & 100\end{pmatrix}, \qquad M_g = \begin{pmatrix} 250 & 250\\ 100 & 400\end{pmatrix}$$
the determinant of $M_f - \lambda M_g$ is $10500 - 67500\lambda + 75000\lambda^2 = 1500\,(50\lambda^2 - 45\lambda + 7)$. It is $0$ for $\lambda = \frac{45 \pm 25}{100}$, so for $0.7$ and $0.2$.

The table $M_f - 0.2\,M_g = \begin{pmatrix} 120 & 80\\ 30 & 20\end{pmatrix}$ contains only the first group, multiplied by $0.7 - 0.2 = 0.5$. So this group has the table $\begin{pmatrix} 240 & 160\\ 60 & 40\end{pmatrix}$: these are $500$ people, and $400$ of them pass the first test and $300$ the second. What remains of $M_g$ is $\begin{pmatrix} 10 & 90\\ 40 & 360\end{pmatrix}$, again $500$ people, with the chances $0.2$ and $0.1$.
:::

:::try blindtest
Suppose that the two groups are equally good in the third test. What goes wrong? Is a fourth test of any use, in which they differ?
+++ Ours
If $c_1 = c_2 = c$, the box is $(x_1\,a_1 \otimes b_1 + x_2\,a_2 \otimes b_2) \otimes c$. It says no more than the table of the first two tests, and that had infinitely many explanations. A fourth test in which they differ can take the place of the third, and then the groups are found.
:::

Richard Harshman published the theorem in 1970 and gave the credit for the proof to Robert Jennrich. Today one uses it to separate voices that several microphones have recorded together, and the substances in a mixture from the light that it gives back. Each time there must be three directions. Joseph Kruskal found in 1977 a more general condition, in which none of the three lists need be independent.

:::answer 1
Your second answer. **What does a bilinear map become when it is made linear?** What do sums of products with two factors not know that sums of products with three factors do know?
:::

:::found
- Two tests cannot show two hidden groups, and three can, if the groups differ in each of them
- A sum of products of three vectors knows its parts, if two of the lists are independent and the third has no multiples
- The hidden chances are eigenvalues
:::

# Strings
@ Can one calculate with loops of string?

Draw a linear map as a box with a string that goes in above and a string that comes out below. Two maps one after the other are two boxes on one string. Two maps side by side are two boxes on two strings, and what runs along two strings together is a vector in the place for two. A string without a box is the map that changes nothing.

Now bend a string. A string with both ends below, like a hoop, has no input and two outputs. So it is a fixed vector in $U \otimes U$. And a string with both ends above has two inputs and gives a number. For $U = K^n$ we take
$$\cap = e_1 \otimes e_1 + \dots + e_n \otimes e_n, \qquad \cup(x \otimes y) = x_1y_1 + \dots + x_ny_n .$$
The first is the pair of coins that always agree, without the factor $\frac1n$. The second asks two things whether they agree.

:::try straighten
A string comes from above, goes down, then up and then down again, like an S that lies on its side. Show that one may pull it straight: if one joins the one output of $\cap$ to the input $x$ by $\cup$, then $x$ comes out at the other end.
+++ Ours
We start with $x \otimes \cap = \sum_i x \otimes e_i \otimes e_i$ and apply $\cup$ to the first two factors. That gives $\sum_i x_i\,e_i = x$.
:::

It looks like a game. But read it as a story, from top to bottom. Someone has a vector $x$. Somewhere else a pair $\cap$ is made, and its two halves are sent to two places, one to the owner of $x$ and one far away. Then the owner asks whether $x$ and the own half agree. If the answer is yes, $x$ is at the far place, and nobody has carried it there.

:::try sendalong
Of course the answer may be something else. Let the owner ask another question, $\beta(x \otimes y) = \sum m_{ij}x_iy_j$. What is then at the far place? What must the friend there know and do, to get $x$?
+++ Ours
From $\sum_k x \otimes e_k \otimes e_k$ one gets $\sum_k \beta(x \otimes e_k)\,e_k = \sum_{i,k}m_{ik}x_i\,e_k = M^{\mathsf T}x$. If $M$ can be reversed, the friend applies the inverse of $M^{\mathsf T}$. For this the friend must be told which question was answered with yes.
:::

With states of atoms this can really be done. The owner asks [four questions at once](A:ana.quantum.teleportation), exactly one of them is answered with yes, and each time the friend has to apply another simple map. The state is not copied, for the owner has it no longer. And it does not travel faster than light, for the friend has to wait for the message. Charles Bennett and five others described it in 1993 and called it *teleportation*. In the picture it is a string that is pulled straight.

Now close the strings. If one leads the output of a map back to its input, a number is left, and it is [the trace](A:lin.bilinear.trace). In particular a closed loop without a box is the number $n$. What if several strings change places first?

:::piece loops
:::

*Press a crossing to exchange two neighbours.* All ends below are led back to the beginnings above. *How many loops do you get? How many can you get with four strings, and how do you get only one?*

:::law Each loop counts n
Let $\sigma$ be a permutation of $m$ strings, and let it act on $U \otimes \dots \otimes U$ with $m$ factors by exchanging them, where $U$ has the dimension $n$. Its trace is $n^{c(\sigma)}$. Here $c(\sigma)$ is the number of loops, which is the number of cycles of $\sigma$, and a string that stays at its place counts as one.
:::

:::try loopscount
Prove it.
+++ A hint
In the basis of the $e_{i_1} \otimes \dots \otimes e_{i_m}$ the map only exchanges basis vectors. Which of them stay where they are?
+++ Ours
A basis vector is a colouring of the $m$ strings with $n$ colours. The map permutes these vectors, so its trace is the number of those that stay fixed. A colouring is fixed if strings that follow each other in a cycle have the same colour. So one chooses a colour for each cycle, and there are $n^{c(\sigma)}$ ways.
:::

:::try allpermutations
Add up $n^{c(\sigma)}$ for all permutations $\sigma$ of $m$ strings. Calculate it for $m = 2$ and $m = 3$, and find the general rule.
+++ A hint
How do the permutations of $m + 1$ strings arise from those of $m$ strings?
+++ Ours
For $m = 2$ it is $n^2 + n$, and for $m = 3$ it is $n^3 + 3n^2 + 2n = n(n + 1)(n + 2)$.

A new string can stay alone, and that gives one more loop and the factor $n$. Or one cuts it into a loop that is there already, directly after one of the $m$ old strings, and the number of loops stays the same. In this way each permutation of $m + 1$ strings arises exactly once. So the sum is multiplied by $n + m$, and altogether it is $n(n + 1)(n + 2)\cdots(n + m - 1)$.
:::

If one divides by $m!$, this is $\binom{n + m - 1}m$, the number of ways to choose $m$ things of $n$ kinds when the order does not matter. That is no accident. The average of all permutations of the factors is a map $P$ with $P^2 = P$. So its trace is the dimension of its image, if one calculates with fractions or real numbers, and in the image live the tensors that do not notice an exchange.

And what about the tensors that change their sign at each exchange? There one has to give each permutation its sign, which is $(-1)^{m - c(\sigma)}$. Then the sum becomes $n(n - 1)(n - 2)\cdots(n - m + 1)$. One can read this as the same formula for the number $-n$, up to the sign $(-1)^m$. *A space with the sign rule behaves like a space of negative dimension.* Roger Penrose took this seriously. In 1971 he published a paper with the title "Applications of negative dimensional tensors". One of its applications is a surprise.

:::read R:dev.lin.tensors.maps.in-and-out | How does a linear map become a tensor?
There maps are made from a functional and a vector, and the trace is found without a basis.
:::

:::found
- A bent string can be pulled straight, and this is how a state is sent without being carried
- A closed loop is the dimension, and closed strings give $n$ to the number of loops
- The sum of $n^{c(\sigma)}$ over all permutations of $m$ strings is $n(n + 1)\cdots(n + m - 1)$
- With signs it is $n(n - 1)\cdots(n - m + 1)$, as if the dimension were $-n$
:::

# The number of a net
@ Can one count colourings without colouring?

Here is a net in which three lines meet at each corner. Colour the lines with three colours so that at each corner all three colours meet.

:::piece net
:::

*Press a line to change its colour.* In each finished corner a sign appears: $+$ if the colours $1, 2, 3$ follow each other against the clock, and $-$ if they follow each other with the clock. *Colour each of the nets and write down how many plus and minus signs you get.* *Do you see a rule? Which net is different?*

Penrose turns the net into a number. At each corner stands a box of $27$ numbers with three strings. It is $i$ if the colours on the strings are $1, 2, 3$ against the clock, and $-i$ if they are $1, 2, 3$ with the clock. It is $0$ if two colours are equal. Now all strings are joined as the net says: for each colouring of all lines one multiplies the numbers of the corners, and then one adds up over all colourings. Only the allowed colourings count. But they count with the factor $i$ to the power "plus signs minus minus signs", and some might cancel others.

:::law Penrose's number
For a net that is drawn in the plane without crossings, every allowed colouring counts $+1$. So the number of the net is the number of its allowed colourings.
:::

To prove it, watch two kinds of curves. Draw in red all lines with the colours $1$ and $3$, and in blue all lines with the colours $2$ and $3$. At each corner one red line comes in and one goes out, and the same holds for blue. So the red lines form closed curves that do not meet each other, and so do the blue lines. Red and blue run together along the lines of colour $3$. If one moves red a little to the side there, the two meet only where they cross.

:::try touchorcross
Look at a line of colour $3$ and its two ends. What signs do the ends have if red and blue cross there? What if they only touch, so that each goes back to the side from which it came? Finish the proof. (You may use that in the plane two closed curves cross each other an even number of times.)
+++ A hint
Draw the line level. At the left end let red come from above and blue from below.
+++ Another hint
What do the two ends of each line of colour $3$ contribute together?
+++ Ours
Let the line be level. At the left end red, with the colour $1$, comes from above and blue, with the colour $2$, from below. Against the clock one meets $3$ on the right, then $1$ above, then $2$ below. So the sign is $+$.

If the curves only touch, red goes up again at the right end and blue goes down. Against the clock one meets $1$ above, $3$ on the left, then $2$ below. The order is $1, 3, 2$, and the sign is $-$. Together the two ends give $i \cdot (-i) = 1$.

If they cross, red goes down and blue goes up. Then the right end has the sign $+$ as well, and together one gets $i \cdot i = -1$. If red came from below at the left end, all signs change, and the products stay the same.

Each corner is the end of exactly one line of colour $3$. So the colouring counts $(-1)^k$, where $k$ is the number of crossings of red curves with blue ones. In the plane $k$ is even.
:::

:::try evencrossings
Why do two closed curves in the plane cross each other an even number of times? Take curves that are made of finitely many straight pieces and meet only in crossings.
+++ A hint
Choose a direction that is parallel to no piece. From a point that is not on the first curve, go in this direction for ever, and count how often you meet the curve.
+++ Ours
Count the meetings with the first curve on the way from $x$ in the chosen direction. If the way goes through a corner of the curve, it counts only if the curve goes there from one side of the way to the other. Whether this number is even or odd does not change while $x$ moves without meeting the curve: if the way slides over a corner, two meetings appear or disappear together, or one is exchanged for another. It changes when $x$ crosses the curve. So the first curve divides the other points of the plane into two sorts, and who crosses it goes from one sort to the other. The second curve ends where it began, in the same sort. So it crosses the first an even number of times.
:::

Now comes the real use. The number of the net was made from products and sums, and so one may calculate it in any order, and need not think of colours at all.

:::try sideorcross
Cut out one line with its two corners. Four strings are left open, two on the left and two on the right. Let the colours be $a$ above left, $b$ below left, $c$ below right, $d$ above right. Show that the cut out part is $1$ for $a = d$, $b = c$, minus $1$ for $a = c$, $b = d$, where both hold together it is $0$, and everywhere else it is $0$ too.
+++ Ours
The line in the middle has a colour $k$. The left corner is $0$ if $k, a, b$ are not three different colours, and the right one if $k, c, d$ are not. So only $a \ne b$ matters, $k$ is then the third colour, and $\{c, d\} = \{a, b\}$.

At the left corner one meets against the clock $k, a, b$, and at the right corner $k, c, d$. If $a = d$ and $b = c$, the right order is $k, b, a$. The two signs are opposite, and the product is $i \cdot (-i) = 1$. If $a = c$ and $b = d$, the signs are equal, and the product is $-1$. If $a = b = c = d$, both conditions hold, and $1 - 1 = 0$ is right as well.
:::

In strings this says: *a line with its two corners is two strings that run side by side, minus two strings that cross.* One can use it for one line after the other. If one takes lines so that each corner belongs to exactly one of them, no corner is left. Only loops remain, and a loop is $3$.

:::law Count loops and not colours
Choose lines of the net so that each corner is an end of exactly one of them. Replace each of them, in all possible ways, by two strings side by side or by two crossing strings. If $j$ crossings were taken and $l$ loops arise, write down $(-1)^j\,3^l$. The sum of all these numbers is the number of the net.
:::

:::try tetrahedron
Do this for the net of the tetrahedron, a triangle with a point in the middle that is joined to the three corners. Then do it for the net with six corners in which each of three houses is joined to each of three wells. It can be drawn as a hexagon whose opposite corners are joined. What do you find, and how many colourings has it really?
+++ A hint
In the tetrahedron take two lines without a common corner. In the other net take the three long lines through the hexagon.
+++ Ours
For the tetrahedron there are four cases. Two strings side by side at both places give one loop, one crossing gives one loop in both cases, and two crossings give two loops. The sum is $3 - 3 - 3 + 9 = 6$. And indeed there are six colourings: the lines at one corner get the three colours in any order, and then everything is fixed.

For houses and wells each of the three long lines can be replaced in two ways. The eight cases give $9 - 3 - 3 + 9 - 3 + 9 + 9 - 27 = 0$. But there are $12$ colourings. To colour the nine lines means to divide them into three ways of giving each house its own well. For the first colour there are $6$ ways, and for the second there are then $2$. So six colourings count $+1$ and six count $-1$. This net cannot be drawn in the plane without crossings, or else its number would be $12$.
:::

:::try fourcolours
What has this to do with maps? Let a net be drawn in the plane without crossings, so that every line has two different countries at its sides. Show: the lines can be coloured with three colours as above if and only if the countries can be coloured with four colours so that neighbours are different.
+++ A hint
Take as the four colours of the countries the pairs $(0,0), (0,1), (1,0), (1,1)$, and add them modulo $2$.
+++ Another hint
For the other direction use the red and the blue curves. Each of them divides the plane into two sorts of places.
+++ Ours
If the countries are coloured, give each line the sum of the colours of the two countries at its sides, modulo $2$. This is never $(0,0)$, since they are different. So there are three colours for lines. At a corner three countries with the colours $x, y, z$ meet, and the three lines have $x + y$, $y + z$ and $z + x$. Their sum is $0$, and none of them is $0$. Then no two are equal, or the third would be $0$.

If the lines are coloured, all red curves together divide the places into two sorts, so that one changes the sort whenever one crosses a red line. All blue curves do the same. Give a country the colour $(0$ or $1$ for red, $0$ or $1$ for blue$)$. Neighbours have at least one red or blue line between them, and they are different.
:::

Peter Guthrie Tait found this in 1880. So the theorem that [four colours are enough](https://en.wikipedia.org/wiki/Four_color_theorem) for every map says: for a net in the plane in which no single line holds two parts together, the sum of $(-1)^j\,3^l$ is never $0$. Here stands a question about maps, and in the formula there are only loops and signs. The theorem was proved in 1976 by Kenneth Appel and Wolfgang Haken with much help from a computer. No proof is known that reads it off the formula.

:::answer 2
Your third answer. **What does a bilinear map become when it is made linear?** You have joined boxes by strings and calculated in different orders. Why is the result always the same?
:::

:::found
- A box at each corner makes a number out of a net
- In the plane this number is the number of colourings of the lines with three colours
- It can be calculated from loops and signs alone
- Lines with three colours are the same as countries with four
:::

# Five letters
@ How much can one say without any danger of a mistake?

A weak signal carries one of five letters, $0, 1, 2, 3, 4$. They are arranged in a ring, and a letter can be mistaken for its neighbour: $0$ for $1$ or for $4$, and so on. You want to send messages that are never misunderstood. With one letter you can have two messages, for example $0$ and $2$. Among three letters of the ring there are always two neighbours.

Now you may send two letters one after the other. Two words are safe from each other if at one of the two places there are letters that cannot be mistaken. With $0$ and $2$ alone you get four words, $00, 02, 20, 22$.

:::piece letters
:::

*Each field is a word of two letters. Press fields to choose words.* Words that could be mistaken for each other are marked. The board is joined to itself at the edges. *Can you find more than four?*

:::try fivewords
Find five safe words with two letters. Then show that there are never six.
+++ A hint
For five: go one step to the side and two steps up, again and again.
+++ Another hint
For the second part look at all words whose first letter is $0$ or $1$.
+++ Ours
$00, 12, 24, 31, 43$ are safe. If the first letters of two of them are neighbours, the second letters are two apart, and two letters that are two apart cannot be mistaken.

Take the chosen words whose first letter is $k$ or $k + 1$. Their first letters do not help, so their second letters must be different and no neighbours. So there are at most two. This holds for each of the five $k$, and each word is counted for two $k$. So twice the number of words is at most $10$.
:::

So two letters together are worth more than twice one letter: $5 > 2 \cdot 2$. If one sends many letters, one can use these pairs again and again, and with $2k$ letters one has $5^k$ safe words. That is $\sqrt5 = 2.236\ldots$ for each letter in place of $2$. Claude Shannon asked in 1956 how far one can get if the words may be as long as one likes. He found the number for every way in which four or fewer letters can be mistaken, and with five letters for every way except this one. For the ring of five he knew only that it lies between $\sqrt5$ and $\frac52$.

:::try upperhalf
Show that for words with $k$ letters there are at most $\bigl(\frac52\bigr)^k$ safe words. And what is the right number for a ring with six letters?
+++ A hint
Use the argument with first letters $k$ and $k + 1$ again, and go from words of one length to words of the next.
+++ Ours
Let $N_k$ be the largest number for words with $k$ letters. Among safe words of length $k$ take those whose first letter is $j$ or $j + 1$. The rests of these words must be safe from each other, so there are at most $N_{k-1}$. Each word is counted twice, so $2N_k \le 5N_{k-1}$, and $N_1 = 2 \le \frac52$.

For six letters the same argument gives $2N_k \le 6N_{k-1}$, so $N_k \le 3^k$. And words that use only the letters $0, 2, 4$ are all safe. So there it is exactly $3$ for each letter, and long words do not help.
:::

For more than twenty years nobody could decide the case of five letters. In 1979 László Lovász published a proof that is short and uses an umbrella.

:::piece umbrella
:::

*Open the umbrella.* It has five equal ribs, one for each letter, and neighbours on the umbrella are letters that can be mistaken. *How far must it be opened so that ribs that are not neighbours are perpendicular?*

:::try handle
Let the handle be the unit vector $c$, and let the ribs $u_0, \dots, u_4$ be unit vectors that stand evenly around it, each turned by $72°$ against the one before. Let $u_i \cdot u_{i+2} = 0$. Show that $(c \cdot u_i)^2 = \frac1{\sqrt5}$.
+++ A hint
If $\alpha$ is the angle between a rib and the handle, the ribs are $(\sin\alpha\cos 72°k,\; \sin\alpha\sin 72°k,\; \cos\alpha)$.
+++ Ours
$u_0 \cdot u_2 = \sin^2\alpha\cos 144° + \cos^2\alpha$. With $t = \cos^2\alpha$ this is $0$ for $t = -(1 - t)\cos 144°$, so $t = \frac s{1 + s}$ with $s = -\cos 144° = \cos 36° = \frac{1 + \sqrt5}4$. Then $t = \frac{1 + \sqrt5}{5 + \sqrt5} = \frac{1 + \sqrt5}{\sqrt5\,(\sqrt5 + 1)} = \frac1{\sqrt5}$.
:::

Each letter has become a vector, and letters that cannot be mistaken are perpendicular. What is a word? It is a product: the word $w = w_1w_2\dots w_k$ becomes $u_{w_1} \otimes u_{w_2} \otimes \dots \otimes u_{w_k}$. Here one uses that lengths and angles pass to the place for two in the simplest possible way:
$$(u \otimes v) \cdot (u^\prime \otimes v^\prime) = \sum_{i,j}u_iv_ju_i^\prime v_j^\prime = (u \cdot u^\prime)(v \cdot v^\prime) .$$

:::law The umbrella
Among words with $k$ letters from the ring of five there are at most $\sqrt5^{\,k}$ that are safe from each other.
:::

:::try umbrellaproof
Prove it.
+++ A hint
When are the vectors of two words perpendicular? And what does one know about the dot products of a unit vector with several unit vectors that are perpendicular to each other?
+++ Another hint
Take the handle $c \otimes c \otimes \dots \otimes c$.
+++ Ours
If two words are safe from each other, at one place they have letters that are not neighbours and not equal. There the dot product is $0$, and so the product of all dot products is $0$. So the vectors of safe words are perpendicular to each other, and they are unit vectors.

If $x_1, \dots, x_N$ are such vectors and $y$ is any unit vector, then $(y \cdot x_1)^2 + \dots + (y \cdot x_N)^2 \le 1$. For $y - \sum(y \cdot x_j)x_j$ has the square length $1 - \sum(y \cdot x_j)^2$, and this is not negative. Let $y = c \otimes \dots \otimes c$. For a word $w$ the square of the dot product is
$$(c \cdot u_{w_1})^2\cdots(c \cdot u_{w_k})^2 = \Bigl(\frac1{\sqrt5}\Bigr)^k .$$
So $N\,\bigl(\frac1{\sqrt5}\bigr)^k \le 1$.
:::

Together with the five words this is the answer: $\sqrt5$ for each letter, and no more. A question about counting words has an irrational answer, and the proof lives in a space of $3^k$ dimensions. It does not matter how large this space is, because one only has to know what happens to one letter.

:::found
- With five letters in a ring, two letters together allow five safe words and not only four
- Lengths and angles of products are products
- An umbrella whose ribs two apart are perpendicular shows that $\sqrt5$ for each letter cannot be passed
:::

# One digit at a time
@ Why does a picture contain itself?

Write down Pascal's triangle, where each number is the sum of two numbers above it, and mark the odd numbers. Then mark in the same way the numbers that cannot be divided by $3$.

:::piece pascal
:::

*Move the number of rows.* *How many marked fields are there after $2, 4, 8, 16$ rows? What is the rule?*

The picture with $16$ rows consists of three copies of the one with $8$ rows, and of a field with nothing. That one consists of three copies of a still smaller one. This is exactly what the sign $\otimes$ does with tables. If $A$ and $B$ are tables, one gets the table of $A \otimes B$ when one replaces each number $a$ in $A$ by the whole table $a\,B$. Its rows are numbered by pairs, a row of $A$ and a row of $B$, just as two digits make a number. In this numbering it does to products [what it should](A:lin.bilinear.maps): $(A \otimes B)(u \otimes v) = Au \otimes Bv$.

:::law Pascal's triangle by digits
Let $p$ be a prime number, and let $P$ be the table of the $\binom rc$ with $r, c = 0, \dots, p - 1$. The table of the $\binom rc$ with $r, c = 0, \dots, p^k - 1$ is $P \otimes P \otimes \dots \otimes P$ modulo $p$, with $k$ factors.
:::

:::try bydigits
What does the law say about a single number $\binom rc$, if $r$ and $c$ are written with digits in the base $p$? Prove it.
+++ A hint
Calculate $(1 + x)^p$ modulo $p$.
+++ Another hint
Write $r = r_0 + p\,r^\prime$ with $0 \le r_0 < p$ and look at $(1 + x)^r$.
+++ Ours
If $r$ has the digits $r_{k-1}, \dots, r_0$ and $c$ the digits $c_{k-1}, \dots, c_0$, the law says that $\binom rc$ leaves the same remainder on division by $p$ as $\binom{r_{k-1}}{c_{k-1}}\cdots\binom{r_0}{c_0}$.

For $0 < j < p$ the number $\binom pj = \frac{p(p - 1)\cdots(p - j + 1)}{j!}$ is divisible by $p$, since $p$ does not divide $j!$. So $(1 + x)^p = 1 + x^p$ modulo $p$. With $r = r_0 + p\,r^\prime$ we get
$$\begin{aligned} (1 + x)^r &= (1 + x)^{r_0}\bigl((1 + x)^p\bigr)^{r^\prime}\\ &= (1 + x)^{r_0}(1 + x^p)^{r^\prime} . \end{aligned}$$
Write $c = c_0 + p\,c^\prime$ with $0 \le c_0 < p$. In the first factor only powers $x^j$ with $j < p$ occur, and in the second only powers of $x^p$. So $x^c$ arises in one way only, and $\binom rc = \binom{r_0}{c_0}\binom{r^\prime}{c^\prime}$ modulo $p$. Now go on with $r^\prime$ and $c^\prime$.
:::

Édouard Lucas found the [rule for single numbers](A:nt.modular.lucas) in 1878. In the form with tables one sees more, because much of what one knows about the small table passes to the large one.

:::try oddnumbers
How many odd numbers are there in the first $2^k$ rows of Pascal's triangle? What part of all its numbers is that, if $k$ is large? Do the same for the numbers that are not divisible by a prime $p$, in the first $p^k$ rows.
+++ Ours
The small table for $p = 2$ has $3$ odd numbers. An entry of $P \otimes \dots \otimes P$ is a product of $k$ entries, and it is odd if all of them are. So there are $3^k$. The first $2^k$ rows contain $\frac{2^k(2^k + 1)}2$ numbers. The part of the odd ones is less than $2 \cdot \bigl(\frac34\bigr)^k$ and comes as near to $0$ as one likes.

For a prime $p$ the first $p$ rows of the triangle have $\frac{p(p + 1)}2$ numbers, and none of them is divisible by $p$: such a number $\binom rc$ divides $r!$ with $r < p$. So there are $\bigl(\frac{p(p+1)}2\bigr)^k$ among $\frac{p^k(p^k + 1)}2$ numbers, and the part is less than $2\bigl(\frac{p + 1}{2p}\bigr)^k$. So for every prime nearly all numbers of the triangle are divisible by it.
:::

## A million dishes

A cook has $20$ spices. For each of the $2^{20} = 1{,}048{,}576$ choices $T$ of spices somebody has written down how many guests like exactly this mixture. Let this number be $f(T)$. For each choice $S$ of spices in the cupboard the cook wants to know how many guests find their mixture, which may use only spices from $S$. So one has to add up $f(T)$ over all $T$ that are contained in $S$, and this for each of the million $S$.

:::try dishes
How many numbers does one have to add up altogether, if one does it for each $S$ by itself? Find a way that needs only about ten million additions.
+++ A hint
For one single spice the table is $Z = \begin{pmatrix} 1 & 0\\ 1 & 1\end{pmatrix}$. What is it for twenty?
+++ Another hint
$Z \otimes Z = (Z \otimes 1)(1 \otimes Z)$.
+++ Ours
For each spice there are three possibilities: in $T$ and in $S$, only in $S$, or in neither. So there are $3^{20} = 3{,}486{,}784{,}401$ pairs of a choice $S$ and a choice $T$ in it, and that many numbers have to be added up.

A choice of spices is a list of twenty digits $0$ or $1$, and the table for the task is $Z \otimes \dots \otimes Z$ with twenty factors: its entry for $S$ and $T$ is $1$ if $T$ is contained in $S$, and otherwise $0$. This table is a product of twenty tables, each of which works on one digit only and leaves the others alone. So one goes through the list for the first spice and adds to each number with this spice the number for the same choice without it. Those are $2^{19}$ additions. Then one does the same for the second spice, and so on. Altogether there are $20 \cdot 2^{19} = 10{,}485{,}760$ additions.
:::

*A product of maps can be done one factor at a time.* The fast Fourier transform, which takes sounds and pictures apart into waves, rests on a similar thought.

:::try backagain
The cook has lost the first list and has only the sums $g(S)$. Find $f(S)$ from them. What does this say about Pascal's triangle modulo $2$?
+++ A hint
How does one undo $Z$?
+++ Ours
The inverse of $Z$ is $\begin{pmatrix} 1 & 0\\ -1 & 1\end{pmatrix}$, and the inverse of $Z \otimes \dots \otimes Z$ is the product of the inverses. Its entry for $S$ and $T$ is $0$ if $T$ is not contained in $S$, and otherwise it is $(-1)^{|S| - |T|}$, where $|S|$ is the number of spices in $S$. So
$$f(S) = \sum_{T \subseteq S}(-1)^{|S| - |T|}\,g(T) .$$
This is the rule of inclusion and exclusion. Nobody had to think about what is counted twice.

Modulo $2$ we have $-1 = 1$, and so $Z$ is its own inverse. But $Z$ is also the small Pascal table for $p = 2$. So *the table of Pascal's triangle with $2^k$ rows, multiplied by itself, is the table that changes nothing, modulo $2$.*
:::

:::read R:dev.grp.actions.lucas-congruence.rings-of-beads | What do rings of beads know about prime numbers?
There the rule for single numbers comes from rings of beads.
:::

:::read R:dev.fld.symmetry.tensor.one-coordinate-each | What does an extension look like from inside itself?
There two people have each chosen a root of an equation in secret, and the place for two keeps all the cases.
:::

:::read R:dev.lin.tensors.rings.cube-and-tetrahedron | What changes over a ring?
There lengths and angles have a place for two, and one sees that a cube cannot be cut into a regular tetrahedron.
:::

:::found
- Pascal's triangle modulo a prime is a product of small tables, one for each digit
- Nearly all numbers of the triangle are divisible by any given prime
- A product of maps can be done one factor at a time, and this turns three billion additions into ten million
- To undo a product of maps, undo each factor
:::

# Your turn
@ What does a bilinear map become when it is made linear?

*A map that is linear in each of two things becomes linear in one thing, their product.* The price is that there are more things than products. We have seen what lives among them: coins that agree, hidden groups, nets, and words.

## Four problems

:::try clocks
**Two clocks.** One clock has $m$ hours, and another has $n$. A rule gives to each hour $x$ of the first and each hour $y$ of the second a place $f(x, y)$ on a clock with $k$ hours, and it is additive in $x$ and additive in $y$. How many such rules are there?
+++ A hint
The rule is known if one knows $f(1, 1)$.
+++ Ours
$f(x, y) = xy\,f(1, 1)$. Let $z = f(1, 1)$. Since $m$ hours on the first clock are $0$, we need $mz = 0$, and in the same way $nz = 0$. These two together say $gz = 0$, where $g$ is the greatest common divisor of $m$ and $n$, because $g = rm + sn$ with whole numbers $r$ and $s$. If $gz = 0$, the rule $f(x, y) = xyz$ makes sense and is additive in both. On a clock with $k$ hours there are $\gcd(g, k)$ places $z$ with $gz = 0$. So there are $\gcd(m, n, k)$ rules.

Two clocks together are like one clock with $\gcd(m, n)$ hours. If $m$ and $n$ have no common divisor, there is only the rule $0$.
:::

:::try hundred
**A bad constant.** Somebody can show for real vectors only that $|u \cdot v| \le 100\,|u|\,|v|$, but this in all dimensions. Prove $|u \cdot v| \le |u|\,|v|$ from it.
+++ A hint
Use the statement for the vectors $u \otimes u$ and $v \otimes v$.
+++ Ours
For $U = u \otimes \dots \otimes u$ with $k$ factors and $V = v \otimes \dots \otimes v$ we have $U \cdot V = (u \cdot v)^k$ and $|U| = |u|^k$, $|V| = |v|^k$. So $|u \cdot v|^k \le 100\,|u|^k\,|v|^k$, and $|u \cdot v| \le 100^{1/k}\,|u|\,|v|$ for every $k$. And $100^{1/k}$ comes as near to $1$ as one likes.
:::

:::try cubes
**A book of cubes.** Before there were machines one multiplied with printed tables of squares, since $4xy = (x + y)^2 - (x - y)^2$. Find a formula for the product of three numbers that needs only a table of cubes. And for $m$ numbers and a table of $m$-th powers?
+++ A hint
In $(x + y + z)^3$ the product $xyz$ has the factor $6$. Change signs so that everything else disappears.
+++ Ours
$$24\,xyz = (x + y + z)^3 - (x + y - z)^3 - (x - y + z)^3 - (-x + y + z)^3 .$$
In general take the sum of $s_1s_2\cdots s_m\,(s_1x_1 + \dots + s_mx_m)^m$ over all choices of signs $s_i = \pm1$. If one multiplies out the power, each term is a product of $m$ letters. If a letter $x_i$ is missing in it, the two choices for $s_i$ cancel each other. So only $x_1x_2\cdots x_m$ remains, with $m!$ from the power and $s_1^2\cdots s_m^2 = 1$ from the signs. The sum is $2^m\,m!\,x_1x_2\cdots x_m$.

So the products of equal vectors $u \otimes \dots \otimes u$ already contain all that does not notice an exchange of factors: over the real numbers every such tensor is a sum of multiples of them.
:::

:::try sevenletters
**Seven letters.** Now the ring has seven letters. Show that there are at most ten safe words with two letters, and find ten.
+++ A hint
How many safe words are there with one letter? Count as for five letters.
+++ Another hint
The board above can also have seven letters.
+++ Ours
With one letter there are at most three, since among four letters of the ring there are two neighbours. So among the safe words whose first letter is $k$ or $k + 1$ there are at most three. Each word is counted for two of the seven $k$. So twice the number is at most $21$, and the number is at most $10$.

Ten safe words are $00, 02, 14, 20, 22, 34, 41, 46, 53, 65$. To check it, one only has to look at pairs whose first letters are equal or neighbours.
:::

## Still open

**What is the number for seven letters?** With ten words of two letters one gets $\sqrt{10} = 3.162\ldots$ for each letter. Lovász' method shows that one cannot pass $3.3177$. In 2018 Sven Polak and Alexander Schrijver found $367$ safe words with five letters, which gives $3.2578$. In July 2026 Nathaniel Itty, Christopher Rosin, Chase Carstensen and Daniel Reichman [published](https://arxiv.org/abs/2607.21517) $134{,}753$ safe words with ten letters, and that is slightly more, $3.2580$. Longer words gave a little more. In the same month Pjotr Buys, Polak and Jeroen Zuiddam [found](https://arxiv.org/abs/2607.29681) enough safe words with $200$ letters for $3.258805$, and in August Ravi Tandon [reported](https://arxiv.org/abs/2608.30273) $3.258832$ with $500$ letters. A [plan](https://arxiv.org/abs/2612.33533) of December 2026 aims at $3.258852$, but one estimate in it is still to be proved. The true number lies somewhere between these numbers and $3.3177$. Nobody knows whether it is reached by words of some length, and nobody knows whether there is a method that finds such a number for every net of letters.

:::answer 3
**What does a bilinear map become when it is made linear?** Answer for the last time. Say what the place for two contains, and what it is good for.
:::

:::ours
**Our answer.** It becomes a linear map of one thing in place of two. This thing lives in a new space, which has as many dimensions as there are pairs of basis vectors. The products of two vectors span this space, and they do not fill it.

What a single product forgets is only how a factor was shared between the two sides. What the space has in addition are sums of products, and in them the two sides can be connected although each side alone looks ordinary. Such a connection can be used to send something, but not to copy it.

It is good for three things. One can use what is known about linear maps, as with the eigenvalues that showed the hidden groups. One can join many such things by strings and calculate in any order, as with the nets. And one can go from one letter to words of any length and from one digit to numbers of any size, because lengths, angles, traces and inverses of products are products.
:::

:::found
- Coins that agree although neither of them shows anything special
- A reason why one toss cannot be made into two
- Hidden groups that three tests can show and two cannot
- Loops of string that count, and the number of a net
- Five letters, an umbrella and $\sqrt5$
- Pascal's triangle as a product of small tables
:::
