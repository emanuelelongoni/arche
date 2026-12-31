---
id: dev.lin.positive.links.thousand-pages
title: How can links decide which page comes first?
status: draft
commission: the reading "how-links-rank" of the inquiry "positive-matrices" in docs/proposals/levels (issue 3234)
mathematics: dev.lin.positive.links.thousand-pages/mathematics.yaml
raised: 2026-12-30
mathematics-changed: yes
assumes: [dev.lin.positive.zeros.three-year-beetles]
---

Many pages contain the words that you are looking for. Which one should come first? A link from one page to another is a kind of recommendation. So one could count the links to each page.

But then anybody can write a thousand pages in one evening that all point to their own shop. So it should matter for a link *how important the page is from which it comes*. But how important a page is, that is just what we want to find out.

*How can one begin?*

:::write guess line | Write your guess
Is this a circle that leads nowhere? And what will the thousand pages gain in the end?
:::

## A sentence as an equation

Give each page $i$ a weight $r_i \ge 0$, and let all weights have the sum $1$. A page passes on its weight to the pages that it links to, in equal parts. A page without links passes it on to all pages of the net, in equal parts. *The weight of a page should be the sum of what it receives.* So of two pages with equally many links the more important one gives more to each page that it links to.

[Take three pages.][^net] A links to B and C, B links to C, and C links to A.

[^net]: ![net]
  Three pages and their links. Each page passes on its weight in equal parts.

:::pause
Write down the three equations and solve them.
+++
$r_A = r_C$, $r_B = \frac12r_A$ and $r_C = \frac12r_A + r_B$. The third one follows from the first two. So $r = \left(\frac25, \frac15, \frac25\right)$. *The circle was no problem. It was a system of linear equations.*
:::

Now let $p_{ij}$ be the part of its weight that the page $i$ gives to the page $j$. Then the equations say $r = rP$. *The weights are a row with the eigenvalue $1$.* The sum of each row of $P$ is $1$, because each page gives away everything.

:::atom lin.positive.markov | Stochastic matrices and stationary distributions
Take finitely many pages, at least one. A square matrix $P$ with one row and one column for each page is called *stochastic* if it has no negative entry and all rows have the sum $1$. A row $r$ without negative entries and with the sum $1$ is a *distribution*. It is *stationary* if $rP = r$.
:::

There is a picture for this. Imagine very many readers. In each step every reader follows one of the links on their page, each with the same chance. On a page without links they open any page of the net, each with the same chance. If $r$ says which shares of the readers are on the pages, then $rP$ says which shares we expect after one step. So the weights are chances that stay the same, although every reader moves on.

And with this picture there is a way to calculate them: *let the readers walk and wait.*

::drills equation

## Three ways to fail

Whoever has read [how many zeros growth can bear](/read/dev.lin.positive.zeros.three-year-beetles) will be careful. The matrix $P$ is full of zeros.

::live lin-positive/own-net

:::pause
Try "two groups", "a trap" and "a round", with $100$ percent of the readers following links. Change the page where they begin, too. What goes wrong in each case?
+++
- *Two groups* without a link between them: each one keeps the readers that it has. There are many stationary distributions, and where the readers end depends on where they begin. If they begin at D, they do not even settle.
- *A trap*: some pages link only to each other. Whoever comes there never comes back. If one can fall into it from every page, [its share of the readers tends to $1$][^trap], however unimportant its pages are. Inside the trap the readers may still go to and fro.
- *A round*: the readers go round and round and are never spread.
:::

So this is false: "For every finite net the readers settle down in the end." [The smallest example](/atom/lin.positive.false-convergence.witness) has two pages that link to each other.

[^trap]: If every page belongs to the trap, there is nothing to show. Otherwise choose from each page outside of the trap a way into it. Let $L$ be the length of the longest of these ways and $p > 0$ the least chance that a reader follows the chosen way. A reader outside gets into the trap within $L$ steps with a chance of at least $p$, and never comes out. So the chance to be outside after $jL$ steps is at most $(1 - p)^j$. (Shares are here the shares that we expect.)

If for some $k$ one can come from every page to every page in exactly $k$ steps, everything is fine.

:::atom lin.positive.convergence | Convergence to the stationary distribution
Let $P$ be stochastic, and let some power of $P$ have only positive entries. Then there is exactly one stationary distribution $r$, and $\mu P^k$ tends to $r$ for every distribution $\mu$.
:::

But a net need not be like this. The round is not, and nobody can force people to write links.

## Readers who get bored

The way out is to take the readers seriously. Nobody follows links for ever. *In each step a reader goes on as before only with the chance $c < 1$. With the chance $1 - c$ they leave and open any page of the net.* If there are $n$ pages, the crowd $r$ becomes
$$F(r) = c\,rP + (1 - c)\left(\tfrac1n, \ldots, \tfrac1n\right) .$$

Now every page can be reached from every page in one step. All entries of the new matrix are at least $\frac{1 - c}n$, so they are positive, and everything that we know about such matrices holds. But here we can do much better. We compare two crowds $r$ and $s$, and we measure their difference by $\|r - s\| = \sum_i|r_i - s_i|$.

:::pause
How large is $\|F(r) - F(s)\|$, compared with $\|r - s\|$?
+++
The part $(1 - c)\left(\frac1n, \ldots\right)$ is the same for both, so it cancels: $F(r) - F(s) = c\,(r - s)P$. And $P$ never makes such a sum larger: the difference $r_i - s_i$ is only divided up among the pages, in the parts $(r_i - s_i)p_{ij}$, where $j = i$ is possible. The absolute values of these parts have the sum $|r_i - s_i|$, and where they arrive, parts with different signs may cancel. So $\|F(r) - F(s)\| \le c\,\|r - s\|$.
:::

:::atom lin.positive.damped | Ranking with restarts
Let $0 \le c < 1$. There is exactly one distribution $r$ with $F(r) = r$. For every distribution $\mu$ and every $k$
$$\|F^k(\mu) - r\| \le 2c^k .$$
:::

*In each step the distance of two guesses becomes at most $c$ times what it was.* This is a [contraction](/read/dev.ana.contract.banach.repeating-a-step), and one sees it in two lines.

With $c = 0.85$ the bound promises an error below one millionth after $90$ steps, because $2 \cdot 0.85^{90} < 10^{-6}$. For $89$ steps it does not promise it yet.

:::pause
And for a net with a billion pages?
+++
Also $90$. *The number of pages does not occur in the bound.* One may think that one has to solve a system with a billion unknowns. But one only has to do the full step $90$ times: pass on the part $c$ of each weight along the links, spread this part evenly if the page has no links, and add $\frac{1 - c}n$ to every page. And most pages have only a few links.
:::

Sergey Brin and Lawrence Page published this ranking in 1998 under the name PageRank, and they usually took $c = 0.85$.

::drills bored

## Journeys

Put the equation $r = c\,rP + (1 - c)\nu$ into itself again and again, where $\nu = \left(\frac1n, \ldots, \frac1n\right)$. After $m$ times $r$ still occurs in the term $c^mrP^m$. Its entries have the sum $c^m$, and this tends to $0$. So
$$r = (1 - c)\left(\nu + c\,\nu P + c^2\nu P^2 + \cdots\right) .$$

:::pause
A reader opens any page and follows links until they get bored. What is the chance that this journey has exactly $k$ steps? What does the formula say?
+++
The chance is $c^k(1 - c)$: $k$ times go on, then stop. Think of the walk as drawn in advance, and of the moment of stopping as chosen independently of it. After $k$ steps the walk is on the page $i$ with the chance $(\nu P^k)_i$. So the journey has exactly $k$ steps and ends on $i$ with the chance $c^k(1 - c)(\nu P^k)_i$, and *$r_i$ is the chance that a journey ends on the page $i$.*
:::

A journey has a step number $j$ with the chance $c^j$. So on average it has $c + c^2 + c^3 + \cdots = \frac c{1 - c}$ steps. For $c = 0.85$ this is less than $6$. So the ranking of the whole net is made of walks that are short on average, though a walk may have any length. (About $38$ percent of them have six steps or more.)

This also shows what $c$ does. If $c$ is small, journeys are short, and the weights differ little: as $r_i = c\,(rP)_i + \frac{1 - c}n$, two of them differ by at most $c$. If $c$ is near $1$, long journeys count more. But then the traps become dangerous again, and the bound $2c^k$ falls slowly.

## What do the thousand pages gain?

Now to the shop. Let $S$ be its page together with the thousand new ones. They may link to each other as they like. Suppose that *none of the links of other pages leads to them*, and that every other page has at least one link. (Otherwise some readers would come from pages without links, because there they open any page.)

:::pause
Let $r(S)$ be the weight of all of $S$. Where do the readers in $S$ come from? Find a bound.
+++
The part $c$ of the readers goes on by $P$. Every page outside of $S$ has a link, and none of these leads into $S$. So whoever comes to a page of $S$ in this way was in $S$ before, and these are at most $c\,r(S)$. The others open any page, and the part $\frac{|S|}n$ of them opens one of $S$. So $r(S) \le c\,r(S) + (1 - c)\frac{|S|}n$, and
$$r(S) \le \frac{|S|}n .$$
:::

:::figure group
A shop with its new pages. Weight comes in only through readers who are bored. The links inside only move it to and fro. (Bored readers open the shop itself, too. This arrow is not drawn.)
:::

*However cunningly the pages link to each other, together they get at most the share that they have among all pages.* Links inside a group only move the weight about. So one can collect a part of it on one page, but one cannot lift the group above its bound.

Is this enough? If $c > 0$ and the thousand pages link to the shop, they send it some of their weight, because each of them gets some readers by chance. (Whether the shop has more than before it wrote them also depends on how much larger the net has become.) In a net of a billion pages the shop and its new pages have together at most $1001$ billionths, about a millionth. To take this away as well, change the readers who are bored: let them not open any page, but only *pages that one trusts*. The theorem holds with any distribution $\nu$ in place of $\left(\frac1n, \ldots\right)$, and in the same way as before one gets $r(S) \le \nu(S)$. If no page of $S$ is trusted, neither the shop nor one of the new pages, all of $S$ gets nothing.

::drills gain

:::write whole-proof proof | One ranking, quickly found
Let $P$ be a stochastic matrix, $\nu$ a distribution, $0 \le c < 1$ and $F(r) = c\,rP + (1 - c)\nu$. Prove without looking back that $\|F(r) - F(s)\| \le c\|r - s\|$ for all distributions, and that there cannot be two different distributions with $F(r) = r$.
+++ hint
What is $\sum_j\bigl|\sum_i z_ip_{ij}\bigr|$ at most?
+++
Let $z = r - s$. The part $(1 - c)\nu$ cancels, so $F(r) - F(s) = c\,zP$. And
$$\|zP\| = \sum_j\Bigl|\sum_i z_ip_{ij}\Bigr| \le \sum_j\sum_i|z_i|\,p_{ij} .$$
Sum over $j$ first. This gives
$$\sum_i|z_i|\sum_jp_{ij} = \sum_i|z_i| = \|z\| ,$$
because each row of $P$ has the sum $1$. This is the first claim.

If $F(r) = r$ and $F(s) = s$, then $\|r - s\| = \|F(r) - F(s)\| \le c\|r - s\|$. As $c < 1$, this is only possible for $\|r - s\| = 0$.
:::

:::recall guess
The circle leads somewhere. "Important is what important pages point to" is an equation $r = rP$. It can have many solutions, and repeating need not come to rest. With readers who sometimes leave, the equation is $r = c\,rP + (1 - c)\nu$. It has one solution, and one finds it by beginning with any guess and repeating. In each step the error becomes at most $c$ times what it was. If no other page sends readers to the shop and its thousand pages, they get together at most the chance $\nu(S)$ that a bored reader opens one of them. If bored readers open all pages with the same chance, this is their share among all pages. If bored readers open only pages that one trusts and none of these belongs to the shop, it is $0$. This was your guess:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- A sentence that goes in a circle can be an equation. Then a wrong guess can be a good beginning.
- If a system may fall apart, or go round, mix in a little of something that connects everything.
- Look for bounds in which the size does not occur.
- Weight that is only passed on inside a group does not grow.
:::

Where a single reader is after many steps, how often they are there, and how long they need for a way back, this is told by [the chain of their steps](/read/dev.prob.chains.share.knight-in-the-corner).

## Problems

:::write one-page proof | How much can one page spoil?
One page $q$ changes all its links. The matrix $P$ becomes $P'$, and the ranking $r$ becomes $r'$. Show that
$$\|r' - r\| \le \frac{2c}{1 - c}\,r_q .$$
What does this say about unimportant pages?
+++ hint
$r' - r = c\,(r' - r)P' + c\,r(P' - P)$. In which rows do $P$ and $P'$ differ?
+++
From $r' = c\,r'P' + (1 - c)\nu$ and $r = c\,rP + (1 - c)\nu$ we get the equation of the hint. Only the row $q$ differs, so $r(P' - P) = r_q\,(p'_q - p_q)$ with the two rows $p_q$ and $p'_q$. Both have the sum $1$ and no negative entry. So the sum of the absolute values is at most $2r_q$.

So $\|r' - r\| \le c\|r' - r\| + 2c\,r_q$, and the claim follows. *A page can change the ranking only in proportion to its own old weight.*
:::

:::write shop proof | A farm for one shop
In a net of $n$ pages every page has a link, but no other page links to the shop $T$ or to its $m$ new pages. Each new page links only to $T$, and $T$ links to all new pages, and to nothing else. Let $t$ be the weight of $T$, and let readers who are bored open any page.

(a) Show that $t = \dfrac{1 + cm}{(1 + c)\,n}$.

(b) Compare this with a shop without new pages, in another net of $n$ pages in which every page has a link, if this shop links only to itself and gets no other links.

(c) Let $c > 0$. Is this the best that $T$ can get from its $m$ new pages, if it may choose its own links?
+++ hint
Let $w$ be the weight of all new pages together. Write down two equations.
+++
(a) The new pages get weight from $T$ and by chance: $w = c\,t + (1 - c)\frac mn$. The shop gets it from the new pages and by chance: $t = c\,w + (1 - c)\frac1n$. Put the first into the second: $t(1 - c^2) = \frac{(1 - c)(1 + cm)}n$. Divide by $(1 - c)(1 + c)$.

(b) Alone it has $t = c\,t + (1 - c)\frac1n$, so $t = \frac1n$, the average weight. For $c = 0.85$ and $m = 1000$ it has $\frac{851}{1.85\,n} \approx \frac{460}n$. So the shop with its farm weighs as much as $460$ average pages. This is a lot for a shop, and little if $n$ is a billion. All pages of the farm together have exactly $\frac{m + 1}n$, and the shop has collected almost half of it.

(c) No. Let $T$ link only to itself. Then $t = c\,t + c\,(1 - c)\frac mn + (1 - c)\frac1n$, so $t = \frac{1 + cm}n$. More is not possible: the farm has at most $\frac{m + 1}n$ together, and each new page keeps at least $\frac{1 - c}n$. (For $c = 0$ links do not matter, and every page has $\frac1n$.)
:::

:::write visits proof | Counting visits
A journey begins on a page that is chosen by $\nu$. After each page the reader goes on with the chance $c$. Show that $r_i$ is $1 - c$ times the average number of times that a journey is on the page $i$ (the first page counts as well).
+++ hint
Draw the walk and the moment of stopping independently. What is the chance that the journey has a step number $k$ and is on the page $i$ then?
+++
The journey reaches the step $k$ with the chance $c^k$, and independently of this the walk is on the page $i$ after $k$ steps with the chance $(\nu P^k)_i$. So both happen with the chance $c^k(\nu P^k)_i$. An average number of visits is the sum of the chances of a visit at the times $k = 0, 1, 2, \ldots$ So it is $\sum_k c^k(\nu P^k)_i = \frac{r_i}{1 - c}$.

*This is the series of [the economy that feeds itself](/read/dev.lin.positive.economy.steel-for-steel), with $cP$ in place of the table of needs.*
:::
