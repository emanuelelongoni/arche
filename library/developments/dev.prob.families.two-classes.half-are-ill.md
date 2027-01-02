---
id: dev.prob.families.two-classes.half-are-ill
title: Can one learn a chance from a sample with the wrong proportions?
status: draft
commission: the reading "wrong-proportions" of the inquiry "chance-as-answer" in docs/proposals/levels (issue 1645)
checks: dev.prob.families.two-classes.half-are-ill/checks/
mathematics: dev.prob.families.two-classes.half-are-ill/mathematics.yaml
assumes: []
raised: 2026-12-27
mathematics-changed: yes
---

An illness strikes one person in ten thousand. Does it have to do with a certain dust? One could follow a million people for years, and would see about a hundred cases. That is too expensive.

So somebody does something else. They take the hundred known patients and a hundred healthy persons, and ask all of them whether they have worked in the dust. The answers, with invented numbers:

| | ill | healthy |
|---|---|---|
| dust | $60$ | $30$ |
| no dust | $40$ | $70$ |

Of the $90$ persons with dust $60$ are ill. That is two thirds! But of course nobody believes that two thirds of all people who work in the dust fall ill. Half of the persons in this study are ill, only because they were chosen like this.

:::write guess line | Is it worthless?
Is there anything in this table that is also true for the whole country? What could it be?
:::

## What the choice has changed

Let us look at the whole country at the same time. Suppose that a million people live there, that $100$ are ill, and that dust has the same shares among the ill and among the healthy as in the study: $60$ and $30$ per cent.

| | ill | healthy |
|---|---|---|
| dust | $60$ | $299970$ |
| no dust | $40$ | $699930$ |

The study has taken all the ill persons, but only one of $9999$ healthy ones. So the right column has been divided by $9999$, and the left column not at all.

:::pause
In the country the chance to be ill is $\frac{60}{300030}$ with dust and $\frac{40}{699970}$ without. The quotient of the two is about $3.5$. What is the same quotient in the study?
+++
$\frac{60}{90} : \frac{40}{110} = \frac{11}{6} \approx 1.83$. So neither the chances nor their quotient carry over from the study to the country.
:::

The trouble is that a chance has the ill persons in the numerator *and* in the denominator, together with the healthy. If one divides the healthy by $9999$, the denominator changes in a complicated way.

So take another number. In place of "ill among all" ask for "ill for each healthy one". This is called [the *odds*][^odds]. With dust the odds are $\frac{60}{299970}$ in the country and $\frac{60}{30} = 2$ in the study. Without dust they are $\frac{40}{699930}$ and $\frac{40}{70} = \frac47$. Now the choice of the sample has a simple effect: *all odds are multiplied by the same number* $9999$.

[^odds]: A chance $q$ with $0 < q < 1$ has the odds $\frac{q}{1-q}$. Odds of $3$ mean "three to one", a chance of $\frac34$. From the odds $o$ one gets the chance back as $\frac{o}{1+o}$.

And what is multiplied by the same number everywhere has the same quotients:

$$\frac{60}{30} : \frac{40}{70} = \frac72 , \qquad \frac{60}{299970} : \frac{40}{699930} = \frac72 .$$

*The quotient of the odds is the same in the study and in the country.* It says that the odds of being ill are $3.5$ times as large among the persons with dust as among the others. (Here the two are exactly equal, since we have supposed that the study shows the shares of the country exactly. The share in a random sample of a hundred healthy persons estimates the share in the country, and can differ from it.)

For a rare illness this is good news also for chances, since odds and chances are nearly the same if both are tiny. That is why the quotient of the chances in the country was about $3.5$.

::drills odds

## Bayes with odds

There is a reason why odds behave so well. Let $\pi$ be the share of the ill, with $0 < \pi < 1$, and let an observation $x$ have the chance $p_1(x)$ among the ill and $p_0(x)$ among the healthy, both positive.

:::pause
Find the odds of being ill for a person with the observation $x$.
+++
The shares of the ill and of the healthy persons with this observation are $\pi\,p_1(x)$ and $(1-\pi)\,p_0(x)$. So the odds are
$$\frac{\pi}{1-\pi} \cdot \frac{p_1(x)}{p_0(x)} .$$
:::

*New odds are old odds times a quotient of chances.* The first factor says how common the illness is. The second one compares the two groups. If a study takes the ill with the chance $s_1 > 0$ and the healthy with the chance $s_0 > 0$, whatever they have observed, then only the first factor changes. It is multiplied by $\frac{s_1}{s_0}$.

## A curve in the shape of an S

Now let the observation be a number, for example the amount of dust in the lungs. Let it be normal with the variance $1$ in both groups, with the mean $2$ for the ill and $0$ for the healthy. (This too is invented.) Now a single number $x$ has the chance $0$, and $p_1$ and $p_0$ are densities. The odds are still $\frac{\pi}{1-\pi} \cdot \frac{p_1(x)}{p_0(x)}$. For the density of all persons is $\pi p_1 + (1-\pi)p_0$, and the chance to be ill given $x$ is the share of $\pi p_1(x)$ in it: multiply this share by the density of all persons and integrate over an interval, and you get the chance to be ill and to have a value in this interval.

:::pause
Calculate the logarithm of $\frac{p_1(x)}{p_0(x)}$.
+++
The densities are multiples of $e^{-(x-2)^2/2}$ and $e^{-x^2/2}$, with the same factor. The logarithm of the quotient is $\frac{x^2 - (x-2)^2}{2} = 2x - 2$. The squares have cancelled.
:::

So the logarithm of the odds is a function of the form $a + bx$ (one calls this *affine*), here with $b = 2$ and $a = \ln\frac{\pi}{1-\pi} - 2$. If the logarithm of the odds is $t$, the chance is

$$\sigma(t) = \frac{e^t}{1 + e^t} = \frac{1}{1 + e^{-t}} .$$

[This is a curve in the shape of an S][^curves]. The chance to be ill for a person with the value $x$ is $\sigma(a + bx)$. It never reaches $0$ or $1$.

[^curves]: ![curves]
  The same two groups, once in the right proportions, here one ill person for each $20$ healthy ones, and once with equally many of both. The curve is shifted, and its shape is the same.

Normal laws are not special here. All that was needed is that the quotient of the densities is the exponential of an affine function.

:::atom prob.families.two-classes | Where the S-shaped curve comes from
Let the densities in the two classes be $e^{\eta_1 \cdot T(x) - A(\eta_1)}$ and $e^{\eta_0 \cdot T(x) - A(\eta_0)}$ for the same measure, so members of one exponential family. Let $0 < \pi < 1$ be the share of the class $1$.

(a) The chance of the class $1$ given $x$ is $\sigma(a + b \cdot T(x))$ with $b = \eta_1 - \eta_0$ and $a = \ln\frac{\pi}{1-\pi} - A(\eta_1) + A(\eta_0)$.

(b) If only a part of all individuals enters a study, one of the class $c$ with the chance $s_c > 0$, whatever $x$ is, then in the study the same holds with the same $b$, and with $a + \ln\frac{s_1}{s_0}$ in place of $a$.
:::

So the joint law of class and observation in a study with chosen proportions determines $b$, and also the shifted number in place of $a$, as long as different pairs $a, b$ give different chances for a set of values $x$ that has itself a positive chance. (If $T$ is constant, they do not.) It cannot find $a$, unless it knows $\frac{s_1}{s_0}$. In the picture the wrong proportions *shift the curve to the side*. The slope $b$ of the logarithm of the odds depends only on how different the two groups are.

If one knows from somewhere else how common the illness is, one can shift the curve back.

::drills curve

## What was assumed

The words "whatever $x$ is" carry the whole argument. The ill were chosen because they were ill, and the healthy because they were healthy. Nobody was chosen *because of the dust*.

:::pause no
Patients think a lot about where their illness comes from. Suppose that every patient who has worked in the dust remembers it and says so, but that only half of the healthy ones do. Nobody reports dust who has not worked in it. Is the quotient of the odds still right?
+++
No. Then only $15$ of the $30$ healthy persons with dust say so, and $85$ say no. The study finds $\frac{60}{15} : \frac{40}{85} = \frac{17}{2}$ in place of $\frac72$. The healthy with dust have been moved to another cell, and this cannot be repaired by one factor for each column.
:::

The same happens if healthy persons are asked at the gate of a factory, where many work in the dust. And one more thing must be said. Even a correct quotient of odds shows only that two things *go together*. Perhaps the dust makes ill. Perhaps the people who work in the dust also smoke more, and the smoke makes ill. The table cannot tell the difference.

*A choice by class can be repaired by one factor for all odds.* If the choice depends on the observation too, this works only if both chances to be chosen are positive, for the ill and for the healthy, and their quotient is the same for every observation, up to observations that have together the chance $0$. If both chances are positive, but their quotient is not the same everywhere, one has to know it for each observation and divide the odds by it there. And if one of the classes is never chosen at some observation, no factor brings its odds back.

::live prob-families/own-study

:::write whole-proof proof | What selection does to the odds
A person belongs to the class $C = 1$ with the chance $\pi$ and otherwise to $C = 0$, where $0 < \pi < 1$. The observation $X$ has finitely many values, with positive chances $p_1(x)$ and $p_0(x)$ in the two classes. A person with the class $c$ and the observation $x$ enters the study with the chance $s(c, x) > 0$. Prove without looking back:

(a) Find the odds of the class $1$ for a person of the study with the observation $x$.

(b) Let $s(c, x) = u(c)\,v(x)$. Then for any two values $x, y$ the quotient of the odds at $x$ and at $y$ is the same in the study as for everybody.

(c) Conversely, if these quotients agree for all $x, y$, then $s(c, x) = u(c)\,v(x)$ for suitable positive functions $u$ and $v$.
+++ hint
(a) Which share of all persons has the class $c$ and the observation $x$ and is in the study? (c) Put $v(x) = s(0, x)$.
+++
(a) Of the whole population the shares of those who enter the study with the observation $x$ and the class $1$ or $0$ are $\pi\,p_1(x)s(1, x)$ and $(1-\pi)p_0(x)s(0, x)$. So the odds are $\frac{\pi}{1-\pi} \cdot \frac{p_1(x)}{p_0(x)} \cdot \frac{s(1,x)}{s(0,x)}$, the old odds times $r(x) = \frac{s(1,x)}{s(0,x)}$.

(b) Then $r(x) = \frac{u(1)}{u(0)}$ is the same for all $x$, and it cancels in the quotient.

(c) If the quotients agree, then $r(x) = r(y)$ for all $x, y$. Call this number $r$. Put $v(x) = s(0, x)$, $u(0) = 1$ and $u(1) = r$. Then $s(0, x) = u(0)v(x)$ and $s(1, x) = r\,s(0, x) = u(1)v(x)$.
:::

:::recall guess
This was your guess about the table:
:::

## What to take with you

:::pause
What would you take with you? Say it to yourself in a few words, and then compare.
+++
- Choosing by class multiplies all odds by one number. Quotients of odds survive. If the two classes are chosen with different chances, each chance strictly between $0$ and $1$ changes.
- For odds the rule of Bayes is a product, and for their logarithm it is a sum.
- If both classes have laws from one exponential family, the logarithm of the odds is $a + b \cdot T(x)$, affine in the summary $T(x)$, and the chance is $\sigma$ of this.
- The joint law of class and observation in the study determines $b$, if different pairs $a, b$ give different joint laws. It does not determine the $a$ of the whole population. The study shows $a + \ln\frac{s_1}{s_0}$, and this contains how the persons were chosen.
:::

## Problems

:::write no-longer-an-s proof | Two bells of different width
In the class $1$ the observation is normal with the mean $0$ and the variance $4$, and in the class $0$ it is normal with the mean $0$ and the variance $1$. The two classes are equally common.

(a) Find the logarithm of the odds of the class $1$ given $x$.

(b) Draw the chance of the class $1$ as a function of $x$. Is it a curve in the shape of an S?

(c) Is this a contradiction to the theorem?
+++ hint
The density of the normal law with the variance $s^2$ has the factor $\frac1s$.
+++
(a) The quotient of the densities is $\frac12e^{-x^2/8 + x^2/2} = \frac12e^{3x^2/8}$. So the logarithm is $\frac38x^2 - \ln 2$.

(b) The chance is $\sigma\left(\frac38x^2 - \ln 2\right)$. At $x = 0$ it is $\frac13$, and it grows to both sides towards $1$. It has the shape of a valley.

(c) No. Both laws belong to one exponential family, but its summary is $T(x) = x^2$, or $(x, x^2)$ for all normal laws together. As a function of $T$ the logarithm of the odds is affine.
:::

:::write hospital-door proof | At the door of the hospital
In a town a person has the illness $A$ with the chance $\frac1{10}$ and the illness $B$ with the chance $\frac1{10}$, and the two are independent. Everybody who has at least one of them goes to the hospital, and nobody else.

(a) A doctor looks at the patients of the hospital. How likely is $B$ for a patient with $A$, and for a patient without $A$?

(b) The doctor concludes that $A$ protects against $B$. What went wrong?

(c) Which condition of the theorem is violated?
+++ hint
Make a table of the four chances, in per cent.
+++
(a) The chances are $1$ per cent for both, $9$ for $A$ only, $9$ for $B$ only, and $81$ for none. The hospital sees the first three groups, together $19$ per cent. Those with $A$ are $10$ per cent, and $1$ per cent has $B$ too, so the chance is $\frac1{10}$. The patients without $A$ all have $B$, so the chance is $1$.

(b) In the town the two illnesses have nothing to do with each other. In the hospital one sees only those who have a reason to be there. Whoever does not have $A$ must have $B$, otherwise they would not have come.

(c) The chance to enter depends on both illnesses together. It is $0$ for persons with none and $1$ for the others. This is not a product $u(c)v(x)$: a product that is $0$ for "none" has $u = 0$ or $v = 0$ there, and then it is also $0$ for one of the groups with exactly one illness.
:::

:::write tables-up-to-scaling proof | Tables up to scaling
Look at all tables $\begin{pmatrix} p & q \\ r & s \end{pmatrix}$ with four positive entries. One may multiply a row or a column by a positive number.

(a) Show that $\frac{ps}{qr}$ does not change.

(b) Show that two tables with the same value of $\frac{ps}{qr}$ can be carried into each other by such steps. So whatever all these steps leave alone is a function of this number.

(c) Find a table with the row sums $1, 1$ and the column sums $1, 1$ in the class of the study with $60, 30, 40, 70$.

(d) Say in the language of groups what has been shown. Which group acts, and what is the subgroup that fixes a table?
+++ hint
(b) Bring each table into the form $\begin{pmatrix} t & 1 \\ 1 & 1 \end{pmatrix}$.
+++
(a) A row or column contains one factor of the numerator and one of the denominator.

(b) Divide the second row by $s$, so that its last entry is $1$. Then divide the first column by the new entry $\frac rs$, and the first row by its last entry $q$. The result is $\begin{pmatrix} t & 1 \\ 1 & 1 \end{pmatrix}$, and by (a) $t = \frac{ps}{qr}$. All steps can be undone. So two tables with the same $t$ can both be carried to the same table.

(c) Such a table has the form $\begin{pmatrix} u & 1-u \\ 1-u & u \end{pmatrix}$, and $\left(\frac{u}{1-u}\right)^2 = \frac72$. So $u = \frac{\sqrt{3.5}}{1 + \sqrt{3.5}} \approx 0.65$.

(d) The group of the quadruples of positive numbers $(m_1, m_2, k_1, k_2)$ acts, with $m_i$ for the rows and $k_j$ for the columns. The orbits are the sets of *all* tables with one value of $\frac{ps}{qr}$. An element fixes a table if $m_ik_j = 1$ for all $i, j$, so if $m_1 = m_2 = m$ and $k_1 = k_2 = \frac1m$. This is a group with one free number. *A quantity is what is left when one has allowed all changes that one cannot control.*
:::
